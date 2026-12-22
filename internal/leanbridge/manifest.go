// Package leanbridge provides standalone GoTT verification primitives.
package leanbridge

import (
	"bytes"
	"context"
	"errors"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"time"
	"unicode"
	"unicode/utf8"
)

const (
	// ManifestSchema is the schema understood by this package.
	ManifestSchema = 1
	// ManifestFilename is the file name used inside an ephemeral session.
	ManifestFilename = "spec_manifest.csexp"
	// PinnedLeanToolchain is the only toolchain accepted for real generation.
	// Changing it requires an intentional GoTT integration update.
	PinnedLeanToolchain = "leanprover/lean4:v4.37.0"

	manifestCommandWaitDelay = 2 * time.Second
)

// ManifestItem is one authoritative Lean claim. Go and Tests are retained so
// malformed source metadata is not silently discarded. Domain is optional in
// GoTT's standalone schema 1 format; when present it must be one unquoted Lean
// qualified name and DomainHash is the corresponding live Lean declaration
// hash. ValidateForVerification requires both authenticated domain metadata
// before an item can be used for an implementation-level claim.
type ManifestItem struct {
	ID         string
	LeanName   string
	Hash       string
	Ref        string
	Go         string
	Tests      []string
	Status     string
	Reason     string
	Domain     string
	DomainHash string
}

// Manifest is a validated structural view of a GoTT c-sexp manifest.
// Parsing alone does not prove that declaration hashes are current or that the
// manifest is ready for verification. Live authentication belongs to an
// authenticated ephemeral verification session, not to this structural parser;
// callers loading an artifact cannot manufacture that authentication.
type Manifest struct {
	Schema    int
	Toolchain string
	Items     []ManifestItem

	// live is reserved for internal authenticated validation. It is deliberately
	// unexported: parsed or hand-built metadata cannot claim live authentication.
	live *manifestLiveState
}

type manifestLiveState struct {
	schema    int
	toolchain string
	items     []ManifestItem
}

// declarationHash is a private live Lean observation. In particular, there is
// no exported report type or validation method through which a caller can
// supply hashes and thereby manufacture live authentication.
type declarationHash struct {
	LeanName string
	Hash     string
	// Domain and DomainHash authenticate the semantic-domain declaration as
	// well as the claim declaration. Both are empty when the manifest has no
	// domain metadata.
	Domain     string
	DomainHash string
}

// ParseManifest parses and structurally validates one GoTT schema 1
// c-sexp manifest. A missing domain is retained for structural inspection of
// current schema 1 output, but a present domain must be a valid unquoted Lean
// qualified name. Parsing does not contact Lean or validate live declaration
// hashes. Callers must authenticate those hashes and the semantic domain through
// their verification session before claiming implementation-level verification.
func ParseManifest(data []byte) (*Manifest, error) {
	term, err := parseManifestSexp(data)
	if err != nil {
		return nil, err
	}
	top, ok := term.(manifestList)
	if !ok || len(top) == 0 {
		return nil, fmt.Errorf("manifest top level must be a non-empty list")
	}
	head, ok := top[0].(manifestSymbol)
	if !ok || string(head) != "manifest" {
		return nil, fmt.Errorf("manifest top level must begin with symbol manifest")
	}
	fields, err := manifestFieldMap(top[1:], "manifest", map[string]bool{
		"schema": true, "toolchain": true, "items": true,
	})
	if err != nil {
		return nil, err
	}
	schemaTerm, ok := fields["schema"]
	if !ok {
		return nil, fmt.Errorf("manifest is missing required field :schema")
	}
	schema, ok := schemaTerm.(manifestInt)
	if !ok {
		return nil, fmt.Errorf("manifest field :schema must be an integer")
	}
	toolchain, err := manifestRequiredString(fields, "toolchain", "manifest")
	if err != nil {
		return nil, err
	}
	itemsTerm, ok := fields["items"]
	if !ok {
		return nil, fmt.Errorf("manifest is missing required field :items")
	}
	itemsList, ok := itemsTerm.(manifestList)
	if !ok {
		return nil, fmt.Errorf("manifest field :items must be a list")
	}
	maxInt := int64(^uint(0) >> 1)
	minInt := -maxInt - 1
	if int64(schema) < minInt || int64(schema) > maxInt {
		return nil, fmt.Errorf("manifest schema %d is outside the range of int", int64(schema))
	}
	if int64(schema) != ManifestSchema {
		return nil, fmt.Errorf("unsupported manifest schema %d; want %d", int64(schema), ManifestSchema)
	}
	m := &Manifest{Schema: int(schema), Toolchain: toolchain}
	for i, raw := range itemsList {
		item, err := parseManifestItem(raw)
		if err != nil {
			return nil, fmt.Errorf("manifest item %d: %w", i+1, err)
		}
		if i > 0 && m.Items[i-1].ID >= item.ID {
			return nil, fmt.Errorf("manifest items must be sorted by unique ID; %q precedes %q", m.Items[i-1].ID, item.ID)
		}
		m.Items = append(m.Items, item)
	}
	if err := m.validateStructure(); err != nil {
		return nil, err
	}
	return m, nil
}

// LoadManifest reads and structurally validates a manifest file. As with
// ParseManifest, a loaded artifact cannot acquire live authentication through
// a public report API and cannot authorize implementation-level use.
func LoadManifest(path string) (*Manifest, error) {
	data, err := readManifestRegularFile(path)
	if err != nil {
		return nil, err
	}
	m, err := ParseManifest(data)
	if err != nil {
		return nil, fmt.Errorf("load manifest %s: %w", path, err)
	}
	return m, nil
}

func parseManifestItem(raw manifestTerm) (ManifestItem, error) {
	list, ok := raw.(manifestList)
	if !ok || len(list) == 0 {
		return ManifestItem{}, fmt.Errorf("item must be a non-empty list")
	}
	fields, err := manifestFieldMap(list, "item", map[string]bool{
		"id": true, "lean": true, "hash": true, "ref": true,
		"go": true, "tests": true, "status": true, "reason": true,

		"domain": true, "domain-hash": true,
	})
	if err != nil {
		return ManifestItem{}, err
	}
	var item ManifestItem
	stringFields := []struct {
		name     string
		dst      *string
		required bool
	}{
		{name: "id", dst: &item.ID, required: true},
		{name: "lean", dst: &item.LeanName, required: true},
		{name: "hash", dst: &item.Hash, required: true},
		{name: "ref", dst: &item.Ref, required: true},
		{name: "go", dst: &item.Go, required: true},
		{name: "status", dst: &item.Status, required: true},
		{name: "reason", dst: &item.Reason, required: true},
		{name: "domain", dst: &item.Domain},
		{name: "domain-hash", dst: &item.DomainHash},
	}
	for _, field := range stringFields {
		if _, present := fields[field.name]; !present {
			if field.required {
				return ManifestItem{}, fmt.Errorf("item is missing required field :%s", field.name)
			}
			continue
		}
		value, err := manifestRequiredString(fields, field.name, "item")
		if err != nil {
			return ManifestItem{}, err
		}
		*field.dst = value
	}
	_, domainPresent := fields["domain"]
	_, domainHashPresent := fields["domain-hash"]
	if domainPresent != domainHashPresent {
		return ManifestItem{}, fmt.Errorf("item %s must provide semantic domain and domain hash together", item.ID)
	}
	if domainPresent && item.Domain == "" {
		return ManifestItem{}, fmt.Errorf("item %s has invalid empty semantic domain", item.ID)
	}
	testsTerm, ok := fields["tests"]
	if !ok {
		return ManifestItem{}, fmt.Errorf("item is missing required field :tests")
	}
	tests, ok := testsTerm.(manifestList)
	if !ok {
		return ManifestItem{}, fmt.Errorf("item field :tests must be a list")
	}
	seenTests := make(map[string]bool, len(tests))
	for i, rawTest := range tests {
		test, ok := rawTest.(manifestString)
		if !ok {
			return ManifestItem{}, fmt.Errorf("item field :tests entry %d must be a string", i+1)
		}
		name := string(test)
		if !validManifestMetadataText(name) {
			return ManifestItem{}, fmt.Errorf("item field :tests entry %d is empty or contains whitespace/control characters", i+1)
		}
		if seenTests[name] {
			return ManifestItem{}, fmt.Errorf("item has duplicate test %q", name)
		}
		seenTests[name] = true
		item.Tests = append(item.Tests, name)
	}
	if err := validateManifestItem(item); err != nil {
		return ManifestItem{}, err
	}
	return item, nil
}

func validateManifestItem(item ManifestItem) error {
	if !validManifestMetadataText(item.ID) || strings.Contains(item.ID, ":") {
		return fmt.Errorf("item has invalid or empty spec ID %q", item.ID)
	}
	if !validManifestMetadataText(item.LeanName) {
		return fmt.Errorf("item %s has invalid or empty Lean declaration name", item.ID)
	}
	if item.Domain != "" && !validManifestDomain(item.Domain) {
		return fmt.Errorf("item %s has invalid semantic domain %q; want one unquoted Lean qualified name", item.ID, item.Domain)
	}
	if item.Domain == "" && item.DomainHash != "" {
		return fmt.Errorf("item %s has a domain hash without a semantic domain", item.ID)
	}
	if item.Domain != "" && !validManifestHash(item.DomainHash) {
		return fmt.Errorf("item %s has malformed semantic domain hash %q; want 16 lowercase hex characters", item.ID, item.DomainHash)
	}
	if !validManifestHash(item.Hash) {
		return fmt.Errorf("item %s has hash %q; want 16 lowercase hex characters", item.ID, item.Hash)
	}
	wantRef := item.ID + ":" + item.Hash[:12]
	if item.Ref != wantRef {
		return fmt.Errorf("item %s has stale or malformed ref %q; want %q", item.ID, item.Ref, wantRef)
	}
	switch item.Status {
	case "covered", "gap", "hardening-only":
	default:
		return fmt.Errorf("item %s has unknown status %q", item.ID, item.Status)
	}
	if item.Status != "covered" && strings.TrimSpace(item.Reason) == "" {
		return fmt.Errorf("item %s with status %s requires a non-empty reason", item.ID, item.Status)
	}
	return nil
}

func validManifestHash(hash string) bool {
	if len(hash) != 16 {
		return false
	}
	for _, c := range hash {
		if (c < '0' || c > '9') && (c < 'a' || c > 'f') {
			return false
		}
	}
	return true
}

func validManifestMetadataText(s string) bool {
	if s == "" || !utf8.ValidString(s) {
		return false
	}
	for _, r := range s {
		if unicode.IsSpace(r) || unicode.IsControl(r) {
			return false
		}
	}
	return true
}

// validManifestDomain accepts only an unquoted, dot-separated Lean name. Each
// component starts with a letter or underscore and continues with letters,
// digits, underscore, apostrophe, '!', or '?'. This deliberately excludes
// whitespace, controls, quoted identifiers, and arbitrary free-form labels.
func validManifestDomain(domain string) bool {
	if domain == "" || !utf8.ValidString(domain) {
		return false
	}
	for _, r := range domain {
		if unicode.IsSpace(r) || unicode.IsControl(r) {
			return false
		}
	}
	for _, component := range strings.Split(domain, ".") {
		if component == "" || component == "_" {

			return false
		}
		for i, r := range component {
			if i == 0 {
				if r != '_' && !unicode.IsLetter(r) {
					return false
				}
				continue
			}
			if r == '_' || r == '\'' || r == '!' || r == '?' || unicode.IsLetter(r) || unicode.IsDigit(r) {
				continue
			}
			return false
		}
	}
	return true
}

func (m *Manifest) validateStructure() error {
	if m == nil {
		return fmt.Errorf("manifest is nil")
	}
	if m.Schema != ManifestSchema {
		return fmt.Errorf("unsupported manifest schema %d; want %d", m.Schema, ManifestSchema)
	}
	if m.Toolchain != PinnedLeanToolchain {
		return fmt.Errorf("manifest toolchain %q does not match pinned toolchain %q", m.Toolchain, PinnedLeanToolchain)
	}
	for i, item := range m.Items {
		if err := validateManifestItem(item); err != nil {
			return fmt.Errorf("manifest item %d: %w", i+1, err)
		}
		if i > 0 && m.Items[i-1].ID >= item.ID {
			return fmt.Errorf("manifest items must be sorted by unique ID")
		}
	}
	return nil
}

// ValidateForVerification rejects metadata that is insufficient for an
// implementation-level Lean binding. Every item must have a non-empty, valid
// unquoted Lean qualified-name domain and a domain hash authenticated by a
// successful private live-Lean validation against this exact manifest.
// The standalone schema 1 format may omit domains, and GoTT never invents
// them. Structural parsing or generation alone is never verification readiness.
func (m *Manifest) ValidateForVerification() error {
	if err := m.validateStructure(); err != nil {
		return err
	}
	if len(m.Items) == 0 {
		return fmt.Errorf("manifest contains no specifications")
	}
	for _, item := range m.Items {
		if item.Domain == "" {
			return fmt.Errorf("spec %s is missing semantic domain metadata", item.ID)
		}
		if !validManifestDomain(item.Domain) {
			return fmt.Errorf("spec %s has invalid semantic domain %q; want one unquoted Lean qualified name", item.ID, item.Domain)
		}
		if !validManifestHash(item.DomainHash) {
			return fmt.Errorf("spec %s has malformed semantic domain hash %q", item.ID, item.DomainHash)
		}
	}
	if m.live == nil {
		return fmt.Errorf("manifest domains have not been authenticated by live Lean; use the pinned generation path")
	}
	if !m.live.matches(m) {
		return fmt.Errorf("manifest changed after live Lean authentication; revalidate declaration and domain hashes")
	}
	return nil
}

func (s *manifestLiveState) matches(m *Manifest) bool {
	if s == nil || m == nil || s.schema != m.Schema || s.toolchain != m.Toolchain || len(s.items) != len(m.Items) {
		return false
	}
	for i, item := range s.items {
		current := m.Items[i]
		if item.ID != current.ID || item.LeanName != current.LeanName || item.Hash != current.Hash ||
			item.Ref != current.Ref || item.Go != current.Go || item.Status != current.Status ||
			item.Reason != current.Reason || item.Domain != current.Domain || item.DomainHash != current.DomainHash ||
			len(item.Tests) != len(current.Tests) {
			return false
		}
		for j := range item.Tests {
			if item.Tests[j] != current.Tests[j] {
				return false
			}
		}
	}
	return true
}

// Item returns a copy of the uniquely identified spec item for structural
// lookup. Unknown, empty, and ambiguous IDs fail closed. This lookup does not
// establish verification readiness; call ValidateForVerification first for an
// implementation-level claim.
func (m *Manifest) Item(specID string) (ManifestItem, error) {
	if err := m.validateStructure(); err != nil {
		return ManifestItem{}, err
	}
	if specID == "" {
		return ManifestItem{}, fmt.Errorf("spec ID is empty")
	}
	var found *ManifestItem
	for i := range m.Items {
		if m.Items[i].ID == specID {
			if found != nil {
				return ManifestItem{}, fmt.Errorf("spec ID %q is ambiguous", specID)
			}
			found = &m.Items[i]
		}
	}
	if found == nil {
		return ManifestItem{}, fmt.Errorf("spec ID %q is not present in manifest", specID)
	}
	item := *found
	item.Tests = append([]string(nil), found.Tests...)
	return item, nil
}

// parseManifestDeclarationHashes parses a live Lean declaration-hash report.
// It is independent of any checkout or manifest generator: callers must still
// authenticate the report through their verification session before use.
func parseManifestDeclarationHashes(data []byte) (map[string]declarationHash, error) {
	if len(data) == 0 {
		return nil, fmt.Errorf("empty declaration report")
	}
	lines := strings.Split(string(data), "\n")
	if len(lines) > 0 && lines[len(lines)-1] == "" {
		lines = lines[:len(lines)-1]
	}
	if len(lines) == 0 {
		return nil, fmt.Errorf("empty declaration report")
	}
	actual := make(map[string]declarationHash, len(lines))
	for i, line := range lines {
		line = strings.TrimSuffix(line, "\r")
		if line == "" {
			return nil, fmt.Errorf("declaration report line %d is empty", i+1)
		}
		fields := strings.Split(line, "\t")
		if len(fields) != 5 {
			return nil, fmt.Errorf("declaration report line %d must contain ID, Lean name, hash, domain, and domain hash separated by tabs", i+1)
		}
		id, leanName, hash, domain, domainHash := fields[0], fields[1], fields[2], fields[3], fields[4]
		if !validManifestMetadataText(id) || strings.Contains(id, ":") {
			return nil, fmt.Errorf("declaration report line %d has invalid spec ID %q", i+1, id)
		}
		if !validManifestMetadataText(leanName) {
			return nil, fmt.Errorf("declaration report line %d has invalid Lean name %q", i+1, leanName)
		}
		if !validManifestHash(hash) {
			return nil, fmt.Errorf("declaration report line %d has invalid hash %q", i+1, hash)
		}
		if domain != "" && !validManifestDomain(domain) {
			return nil, fmt.Errorf("declaration report line %d has invalid live domain %q", i+1, domain)
		}
		if (domain == "") != (domainHash == "") {
			return nil, fmt.Errorf("declaration report line %d must provide live domain and domain hash together", i+1)
		}
		if domainHash != "" && !validManifestHash(domainHash) {
			return nil, fmt.Errorf("declaration report line %d has invalid domain hash %q", i+1, domainHash)
		}
		if _, exists := actual[id]; exists {
			return nil, fmt.Errorf("declaration report contains duplicate spec ID %q", id)
		}
		actual[id] = declarationHash{LeanName: leanName, Hash: hash, Domain: domain, DomainHash: domainHash}
	}
	return actual, nil
}

// validateDeclarationHashes compares a report obtained by the private Lean
// runner with the manifest. expectedDomains is an independent, authoritative
// domain-name source, not metadata asserted by the manifest. Real schema 1
// generation passes nil, so any domain extension is rejected. Same-package
// synthetic tests may provide an explicit expected-domain map; no public API
// accepts either this map or a caller-supplied live report.
//
// The report must contain exactly the manifest's spec IDs, with the same Lean
// declaration and full statement hash. A domain-bearing item must match both
// the independent expected domain and the live domain declaration hash.
// Missing, extra, renamed, stale, or unauthenticated domain observations are
// errors. Success authenticates only the exact structural manifest value; later
// edits invalidate it and require another live validation.
func (m *Manifest) validateDeclarationHashes(actual map[string]declarationHash, expectedDomains map[string]string) error {
	if m == nil {
		return fmt.Errorf("manifest is nil")
	}

	m.live = nil
	if err := m.validateStructure(); err != nil {
		return err
	}
	if len(actual) != len(m.Items) {
		return fmt.Errorf("declaration report has %d entries; manifest has %d", len(actual), len(m.Items))
	}
	manifestIDs := make(map[string]bool, len(m.Items))
	for _, item := range m.Items {
		manifestIDs[item.ID] = true
		expectedDomain, hasExpected := expectedDomains[item.ID]
		if hasExpected && expectedDomain != "" && !validManifestDomain(expectedDomain) {
			return fmt.Errorf("spec %s has invalid independently authoritative expected domain %q", item.ID, expectedDomain)
		}
		if item.Domain == "" {
			if hasExpected && expectedDomain != "" {
				return fmt.Errorf("spec %s is missing the semantic domain required by independent authoritative metadata", item.ID)
			}
		} else {
			if !hasExpected || expectedDomain == "" {
				return fmt.Errorf("spec %s has no independently authoritative expected domain; real schema 1 domain extensions are unsupported", item.ID)
			}
			if item.Domain != expectedDomain {
				return fmt.Errorf("spec %s domain %q does not match independently authoritative expected domain %q", item.ID, item.Domain, expectedDomain)
			}
		}
	}
	for id := range expectedDomains {
		if !manifestIDs[id] {
			return fmt.Errorf("independent expected-domain metadata contains unknown spec %q", id)
		}
	}
	seen := make(map[string]bool, len(m.Items))
	for _, item := range m.Items {
		observation, ok := actual[item.ID]
		if !ok {
			return fmt.Errorf("declaration report is missing spec %s", item.ID)
		}
		seen[item.ID] = true
		if observation.LeanName != item.LeanName {
			return fmt.Errorf("spec %s declaration changed: manifest names %q, live environment names %q", item.ID, item.LeanName, observation.LeanName)
		}
		if !validManifestHash(observation.Hash) {
			return fmt.Errorf("spec %s live declaration has malformed hash %q", item.ID, observation.Hash)
		}
		if observation.Hash != item.Hash {
			return fmt.Errorf("spec %s has stale declaration hash: manifest %s, live environment %s", item.ID, item.Hash, observation.Hash)
		}
		if item.Domain == "" {
			if observation.Domain != "" || observation.DomainHash != "" {
				return fmt.Errorf("spec %s live domain report does not match missing manifest domain", item.ID)
			}
			continue
		}
		if observation.Domain == "" || observation.DomainHash == "" {
			return fmt.Errorf("spec %s has no live authenticated semantic domain", item.ID)
		}
		if !validManifestDomain(observation.Domain) {
			return fmt.Errorf("spec %s live semantic domain %q is not a valid declaration reference", item.ID, observation.Domain)
		}
		expectedDomain := expectedDomains[item.ID]
		if observation.Domain != expectedDomain {
			return fmt.Errorf("spec %s live domain declaration changed: expected %q, live environment names %q", item.ID, expectedDomain, observation.Domain)
		}
		if !validManifestHash(observation.DomainHash) {
			return fmt.Errorf("spec %s live domain has malformed hash %q", item.ID, observation.DomainHash)
		}
		if observation.DomainHash != item.DomainHash {
			return fmt.Errorf("spec %s has stale semantic domain hash: manifest %s, live environment %s", item.ID, item.DomainHash, observation.DomainHash)
		}
	}
	for id := range actual {
		if !seen[id] {
			return fmt.Errorf("declaration report contains unknown spec %q", id)
		}
	}
	m.live = &manifestLiveState{
		schema: m.Schema, toolchain: m.Toolchain, items: cloneManifestItems(m.Items),
	}
	return nil
}

// manifestCanonicalTempParent validates the process environment and the
// explicitly supplied parent before any helper can create a temporary path.
// A relative TMPDIR is hostile even when TempDir itself is absolute: child
// processes inherit the environment and must never resolve it against
// their working directory.
func manifestCanonicalTempParent(tempParent string) (string, error) {
	if tmpdir := os.Getenv("TMPDIR"); tmpdir != "" && !filepath.IsAbs(tmpdir) {
		return "", fmt.Errorf("ephemeral manifest TMPDIR %q must be absolute; refusing relative process temporary directory", tmpdir)
	}
	if tempParent == "" {
		return "", fmt.Errorf("ephemeral manifest temp parent is empty; a private temporary directory is required")
	}
	if !filepath.IsAbs(tempParent) {
		return "", fmt.Errorf("ephemeral manifest temp parent %q must be absolute (relative TempDir/TMPDIR is rejected)", tempParent)
	}
	canonical, err := canonicalManifestRepoRoot(tempParent)
	if err != nil {
		return "", fmt.Errorf("resolve ephemeral manifest temp parent: %w", err)
	}
	return canonical, nil
}

func manifestLeanVersionMatches(output string) bool {

	if len(output) == 0 {
		return false
	}
	if output[len(output)-1] == '\n' {
		output = output[:len(output)-1]
	}
	if len(output) == 0 {
		return false
	}
	for i := 0; i < len(output); i++ {
		if output[i] < 0x20 || output[i] > 0x7e {
			return false
		}
	}
	if strings.Count(output, "Lean (version") != 1 {
		return false
	}

	versionRE := regexp.MustCompile(`^Lean \(version ([^,() ]+)(?:, [^()]*)?\)$`)
	match := versionRE.FindStringSubmatch(output)
	expectedVersion := strings.TrimPrefix(PinnedLeanToolchain, "leanprover/lean4:v")
	return len(match) == 2 && match[1] == expectedVersion
}

func canonicalManifestRepoRoot(root string) (string, error) {
	abs, err := filepath.Abs(root)
	if err != nil {
		return "", err
	}
	resolved, err := filepath.EvalSymlinks(abs)
	if err != nil {
		return "", err
	}
	info, err := os.Stat(resolved)
	if err != nil {
		return "", err
	}
	if !info.IsDir() {
		return "", fmt.Errorf("%s is not a directory", resolved)
	}
	return filepath.Clean(resolved), nil
}

func cloneManifest(m *Manifest) *Manifest {
	if m == nil {
		return nil
	}
	out := *m
	out.Items = cloneManifestItems(m.Items)
	if m.live != nil {
		out.live = &manifestLiveState{
			schema: m.live.schema, toolchain: m.live.toolchain, items: cloneManifestItems(m.live.items),
		}
	}
	return &out
}

func cloneManifestItems(items []ManifestItem) []ManifestItem {
	out := make([]ManifestItem, len(items))
	for i, item := range items {
		out[i] = item
		out[i].Tests = append([]string(nil), item.Tests...)
	}
	return out
}

// manifestReadRegularFileTestHook pauses after the handle Stat and before the
// handle Read so tests can deterministically replace the directory entry.
var manifestReadRegularFileTestHook func()

func readManifestRegularFile(path string) ([]byte, error) {
	file, err := openManifestFileNoFollow(path)
	if err != nil {
		return nil, err
	}
	defer file.Close()

	info, err := file.Stat()
	if err != nil {
		return nil, err
	}
	if !info.Mode().IsRegular() {
		return nil, fmt.Errorf("manifest path %s is not a regular file", path)
	}
	if manifestReadRegularFileTestHook != nil {
		manifestReadRegularFileTestHook()
	}
	return io.ReadAll(file)
}

func runManifestCommandWithIdentity(ctx context.Context, executable string, expected *manifestExecutableIdentity, dir string, env []string, args ...string) (stdout, stderr []byte, retErr error) {
	return runManifestCommandWithIdentityIO(ctx, executable, expected, dir, env, nil, nil, args...)
}

// runManifestCommandWithIdentityIO is the handle-based command variant used by
// the synthetic Lean mechanics runner. Input is supplied on stdin and any
// additional files are inherited after the executable descriptor (descriptor
// 3), so callers never need to execute or read a racy workspace pathname.
func runManifestCommandWithIdentityIO(ctx context.Context, executable string, expected *manifestExecutableIdentity, dir string, env []string, stdin []byte, extraFiles []*os.File, args ...string) (stdout, stderr []byte, retErr error) {
	if expected == nil {
		return nil, nil, fmt.Errorf("manifest command %s has no inspected executable identity", executable)
	}
	if !manifestProcessSupported || !manifestHandleExecutionSupported {
		return nil, nil, fmt.Errorf("manifest command execution requires Linux identity-bound handles")
	}
	if path, ok := manifestEnvironmentValue(env, "PATH"); ok {
		if err := validateManifestPATH(path); err != nil {
			return nil, nil, fmt.Errorf("unsafe manifest command PATH: %w", err)
		}
	}

	cmd := exec.CommandContext(ctx, manifestHandleCommandPath, args...)
	if len(cmd.Args) > 0 {
		cmd.Args[0] = executable
	}
	cmd.Dir = dir
	cmd.Env = env
	configureManifestCommand(cmd)
	cmd.WaitDelay = manifestCommandWaitDelay
	var outBuf, errBuf bytes.Buffer
	cmd.Stdout = &outBuf
	cmd.Stderr = &errBuf
	if stdin != nil {
		cmd.Stdin = bytes.NewReader(stdin)
	}

	if manifestExecutableTestHook != nil {
		manifestExecutableTestHook(executable)
	}
	file, err := openManifestExecutableForExecution(executable)
	if err != nil {
		return nil, nil, fmt.Errorf("open bound manifest executable %s: %w", executable, err)
	}
	defer func() { _ = file.Close() }()
	current, err := manifestExecutableIdentityFromHandle(file, executable)
	if err != nil {
		return nil, nil, fmt.Errorf("inspect bound manifest executable %s: %w", executable, err)
	}
	if err := checkManifestExecutableIdentityHandle(executable, current, *expected); err != nil {
		return nil, nil, err
	}

	if _, err := file.Seek(0, io.SeekStart); err != nil {
		return nil, nil, fmt.Errorf("rewind bound manifest executable %s: %w", executable, err)
	}
	if err := bindManifestCommandToHandle(cmd, file, extraFiles...); err != nil {
		return nil, nil, fmt.Errorf("bind manifest executable %s to inspected handle: %w", executable, err)
	}

	if manifestExecutablePostCheckTestHook != nil {
		manifestExecutablePostCheckTestHook(executable)
	}
	if err := cmd.Start(); err != nil {
		if ctxErr := ctx.Err(); ctxErr != nil {
			return nil, nil, ctxErr
		}
		return nil, nil, fmt.Errorf("start %s: %w", executable, err)
	}
	defer func() {
		if cleanupErr := manifestKillProcessGroup(cmd); cleanupErr != nil {
			retErr = errors.Join(retErr, cleanupErr)
		}
	}()
	if err := cmd.Wait(); err != nil {
		if ctxErr := ctx.Err(); ctxErr != nil {
			return nil, nil, ctxErr
		}
		detail := strings.TrimSpace(errBuf.String())
		if detail == "" {
			detail = strings.TrimSpace(outBuf.String())
		}
		if detail != "" {
			return nil, nil, fmt.Errorf("command %s failed: %w: %s", executable, err, detail)
		}
		return nil, nil, fmt.Errorf("command %s failed: %w", executable, err)
	}
	return outBuf.Bytes(), errBuf.Bytes(), nil
}

func manifestEffectiveElanHome() (string, error) {
	elanHome := os.Getenv("ELAN_HOME")
	if elanHome == "" {

		elanHome = filepath.Join(os.Getenv("HOME"), ".elan")
	}
	checked, err := manifestSafeElanHome(elanHome)
	if err != nil {
		return "", fmt.Errorf("unsafe ELAN_HOME %q: %w", elanHome, err)
	}
	return checked, nil
}

func manifestToolEnvironment() ([]string, error) {
	env := make([]string, 0, len(os.Environ())+2)
	for _, entry := range os.Environ() {
		if !strings.HasPrefix(entry, "ELAN_TOOLCHAIN=") && !strings.HasPrefix(entry, "ELAN_HOME=") {
			env = append(env, entry)
		}
	}

	elanHome, err := manifestEffectiveElanHome()
	if err != nil {
		return nil, err
	}
	env = append(env, "ELAN_HOME="+elanHome)
	return append(env, "ELAN_TOOLCHAIN="+PinnedLeanToolchain), nil
}

func manifestSafeElanHome(value string) (string, error) {
	return manifestCheckedElanHome(value)
}

// manifestCheckedElanHome accepts only an existing, absolute, canonical
// directory. Lstat verifies every component without following a symlink; on
// platforms with the no-follow primitive, the opened handle must also be the
// same directory. EvalSymlinks equality is a second fail-closed check against
// symlink resolution or an uncanonical path.
func manifestCheckedElanHome(value string) (string, error) {
	if value == "" {
		return "", nil
	}
	if !filepath.IsAbs(value) {
		return "", fmt.Errorf("ELAN_HOME is not absolute")
	}
	if !utf8.ValidString(value) {
		return "", fmt.Errorf("ELAN_HOME is not valid UTF-8")
	}
	for _, r := range value {
		if unicode.IsControl(r) || r == '\u2028' || r == '\u2029' {
			return "", fmt.Errorf("ELAN_HOME contains a control character %U", r)
		}
	}
	clean := filepath.Clean(value)
	if clean != value {
		return "", fmt.Errorf("ELAN_HOME is not a canonical path")
	}

	root := clean
	for {
		parent := filepath.Dir(root)
		if parent == root {
			break
		}
		root = parent
	}
	rel, err := filepath.Rel(root, clean)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(os.PathSeparator)) {
		return "", fmt.Errorf("ELAN_HOME escapes its filesystem root")
	}
	components := []string{root}
	if rel != "." {
		current := root
		for _, component := range strings.Split(rel, string(os.PathSeparator)) {
			current = filepath.Join(current, component)
			components = append(components, current)
		}
	}
	var finalInfo os.FileInfo
	for _, component := range components {
		info, err := os.Lstat(component)
		if err != nil {
			return "", fmt.Errorf("inspect ELAN_HOME component %s: %w", component, err)
		}
		if !info.IsDir() || info.Mode()&os.ModeSymlink != 0 {
			return "", fmt.Errorf("ELAN_HOME component %s is not a real directory", component)
		}
		if manifestFileNoFollowSupported {
			file, err := openManifestFileNoFollow(component)
			if err != nil {
				return "", fmt.Errorf("open ELAN_HOME component %s without following symlinks: %w", component, err)
			}
			openedInfo, statErr := file.Stat()
			closeErr := file.Close()
			if statErr != nil {
				return "", fmt.Errorf("stat ELAN_HOME component %s: %w", component, statErr)
			}
			if closeErr != nil {
				return "", fmt.Errorf("close ELAN_HOME component %s: %w", component, closeErr)
			}
			if !openedInfo.IsDir() || !os.SameFile(info, openedInfo) || openedInfo.Mode()&os.ModeSymlink != 0 {
				return "", fmt.Errorf("ELAN_HOME component %s changed during verification", component)
			}
			info = openedInfo
		}
		finalInfo = info
	}
	if finalInfo == nil || finalInfo.Mode().Perm()&0o200 == 0 {
		return "", fmt.Errorf("ELAN_HOME is not an owner-writable directory")
	}
	canonical, err := filepath.EvalSymlinks(clean)
	if err != nil {
		return "", fmt.Errorf("resolve ELAN_HOME: %w", err)
	}
	if filepath.Clean(canonical) != clean {
		return "", fmt.Errorf("ELAN_HOME contains a symlink or is not canonical")
	}
	return clean, nil
}
