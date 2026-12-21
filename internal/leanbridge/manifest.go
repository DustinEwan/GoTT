// Package leanbridge contains the GoTT-to-Lean verification boundary.
//
// Manifest generation is intentionally ephemeral. The authoritative manifest
// is produced by microPi's pinned Lean generator, never maintained as a GoTT
// registry. A ManifestSession owns a private temporary directory and must be
// closed by its caller.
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
	"strconv"
	"strings"
	"sync"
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
	// PinnedMicroPiRevision is the complete Git revision accepted for real
	// generation. A checkout at any other revision is not a pinned input.
	PinnedMicroPiRevision = "239a85897ff3d844a7dd327b06d79f2b2b60c863"

	defaultManifestTimeout   = 10 * time.Minute
	manifestCommandWaitDelay = 2 * time.Second
)

// ManifestOptions identifies the pinned microPi checkout and optional process
// controls. MicroPiDir is the repository root, not its formal subdirectory.
// If MicroPiDir is empty, GOTT_MICROPI_DIR is consulted; otherwise generation
// fails rather than silently selecting an unpinned checkout. Real generation
// additionally requires HEAD to equal PinnedMicroPiRevision and a clean Git
// source/tree state. TempDir is a required absolute parent outside that source;
// generation never implicitly uses the process temporary directory or cwd.
type ManifestOptions struct {
	MicroPiDir string
	Lake       string // executable name or path; defaults to "lake"
	TempDir    string // required absolute parent directory outside MicroPiDir
	Timeout    time.Duration
}

// ManifestItem is one authoritative Lean claim. Go and Tests are retained so
// malformed source metadata is not silently discarded. Domain is optional in
// microPi's current schema 1 output; when present it must be one unquoted Lean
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

// Manifest is a validated structural view of microPi's c-sexp manifest.
// Parsing alone does not prove that declaration hashes are current or that the
// manifest is ready for verification. Only GenerateManifest authenticates a
// live Lean report, using its private validation path; callers loading an
// artifact from elsewhere cannot manufacture that authentication.
type Manifest struct {
	Schema    int
	Toolchain string
	Items     []ManifestItem

	// live is set only after the private live-validation path successfully
	// compares this exact structural value with a report obtained from Lean.
	// It is deliberately unexported: parsed or hand-built metadata cannot claim
	// live authentication.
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

// ManifestSession owns an ephemeral manifest and its private temporary
// directory. Manifest, StructuralManifest, and Bytes fail after Close,
// preventing use of an artifact whose backing files have been removed.
type ManifestSession struct {
	mu       sync.Mutex
	manifest *Manifest
	data     []byte
	dir      string
	closed   bool
	closeErr error
	// removeAll is private and defaults to os.RemoveAll. Tests can inject a
	// failure to prove that Close retries a partially completed removal.
	removeAll func(string) error
}

// ParseManifest parses and structurally validates one microPi schema 1
// c-sexp manifest. A missing domain is retained for structural inspection of
// current schema 1 output, but a present domain must be a valid unquoted Lean
// qualified name. Parsing does not contact Lean or validate live declaration
// hashes or verification readiness; GenerateManifest performs the live hash
// check for real artifacts.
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
		// Domain and DomainHash are forward-compatible extensions. Current
		// microPi schema 1 manifests may omit both for structural inspection;
		// a present domain always requires its live declaration hash.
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
			// Lean's anonymous name is not a declaration/reference.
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
// Current microPi schema 1 output may omit domains, and GoTT never invents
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
	// A failed revalidation must not leave an earlier authentication usable.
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

type manifestToolHomes struct {
	home string
	xdg  string
}

type manifestToolHomesContextKey struct{}

func manifestToolHomesFromContext(ctx context.Context) (manifestToolHomes, bool) {
	if ctx == nil {
		return manifestToolHomes{}, false
	}
	homes, ok := ctx.Value(manifestToolHomesContextKey{}).(manifestToolHomes)
	return homes, ok && homes.home != "" && homes.xdg != ""
}

// manifestExecutableIdentitiesContextKey carries the identities captured when
// Git and Lake were selected. It is intentionally separate from tool paths so
// a later lookup cannot silently replace the expected executable.
type manifestExecutableIdentitiesContextKey struct{}
type manifestExecutableIdentities map[string]manifestExecutableIdentity

func manifestWithExecutableIdentity(ctx context.Context, executable string, identity manifestExecutableIdentity) context.Context {
	existing, _ := ctx.Value(manifestExecutableIdentitiesContextKey{}).(manifestExecutableIdentities)
	identities := make(manifestExecutableIdentities, len(existing)+1)
	for path, bound := range existing {
		identities[path] = bound
	}
	// The first selection for a pathname is authoritative. In particular, a
	// second Git/Lake lookup of the same path must not promote a replacement
	// to the expected identity for commands already bound to the first tool.
	if _, exists := identities[executable]; exists {
		return ctx
	}
	identities[executable] = identity
	return context.WithValue(ctx, manifestExecutableIdentitiesContextKey{}, identities)
}

func manifestExecutableIdentityFromContext(ctx context.Context, executable string) (manifestExecutableIdentity, bool) {
	if ctx == nil {
		return manifestExecutableIdentity{}, false
	}
	identities, ok := ctx.Value(manifestExecutableIdentitiesContextKey{}).(manifestExecutableIdentities)
	if !ok {
		return manifestExecutableIdentity{}, false
	}
	identity, ok := identities[executable]
	return identity, ok
}

type manifestTempParentContextKey struct{}

// manifestTempParentFromContext returns the session-specific parent installed
// by GenerateManifest after canonicalization and source-containment checks.
// It deliberately has no process-TMPDIR or working-directory fallback.
func manifestTempParentFromContext(ctx context.Context) (string, bool) {
	if ctx == nil {
		return "", false
	}
	parent, ok := ctx.Value(manifestTempParentContextKey{}).(string)
	if !ok || parent == "" || !filepath.IsAbs(parent) {
		return "", false
	}
	return filepath.Clean(parent), true
}

// manifestCanonicalTempParent validates the process environment and the
// explicitly supplied parent before any helper can create a temporary path.
// A relative TMPDIR is hostile even when TempDir itself is absolute: child
// Git/Lake processes inherit the environment and must never resolve it against
// their working directory.
func manifestCanonicalTempParent(tempParent string) (string, error) {
	if tmpdir := os.Getenv("TMPDIR"); tmpdir != "" && !filepath.IsAbs(tmpdir) {
		return "", fmt.Errorf("ephemeral manifest TMPDIR %q must be absolute; refusing relative process temporary directory", tmpdir)
	}
	if tempParent == "" {
		return "", fmt.Errorf("ephemeral manifest temp parent is empty; ManifestOptions.TempDir is required")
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

func manifestRequireTempParentOutsideSource(tempParent, sourceRoot string) error {
	if manifestPathWithin(sourceRoot, tempParent) {
		return fmt.Errorf("ephemeral manifest temp parent %s must be outside microPi source root %s", tempParent, sourceRoot)
	}
	return manifestRequireTempParentOutsideEnclosingGitWorktree(tempParent)
}

// manifestRequireTempParentOutsideEnclosingGitWorktree checks the filesystem,
// rather than asking Git, whether the canonical temp parent is inside any
// enclosing worktree or bare repository. Either kind's local config could
// otherwise supply include.path, url.insteadOf, protocol.ext.allow, or an
// external transport during the initial clone even with the sanitized Git
// environment. A bare repository has no .git entry, so its complete marker set
// is checked independently at every filesystem ancestor.
func manifestRequireTempParentOutsideEnclosingGitWorktree(tempParent string) error {
	for current := filepath.Clean(tempParent); ; {
		marker := filepath.Join(current, ".git")
		_, err := os.Lstat(marker)
		if err == nil {
			// A .git file is a linked worktree, a directory is a repository, and
			// a symlink or other entry must not be allowed to disguise either.
			return fmt.Errorf("ephemeral manifest temp parent %s is inside enclosing Git worktree %s", tempParent, current)
		}
		if !os.IsNotExist(err) {
			return fmt.Errorf("inspect enclosing Git worktree metadata at %s: %w", marker, err)
		}

		bare := true
		for _, name := range []string{"HEAD", "objects", "refs", "config"} {
			marker := filepath.Join(current, name)
			_, err := os.Lstat(marker)
			if os.IsNotExist(err) {
				bare = false
				continue
			}
			if err != nil {
				return fmt.Errorf("inspect enclosing bare Git repository metadata at %s: %w", marker, err)
			}
		}
		if bare {
			return fmt.Errorf("ephemeral manifest temp parent %s is inside enclosing bare Git repository %s", tempParent, current)
		}

		parent := filepath.Dir(current)
		if parent == current {
			return nil
		}
		current = parent
	}
}

func manifestLeanVersionMatches(output string) bool {
	// Lean's version probe is authenticated as one printable-ASCII line. Strip
	// at most one trailing LF, then reject every other byte outside 0x20-0x7e;
	// this also rejects embedded LF, CR, C0/C1 controls, DEL, and Unicode.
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
	// Capture the complete version token, not a numeric prefix. Parentheses
	// are excluded from metadata so a forged second version cannot be hidden.
	versionRE := regexp.MustCompile(`^Lean \(version ([^,() ]+)(?:, [^()]*)?\)$`)
	match := versionRE.FindStringSubmatch(output)
	expectedVersion := strings.TrimPrefix(PinnedLeanToolchain, "leanprover/lean4:v")
	return len(match) == 2 && match[1] == expectedVersion
}

// GenerateManifest creates a private temporary directory and an independent
// temporary clone at the pinned revision, asks the pinned microPi/Lake
// toolchain to generate the manifest twice, requires byte-identical output,
// and independently asks Lean for every declaration hash. Any failure removes
// the temporary directory and returns an error. Real schema 1 domain extensions
// are rejected because no independent expected-domain authority exists.
//
// The returned session must be closed and is constructor-only: obtain it from
// GenerateManifest rather than constructing ManifestSession literals. Generation
// validates source metadata and live hashes, but is structural only when domains
// are absent. Use Manifest for a verification-gated copy, or StructuralManifest
// and Bytes for explicit inspection and migration of structural-only callers;
// neither inspection path asserts implementation readiness.
func GenerateManifest(ctx context.Context, opts ManifestOptions) (session *ManifestSession, retErr error) {
	// Handle-bound execution is a generation prerequisite, not an optional
	// optimization. Reject unsupported platforms before consulting ELAN_HOME,
	// HOME, or any other environment-dependent fallback, and before looking up
	// tools, creating directories, or starting any process.
	if !manifestProcessSupported || !manifestHandleExecutionSupported {
		return nil, fmt.Errorf("manifest generation requires Linux identity-bound executable handles; refusing all process execution")
	}
	// ELAN_HOME is an input to Lake and Lean, not a preference to silently
	// discard. On supported platforms, validate the effective explicit value or
	// conventional HOME fallback before tool lookup, directory creation, or
	// process startup.
	if _, err := manifestEffectiveElanHome(); err != nil {
		return nil, err
	}
	if ctx == nil {
		return nil, fmt.Errorf("manifest generation requires a non-nil context")
	}
	if opts.MicroPiDir == "" {
		opts.MicroPiDir = os.Getenv("GOTT_MICROPI_DIR")
	}
	if opts.MicroPiDir == "" {
		return nil, fmt.Errorf("microPi checkout is required (set ManifestOptions.MicroPiDir or GOTT_MICROPI_DIR)")
	}
	if opts.Timeout < 0 {
		return nil, fmt.Errorf("manifest timeout cannot be negative")
	}
	if opts.Timeout == 0 {
		opts.Timeout = defaultManifestTimeout
	}
	tempParent, err := manifestCanonicalTempParent(opts.TempDir)
	if err != nil {
		return nil, err
	}
	sourceRoot, err := canonicalManifestRepoRoot(opts.MicroPiDir)
	if err != nil {
		return nil, fmt.Errorf("resolve canonical microPi repository root: %w", err)
	}
	// Check containment before creating the session or authenticating with
	// Git. Every later helper receives the canonical, session-specific parent.
	if err := manifestRequireTempParentOutsideSource(tempParent, sourceRoot); err != nil {
		return nil, err
	}
	runCtx, cancel := context.WithTimeout(ctx, opts.Timeout)
	defer cancel()
	var snapshotLock *manifestSnapshotLock
	dir, err := os.MkdirTemp(tempParent, "gott-leanbridge-manifest-")
	if err != nil {
		return nil, fmt.Errorf("create ephemeral manifest directory: %w", err)
	}
	defer func() {
		if session != nil {
			return
		}
		if cleanupErr := removeManifestSessionDir(dir, snapshotLock); cleanupErr != nil {
			cleanupErr = fmt.Errorf("clean up ephemeral manifest directory: %w", cleanupErr)
			if retErr == nil {
				retErr = cleanupErr
			} else {
				retErr = errors.Join(retErr, cleanupErr)
			}
		}
	}()
	canonicalDir, err := canonicalManifestRepoRoot(dir)
	if err != nil {
		return nil, fmt.Errorf("resolve ephemeral manifest directory: %w", err)
	}
	if !manifestPathWithin(tempParent, canonicalDir) {
		return nil, fmt.Errorf("ephemeral manifest directory %s escaped validated temp parent %s", canonicalDir, tempParent)
	}
	dir = canonicalDir
	if err := manifestRequireTempParentOutsideSource(dir, sourceRoot); err != nil {
		return nil, err
	}

	// Git, Lake, and Lean need real writable homes for their isolated state.
	// Keep them inside the session directory so cleanup removes every artifact,
	// while Git's global/system configuration remains independently disabled.
	toolHomes := manifestToolHomes{
		home: filepath.Join(dir, "tool-home"),
		xdg:  filepath.Join(dir, "xdg-config"),
	}
	for _, home := range []string{toolHomes.home, toolHomes.xdg} {
		if err := os.MkdirAll(home, 0o700); err != nil {
			return nil, fmt.Errorf("create writable manifest tool home: %w", err)
		}
	}
	runCtx = context.WithValue(runCtx, manifestToolHomesContextKey{}, toolHomes)
	runCtx = context.WithValue(runCtx, manifestTempParentContextKey{}, dir)
	gitPath, gitIdentity, err := manifestLookPathWithIdentity("git", manifestGitEnv(runCtx))
	if err != nil {
		return nil, fmt.Errorf("find Git executable for pinned microPi source: %w", err)
	}
	runCtx = manifestWithExecutableIdentity(runCtx, gitPath, gitIdentity)
	sourceRoot, err = verifyPinnedMicroPiSourceWithGit(runCtx, sourceRoot, gitPath, dir)
	if err != nil {
		return nil, err
	}
	if err := manifestRequireTempParentOutsideSource(dir, sourceRoot); err != nil {
		return nil, err
	}
	lake := opts.Lake
	if lake == "" {
		lake = "lake"
	}
	lakeEnv, err := manifestLakeEnv(runCtx)
	if err != nil {
		return nil, err
	}
	lakePath, lakeIdentity, err := manifestLookPathWithIdentity(lake, lakeEnv)
	if err != nil {
		return nil, fmt.Errorf("find Lake executable %q: %w", lake, err)
	}
	runCtx = manifestWithExecutableIdentity(runCtx, lakePath, lakeIdentity)

	// Never run Lake in the caller's mutable checkout. The clone is made from
	// the already authenticated source repository, checked out at the explicit
	// pinned object ID, and authenticated again before it is used. Keep the
	// canonical verified root returned by the clone for every later path.
	verified, err := clonePinnedMicroPiSnapshot(runCtx, gitPath, sourceRoot, dir)
	if err != nil {
		return nil, err
	}
	verified, err = verifyPinnedMicroPiSourceWithGit(runCtx, verified, gitPath, dir)
	if err != nil {
		return nil, fmt.Errorf("recheck cloned snapshot identity: %w", err)
	}
	formalDir := filepath.Join(verified, "formal")
	toolchainData, err := readManifestRegularFile(filepath.Join(formalDir, "lean-toolchain"))
	if err != nil {
		return nil, fmt.Errorf("read pinned Lean toolchain from snapshot: %w", err)
	}
	if strings.TrimSpace(string(toolchainData)) != PinnedLeanToolchain {
		return nil, fmt.Errorf("microPi Lean toolchain %q does not match pinned toolchain %q", strings.TrimSpace(string(toolchainData)), PinnedLeanToolchain)
	}

	// Lake needs its ignored .lake directory for generated config and build
	// outputs. Lock the complete pinned snapshot before starting Lake, granting
	// writes only below that dedicated subtree. The parent directories remain
	// read-only, so Lake cannot create .lake itself after locking.
	buildOutputRoot := filepath.Join(formalDir, ".lake")
	if err := os.MkdirAll(buildOutputRoot, 0o755); err != nil {
		return nil, fmt.Errorf("create dedicated Lake build-output subtree: %w", err)
	}
	snapshotLock, err = lockManifestSnapshotForBuild(verified, buildOutputRoot)
	if err != nil {
		return nil, fmt.Errorf("lock pinned microPi snapshot before Lake build: %w", err)
	}
	if _, _, err := runManifestLake(runCtx, lakePath, formalDir, "build", "Teamwork", "spec-manifest"); err != nil {
		return nil, fmt.Errorf("build pinned microPi Teamwork modules and manifest generator: %w", err)
	}
	if err := snapshotLock.seal(); err != nil {
		return nil, fmt.Errorf("lock pinned snapshot and Lake outputs after build: %w", err)
	}
	// Authenticate the source immediately after the build as well as after
	// generation. This catches content changes that restored modes could hide.
	verified, err = verifyPinnedMicroPiSourceWithGit(runCtx, verified, gitPath, dir)
	if err != nil {
		return nil, fmt.Errorf("recheck immutable snapshot identity after build: %w", err)
	}
	tools, err := prepareManifestLockedTools(runCtx, lakePath, formalDir, dir, snapshotLock)
	if err != nil {
		return nil, err
	}
	// The source and every required build output are read-only during all
	// generation and hash probes. Only the session output directory remains
	// writable, and it is strictly outside both locked trees.

	// Authenticate the exact executable that will also perform the live hash
	// probe. Do not ask Lake to select a separate `env lean` for this check.
	leanPath := tools.lean
	versionOut, versionErrOut, err := runManifestCommandWithIdentity(runCtx, leanPath, &tools.leanIdentity, tools.sourceDir, tools.env, "--version")
	if err != nil {
		return nil, fmt.Errorf("check pinned Lean toolchain: %w", err)
	}
	if !manifestLeanVersionMatches(string(versionOut)) {
		expectedVersion := strings.TrimPrefix(PinnedLeanToolchain, "leanprover/lean4:v")
		return nil, fmt.Errorf("Lean toolchain mismatch: got %q, want exact version %s (stderr %s)", strings.TrimSpace(string(versionOut)), expectedVersion, strings.TrimSpace(string(versionErrOut)))
	}
	if err := snapshotLock.verify(); err != nil {
		return nil, fmt.Errorf("snapshot write protection failed after Lean version check: %w", err)
	}

	firstPath := filepath.Join(dir, ManifestFilename)
	secondPath := filepath.Join(dir, "spec_manifest.second.csexp")
	_, _, err = runManifestCommandWithIdentity(runCtx, tools.generator, &tools.generatorIdentity, tools.sourceDir, tools.env, firstPath)
	if err != nil {
		return nil, fmt.Errorf("generate microPi manifest: %w", err)
	}
	if err := snapshotLock.verify(); err != nil {
		return nil, fmt.Errorf("snapshot write protection failed after manifest generation: %w", err)
	}
	if manifestSnapshotTestHook != nil {
		if err := manifestSnapshotTestHook(snapshotLock); err != nil {
			return nil, fmt.Errorf("manifest snapshot test hook: %w", err)
		}
		if err := snapshotLock.verify(); err != nil {
			return nil, fmt.Errorf("snapshot write protection changed during manifest generation: %w", err)
		}
	}
	_, _, err = runManifestCommandWithIdentity(runCtx, tools.generator, &tools.generatorIdentity, tools.sourceDir, tools.env, secondPath)
	if err != nil {
		return nil, fmt.Errorf("generate second microPi manifest: %w", err)
	}
	if err := snapshotLock.verify(); err != nil {
		return nil, fmt.Errorf("snapshot write protection failed after second manifest generation: %w", err)
	}
	first, err := readManifestRegularFile(firstPath)
	if err != nil {
		return nil, fmt.Errorf("read generated manifest: %w", err)
	}
	second, err := readManifestRegularFile(secondPath)
	if err != nil {
		return nil, fmt.Errorf("read second generated manifest: %w", err)
	}
	if !bytes.Equal(first, second) {
		return nil, fmt.Errorf("microPi manifest generation is not deterministic: outputs differ")
	}

	manifest, err := ParseManifest(first)
	if err != nil {
		return nil, fmt.Errorf("validate generated manifest: %w", err)
	}
	if err := rejectUnsupportedManifestDomains(manifest); err != nil {
		return nil, err
	}
	probeSource, err := manifestDeclarationHashProbe(manifest)
	if err != nil {
		return nil, fmt.Errorf("build live Lean declaration/domain probe: %w", err)
	}
	probePath := filepath.Join(dir, "declaration_hashes.lean")
	if err := os.WriteFile(probePath, []byte(probeSource), 0o600); err != nil {
		return nil, fmt.Errorf("write temporary Lean declaration hash probe: %w", err)
	}
	hashOut, hashErrOut, err := runManifestCommandWithIdentity(runCtx, leanPath, &tools.leanIdentity, tools.sourceDir, tools.env, probePath)
	if err != nil {
		return nil, fmt.Errorf("read live Lean declaration hashes: %w", err)
	}
	if err := snapshotLock.verify(); err != nil {
		return nil, fmt.Errorf("snapshot write protection failed after Lean hash probe: %w", err)
	}
	actual, err := parseManifestDeclarationHashes(hashOut)
	if err != nil {
		return nil, fmt.Errorf("parse live Lean declaration hashes: %w (stderr %s)", err, strings.TrimSpace(string(hashErrOut)))
	}
	// Real generation has no independent domain authority in schema 1. The
	// private validator receives nil expectedDomains, so domain extensions
	// cannot authenticate even if their live hash was recomputed.
	if err := manifest.validateDeclarationHashes(actual, nil); err != nil {
		return nil, fmt.Errorf("validate generated manifest against Lean: %w", err)
	}
	verified, err = verifyPinnedMicroPiSourceWithGit(runCtx, verified, gitPath, dir)
	if err != nil {
		return nil, fmt.Errorf("recheck immutable snapshot identity after generation: %w", err)
	}
	canonicalSourceRoot, err := verifyPinnedMicroPiSourceWithGit(runCtx, sourceRoot, gitPath, dir)
	if err != nil {
		return nil, fmt.Errorf("recheck pinned source identity after generation: %w", err)
	}
	if err := requireSameManifestTree(runCtx, gitPath, canonicalSourceRoot, verified, dir); err != nil {
		return nil, fmt.Errorf("recheck snapshot tree identity after generation: %w", err)
	}

	return &ManifestSession{
		manifest: manifest,
		data:     append([]byte(nil), first...),
		dir:      dir,
		removeAll: func(path string) error {
			return removeManifestSessionDir(path, snapshotLock)
		},
	}, nil
}

// rejectUnsupportedManifestDomains fails closed for real schema 1 artifacts.
// Schema 1 has no independent authoritative expected-domain binding; accepting
// a domain and a freshly recomputed hash would merely authenticate the
// manifest's own assertion. Upstream must provide that binding before real
// domain extensions can be enabled.
func rejectUnsupportedManifestDomains(m *Manifest) error {
	for _, item := range m.Items {
		if item.Domain != "" || item.DomainHash != "" {
			return fmt.Errorf("spec %s has schema 1 domain metadata without an independent authoritative expected-domain binding; real domain extensions are unsupported", item.ID)
		}
	}
	return nil
}

// verifyPinnedMicroPiSource retains the small private helper used by tests and
// other same-package callers. Generation uses the root-returning variant so it
// can clone from the canonical repository root.
func verifyPinnedMicroPiSource(ctx context.Context, root string) error {
	_, err := verifyPinnedMicroPiSourceRoot(ctx, root)
	return err
}

func verifyPinnedMicroPiSourceRoot(ctx context.Context, root string) (string, error) {
	tempParent, ok := manifestTempParentFromContext(ctx)
	if !ok {
		return "", fmt.Errorf("pinned microPi verification requires a validated absolute session temp parent")
	}
	gitPath, gitIdentity, err := manifestLookPathWithIdentity("git", manifestGitEnv(ctx))
	if err != nil {
		return "", fmt.Errorf("find Git executable for pinned microPi source: %w", err)
	}
	ctx = manifestWithExecutableIdentity(ctx, gitPath, gitIdentity)
	return verifyPinnedMicroPiSourceWithGit(ctx, root, gitPath, tempParent)
}

// verifyPinnedMicroPiSourceWithGit authenticates the canonical repository root,
// exact revision, and clean worktree. All Git commands receive a sanitized
// environment, so GIT_DIR/GIT_WORK_TREE and related variables cannot redirect
// repository discovery or configuration. The explicit temp parent is validated
// and kept outside the authenticated tree before any Git command or auth dir.
func verifyPinnedMicroPiSourceWithGit(ctx context.Context, root, gitPath, tempParent string) (string, error) {
	canonicalTempParent, err := manifestCanonicalTempParent(tempParent)
	if err != nil {
		return "", err
	}
	canonicalRoot, err := canonicalManifestRepoRoot(root)
	if err != nil {
		return "", fmt.Errorf("resolve canonical microPi repository root: %w", err)
	}
	if err := manifestRequireTempParentOutsideSource(canonicalTempParent, canonicalRoot); err != nil {
		return "", err
	}
	revision, tree, err := manifestPinnedSourceIdentity(ctx, gitPath, canonicalRoot, canonicalTempParent)
	if err != nil {
		return "", err
	}
	if err := manifestVerifyIsolatedGitSource(ctx, gitPath, canonicalRoot, revision, tree, canonicalTempParent); err != nil {
		return "", fmt.Errorf("authenticate microPi source with isolated Git metadata: %w", err)
	}
	return canonicalRoot, nil
}

func manifestGitTree(ctx context.Context, gitPath, root, tempParent string) (string, error) {
	_, tree, err := manifestPinnedSourceIdentity(ctx, gitPath, root, tempParent)
	return tree, err
}

func validGitObjectID(id string) bool {
	if len(id) != 40 {
		return false
	}
	for _, c := range id {
		if (c < '0' || c > '9') && (c < 'a' || c > 'f') {
			return false
		}
	}
	return true
}

func requireSameManifestTree(ctx context.Context, gitPath, sourceRoot, snapshotRoot, tempParent string) error {
	sourceTree, err := manifestGitTree(ctx, gitPath, sourceRoot, tempParent)
	if err != nil {
		return fmt.Errorf("read source tree: %w", err)
	}
	snapshotTree, err := manifestGitTree(ctx, gitPath, snapshotRoot, tempParent)
	if err != nil {
		return fmt.Errorf("read snapshot tree: %w", err)
	}
	if sourceTree != snapshotTree {
		return fmt.Errorf("snapshot tree %s does not match pinned source tree %s", snapshotTree, sourceTree)
	}
	return nil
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

func canonicalManifestReportedRoot(base string, output []byte) (string, error) {
	text := strings.TrimSuffix(string(output), "\n")
	text = strings.TrimSuffix(text, "\r")
	if text == "" || strings.ContainsAny(text, "\r\n") {
		return "", fmt.Errorf("Git returned an invalid repository root %q", text)
	}
	if !filepath.IsAbs(text) {
		text = filepath.Join(base, text)
	}
	return canonicalManifestRepoRoot(text)
}

// clonePinnedMicroPiSnapshot creates an independent object database and worktree
// at the explicit pinned revision. A local clone with --no-hardlinks copies all
// objects, including an unreachable pinned object, without sharing object files.
// Transport clones can omit an unreachable object, so transport mode is
// deliberately not used here.
func clonePinnedMicroPiSnapshot(ctx context.Context, gitPath, sourceRoot, parent string) (string, error) {
	canonicalParent, err := manifestCanonicalTempParent(parent)
	if err != nil {
		return "", err
	}
	canonicalSourceRoot, err := canonicalManifestRepoRoot(sourceRoot)
	if err != nil {
		return "", fmt.Errorf("resolve canonical microPi repository root: %w", err)
	}
	if err := manifestRequireTempParentOutsideSource(canonicalParent, canonicalSourceRoot); err != nil {
		return "", err
	}
	snapshot := filepath.Join(canonicalParent, "micropi-snapshot")
	// An empty template prevents destination hooks and other template-provided
	// configuration from entering the disposable clone. The template lives
	// outside both authenticated trees and is removed with the clone attempt.
	templateDir, err := os.MkdirTemp(canonicalParent, "gott-manifest-git-template-")
	if err != nil {
		return "", fmt.Errorf("create empty Git clone template: %w", err)
	}
	defer func() { _ = os.RemoveAll(templateDir) }()
	_, _, err = runManifestGit(ctx, gitPath, canonicalParent, "clone", "--no-checkout", "--no-hardlinks", "--quiet", "--template="+templateDir, "--", canonicalSourceRoot, snapshot)
	if err != nil {
		return "", fmt.Errorf("clone pinned microPi source into immutable snapshot: %w", err)
	}
	if _, _, err := runManifestGit(ctx, gitPath, snapshot, "checkout", "--detach", PinnedMicroPiRevision); err != nil {
		return "", fmt.Errorf("check out pinned microPi snapshot revision: %w", err)
	}
	verified, err := verifyPinnedMicroPiSourceWithGit(ctx, snapshot, gitPath, canonicalParent)
	if err != nil {
		return "", fmt.Errorf("authenticate cloned microPi snapshot: %w", err)
	}
	if err := requireSameManifestTree(ctx, gitPath, canonicalSourceRoot, verified, canonicalParent); err != nil {
		return "", fmt.Errorf("verify cloned snapshot tree identity: %w", err)
	}
	return verified, nil
}

// Manifest returns a deep copy only when every item passes
// ValidateForVerification. A structurally valid session with missing or
// malformed domains therefore cannot be mistaken for implementation-level
// ready metadata. Use StructuralManifest when inspection is the explicit goal.
func (s *ManifestSession) Manifest() (*Manifest, error) {
	manifest, err := s.StructuralManifest()
	if err != nil {
		return nil, err
	}
	if err := manifest.ValidateForVerification(); err != nil {
		return nil, fmt.Errorf("manifest is not ready for verification: %w", err)
	}
	return manifest, nil
}

// StructuralManifest returns a deep copy of the validated structural manifest
// without requiring semantic domains. It is for inspection only and does not
// establish implementation-level readiness.
func (s *ManifestSession) StructuralManifest() (*Manifest, error) {
	if s == nil {
		return nil, fmt.Errorf("manifest session is nil")
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return nil, fmt.Errorf("manifest session is closed")
	}
	return cloneManifest(s.manifest), nil
}

// Bytes returns a copy of the exact validated manifest bytes. The bytes are a
// structural artifact; inspection does not establish live authentication or
// implementation-level readiness.
func (s *ManifestSession) Bytes() ([]byte, error) {
	if s == nil {
		return nil, fmt.Errorf("manifest session is nil")
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return nil, fmt.Errorf("manifest session is closed")
	}
	return append([]byte(nil), s.data...), nil
}

// Close removes the session's temporary directory. It is idempotent after a
// successful removal and methods that return artifacts fail after the first
// Close. If removal partially fails, a later Close retries removal; the
// artifact methods remain closed throughout.
func (s *ManifestSession) Close() error {
	if s == nil {
		return nil
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed && s.closeErr == nil {
		return nil
	}
	s.closed = true
	if s.dir == "" {
		s.closeErr = nil
		return nil
	}
	removeAll := s.removeAll
	if removeAll == nil {
		removeAll = os.RemoveAll
	}
	if err := removeAll(s.dir); err != nil {
		s.closeErr = fmt.Errorf("remove ephemeral manifest directory: %w", err)
		return s.closeErr
	}
	s.closeErr = nil
	return nil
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
	// Stat and Read use this same handle. The path cannot be swapped for a
	// symlink between a separate Lstat and ReadFile operations.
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

func runManifestLake(ctx context.Context, lake, dir string, args ...string) (stdout, stderr []byte, err error) {
	env, err := manifestLakeEnv(ctx)
	if err != nil {
		return nil, nil, err
	}
	stdout, stderr, err = runManifestCommand(ctx, lake, dir, env, args...)
	if err != nil {
		return nil, nil, fmt.Errorf("lake %s: %w", strings.Join(args, " "), err)
	}
	return stdout, stderr, nil
}

func runManifestGit(ctx context.Context, git, dir string, args ...string) (stdout, stderr []byte, err error) {
	return runManifestGitWithEnv(ctx, git, dir, manifestGitEnv(ctx), args...)
}

func runManifestGitWithEnv(ctx context.Context, git, dir string, env []string, args ...string) (stdout, stderr []byte, err error) {
	stdout, stderr, err = runManifestCommand(ctx, git, dir, env, manifestGitArgs(args)...)
	if err != nil {
		return nil, nil, fmt.Errorf("git %s: %w", strings.Join(args, " "), err)
	}
	return stdout, stderr, nil
}

// runManifestCommand starts each external command in its own process group on
// Unix. Cancellation kills that group, and WaitDelay prevents a descendant
// holding stdout/stderr open from extending the wait indefinitely. The deferred
// group cleanup also covers a parent that exits while leaving descendants.
func runManifestCommand(ctx context.Context, executable, dir string, env []string, args ...string) (stdout, stderr []byte, retErr error) {
	// Git and Lake carry the identity captured at selection in the context.
	// Reuse it for every command; recapturing here would authenticate a file
	// that replaced the selected tool between lookup and execution.
	if !manifestProcessSupported || !manifestHandleExecutionSupported {
		return nil, nil, fmt.Errorf("manifest command execution requires Linux identity-bound handles")
	}
	expected, bound := manifestExecutableIdentityFromContext(ctx, executable)
	if !bound {
		return nil, nil, fmt.Errorf("manifest command %s has no Git/Lake identity captured at selection", executable)
	}
	return runManifestCommandWithIdentity(ctx, executable, &expected, dir, env, args...)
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
	// Every command is created with the child's ExtraFiles path, never with a
	// pathname that could be resolved again by exec.LookPath. Args[0] remains
	// the original executable name for compatibility with diagnostics and
	// programs that inspect argv[0].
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

	// Retain the pre-verification hook for synthetic tamper tests. For an
	// identity-bound command, the pathname is inspected only through a newly
	// opened handle below; it is never used as the exec target.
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
	// Hashing leaves the descriptor at EOF. Rewind it before inheriting the
	// descriptor so script interpreters and other consumers start at byte 0.
	if _, err := file.Seek(0, io.SeekStart); err != nil {
		return nil, nil, fmt.Errorf("rewind bound manifest executable %s: %w", executable, err)
	}
	if err := bindManifestCommandToHandle(cmd, file, extraFiles...); err != nil {
		return nil, nil, fmt.Errorf("bind manifest executable %s to inspected handle: %w", executable, err)
	}

	// This hook runs after the handle identity check and binding. Replacing the
	// pathname here must not redirect Start: Linux executes the inherited handle.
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
		// An unset or empty explicit value selects the conventional fallback.
		// It is still an input that must pass the same validation; an absent or
		// invalid HOME therefore fails closed rather than disabling validation.
		elanHome = filepath.Join(os.Getenv("HOME"), ".elan")
	}
	checked, err := manifestSafeElanHome(elanHome)
	if err != nil {
		return "", fmt.Errorf("unsafe ELAN_HOME %q: %w", elanHome, err)
	}
	return checked, nil
}

func manifestLakeEnv(contexts ...context.Context) ([]string, error) {
	env := make([]string, 0, len(os.Environ())+2)
	for _, entry := range manifestGitEnv(contexts...) {
		if !strings.HasPrefix(entry, "ELAN_TOOLCHAIN=") && !strings.HasPrefix(entry, "ELAN_HOME=") {
			env = append(env, entry)
		}
	}
	// A fresh HOME must not hide an already installed Elan toolchain. Preserve
	// only an explicit, safe ELAN_HOME or the caller's conventional safe
	// installation location; Lake still writes its session state below the
	// fresh HOME. Every validation error is returned, never ignored in favor of
	// dropping the effective value.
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

// manifestEmptyTreeID is the well-known SHA-1 empty tree. GIT_ATTR_SOURCE
// makes Git read attributes from this tree instead of the mutable worktree;
// this is important because repository .gitattributes and info/attributes can
// otherwise apply clean/smudge filters or line-ending conversion during both
// authentication and checkout. The pinned revision is SHA-1, as enforced by
// validGitObjectID and PinnedMicroPiRevision.
const manifestEmptyTreeID = "4b825dc642cb6eb9a060e54bf8d69288fbee4904"

// manifestGitEnv removes all caller-supplied Git environment variables from
// both Git and Lake/Lean subprocesses. It then installs an isolated
// configuration/attribute environment. In particular, no caller value for
// GIT_DIR, GIT_WORK_TREE, includes, global config, or system config can redirect
// a pinned-source operation. Case folding is intentional for platforms with
// case-insensitive environment variables.
func manifestGitEnv(contexts ...context.Context) []string {
	var ctx context.Context
	if len(contexts) != 0 {
		ctx = contexts[0]
	}
	return manifestGitEnvWithOverridesForContext(ctx)
}

func manifestGitEnvWithOverrides(overrides ...string) []string {
	return manifestGitEnvWithOverridesForContext(nil, overrides...)
}

func manifestGitEnvWithOverridesForContext(ctx context.Context, overrides ...string) []string {
	// Production generation always installs real homes and a validated session
	// parent in its context. Without them, fail closed rather than silently
	// using the process temporary directory or the child's working directory.
	homes := manifestToolHomes{home: os.DevNull, xdg: os.DevNull}
	if configured, ok := manifestToolHomesFromContext(ctx); ok {
		homes = configured
	}
	tempParent, ok := manifestTempParentFromContext(ctx)
	if !ok {
		tempParent = os.DevNull
	}
	env := make([]string, 0, len(os.Environ())+13)
	for _, entry := range os.Environ() {
		name := entry
		if i := strings.IndexByte(entry, '='); i >= 0 {
			name = entry[:i]
		}
		upperName := strings.ToUpper(name)
		if upperName == "GIT" || strings.HasPrefix(upperName, "GIT_") || upperName == "HOME" || upperName == "XDG_CONFIG_HOME" || upperName == "TMPDIR" {
			continue
		}
		env = append(env, entry)
	}
	isolated := []string{
		"HOME=" + homes.home,
		"XDG_CONFIG_HOME=" + homes.xdg,
		"TMPDIR=" + tempParent,
		"GIT_CONFIG_GLOBAL=" + os.DevNull,
		"GIT_CONFIG_SYSTEM=" + os.DevNull,
		"GIT_CONFIG_NOSYSTEM=1",
		"GIT_ATTR_NOSYSTEM=1",
		"GIT_ATTR_SOURCE=" + manifestEmptyTreeID,
		"GIT_NO_REPLACE_OBJECTS=1",
		"GIT_OPTIONAL_LOCKS=0",
		"GIT_TERMINAL_PROMPT=0",
	}
	apply := func(entry string) {
		name := entry
		if i := strings.IndexByte(entry, '='); i >= 0 {
			name = entry[:i]
		}
		upperName := strings.ToUpper(name)
		filtered := env[:0]
		for _, existing := range env {
			existingName := existing
			if i := strings.IndexByte(existing, '='); i >= 0 {
				existingName = existing[:i]
			}
			if strings.ToUpper(existingName) != upperName {
				filtered = append(filtered, existing)
			}
		}
		env = append(filtered, entry)
	}
	for _, entry := range isolated {
		apply(entry)
	}
	for _, entry := range overrides {
		name := entry
		if i := strings.IndexByte(entry, '='); i >= 0 {
			name = entry[:i]
		}
		// Callers cannot reintroduce an unvalidated process temporary parent.
		if strings.ToUpper(name) == "TMPDIR" {
			continue
		}
		apply(entry)
	}
	// Preserve PATH verbatim. manifestLookPath and runManifestCommand validate
	// the original list before any executable lookup or child process uses it.
	return env
}

// manifestGitArgs adds command-line configuration after the environment has
// been isolated. These overrides also protect commands run in a pre-existing
// repository whose local config cannot be trusted. Fresh authentication
// gitdirs additionally remove repository-local config, attributes, excludes,
// and hooks from the authentication path entirely.
func manifestGitArgs(args []string) []string {
	isolated := []string{
		"-c", "core.fsmonitor=false",
		"-c", "core.untrackedCache=false",
		"-c", "core.excludesFile=" + os.DevNull,
		"-c", "core.attributesFile=" + os.DevNull,
		"-c", "core.autocrlf=false",
		"-c", "core.safecrlf=false",
		"-c", "core.hooksPath=" + os.DevNull,
		"-c", "core.ignorecase=false",
		"-c", "core.filemode=true",
		"-c", "core.symlinks=true",
		"-c", "core.trustctime=false",
		"-c", "core.preloadindex=false",
		"-c", "core.splitIndex=false",
		"-c", "core.sparseCheckout=false",
		"-c", "status.showUntrackedFiles=all",
		"-c", "advice.detachedHead=false",
	}
	return append(isolated, args...)
}

// manifestDeclarationHashProbe intentionally uses #eval rather than defining
// main: importing SpecManifest already declares main, and a second main would
// make the probe fail to compile. It uses the authoritative claim hash code and
// independently resolves every requested domain in the same live environment.
func manifestDeclarationHashProbe(m *Manifest) (string, error) {
	if err := m.validateStructure(); err != nil {
		return "", err
	}
	var requests strings.Builder
	requestCount := 0
	for _, item := range m.Items {
		if item.Domain == "" {
			continue
		}
		if requestCount > 0 {
			requests.WriteString(",\n")
		}
		requests.WriteString("    (")
		requests.WriteString(strconv.Quote(item.ID))
		requests.WriteString(", ")
		requests.WriteString(strconv.Quote(item.Domain))
		requests.WriteString(".toName)")
		requestCount++
	}
	if requestCount > 0 {
		requests.WriteString("\n")
	}
	return manifestDeclarationHashProbePrelude + `#eval do
  Lean.initSearchPath default
  let env ← Lean.importModules specImportModules default
  let domainRequests : List (String × Name) := [
` + requests.String() + `  ]
` + manifestDeclarationHashProbeEval, nil
}

const manifestDeclarationHashProbePrelude = `import SpecManifest

open Lean

/-- Hash a live constant, including its identity and semantic declaration body. -/
def manifestDomainHash (env : Environment) (n : Name) : Option String :=
  match env.find? n with
  | none => none
  | some ci =>
    let kind : String := match ci with
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "definition"
      | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quotient"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
    let value : String := match ci with
      | .defnInfo d => canonExprString d.value
      | .thmInfo t => canonExprString t.value
      | .opaqueInfo o => canonExprString o.value
      | .inductInfo i =>
        let constructorTypes := i.ctors.map (fun c =>
          match env.find? c with
          | some constructor => canonExprString constructor.type
          | none => "missing:" ++ c.toString)
        (i.all.map (fun name => name.toString)).toString ++ ";" ++ constructorTypes.toString
      | _ => ""
    let input := s!"{kind}\n{n}\n{canonExprString ci.type}\n{value}"
    some <| hex16 <| fnv1a64 input.toUTF8

`

const manifestDeclarationHashProbeEval = `  for it in specItems do
    let domainRequest := List.head? (domainRequests.filter (fun (request : String × Name) => request.1 == it.id))
    let domainName := domainRequest.map (fun (request : String × Name) => request.2)
    let domainText := (domainName.map (fun (name : Name) => name.toString)).getD ""
    let domainHash := match domainName with
      | none => ""
      | some name => (manifestDomainHash env name).getD ""
    match claimHash env it.leanName with
    | some hash => IO.println s!"{it.id}\t{it.leanName}\t{hash}\t{domainText}\t{domainHash}"
    | none => throw <| IO.userError s!"missing declaration hash for {it.id}: {it.leanName}"
`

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
