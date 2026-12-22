package leanbridge

import (
	"context"
	"crypto/sha256"
	"fmt"
	"path/filepath"
	"reflect"
	"strings"
	"unicode/utf8"

	"github.com/DustinEwan/GoTT/internal/ir"
)

// leanSpecVerificationBackend dispatches private GoTT requests to the pinned
// RestartCap backend. Legacy synthetic requests remain Unsupported: their
// hashes are integrity checks, not authentication or proof evidence.
type leanSpecVerificationBackend struct{}

func init() {
	verifySpecBackend = leanSpecVerificationBackend{}
}

func (leanSpecVerificationBackend) Verify(ctx context.Context, request specVerificationRequest) (VerificationResult, error) {
	if request.goTT == nil {
		// Request/source/domain hashes detect corruption; they do not authenticate
		// self-supplied identity. Legacy synthetic requests therefore never become
		// production verification successes.
		return Unsupported, verificationUnsupportedMessage(
			"Lean production backend is unavailable for a legacy synthetic request: request hashes are integrity checks, not authentication; self-supplied request/domain/source identity is not trusted, no proof was attempted, and no approved TCB, locked session tools, authoritative proof closure, or domain binding exists")
	}
	if _, err := runRestartCapEntrypointBackend(ctx, request.goTT.binding, request.goTT.session); err != nil {
		return Unsupported, verificationUnsupportedError("RestartCap GoTT backend", err)
	}
	return LeanImplementationLevel, nil
}

// validateSpecVerificationRequest is a synthetic integrity helper only. Hash
// matches detect corruption or tampering; they do not authenticate the source,
// function, item, or semantic domain. The production backend never relies on
// this helper to manufacture a verification result.
func validateSpecVerificationRequest(request specVerificationRequest) error {
	_, err := validateSpecVerificationRequestWithSource(request)
	return err
}

func validateSpecVerificationRequestWithSource(request specVerificationRequest) ([]byte, error) {
	if request.Function == nil || request.Function.IR == nil {
		return nil, fmt.Errorf("function IR is missing")
	}
	fn := request.Function.IR
	if fn.ID == "" || fn.PackagePath == "" || fn.Name == "" {
		return nil, fmt.Errorf("function IR identity is incomplete")
	}
	if err := ir.ValidateFunction(fn); err != nil {
		return nil, fmt.Errorf("invalid function IR: %w", err)
	}
	// When SSA/package identities are present, they must not disagree with the
	// IR identity. Resolution already establishes these relationships; this is
	// defense in depth for synthetic or mutated requests.
	if request.Function.Function != nil && request.Function.Function.Name() != "" && request.Function.Function.Name() != fn.Name {
		return nil, fmt.Errorf("SSA function name %q differs from IR name %q", request.Function.Function.Name(), fn.Name)
	}
	if request.Function.Package != nil && request.Function.Package.PkgPath != "" && request.Function.Package.PkgPath != fn.PackagePath {
		return nil, fmt.Errorf("SSA package path %q differs from IR package path %q", request.Function.Package.PkgPath, fn.PackagePath)
	}
	if fn.Source.Path == "" || !filepath.IsAbs(fn.Source.Path) || filepath.Clean(fn.Source.Path) != fn.Source.Path {
		return nil, fmt.Errorf("function source path %q is not a canonical absolute path", fn.Source.Path)
	}
	if fn.Position.File != "" && (filepath.Clean(fn.Position.File) != fn.Source.Path || !filepath.IsAbs(fn.Position.File)) {
		return nil, fmt.Errorf("function position file %q differs from source %q", fn.Position.File, fn.Source.Path)
	}
	source, err := readManifestRegularFile(fn.Source.Path)
	if err != nil {
		return nil, fmt.Errorf("read function source: %w", err)
	}
	if sha256.Sum256(source) != fn.Source.SHA256 {
		return nil, fmt.Errorf("function source hash is stale or tampered")
	}

	if len(request.ManifestBytes) == 0 {
		return nil, fmt.Errorf("manifest bytes are empty")
	}
	// Parse the same immutable snapshot that was hashed. Callers must not be
	// able to race a manifest mutation between these two operations.
	manifestBytes := append([]byte(nil), request.ManifestBytes...)
	if sha256.Sum256(manifestBytes) != request.ManifestSHA256 {
		return nil, fmt.Errorf("manifest hash is stale or tampered")
	}
	manifest, err := ParseManifest(manifestBytes)
	if err != nil {
		return nil, fmt.Errorf("parse manifest: %w", err)
	}
	if err := validateManifestItem(request.Item); err != nil {
		return nil, fmt.Errorf("request item is invalid: %w", err)
	}
	if request.Item.Domain == "" || request.Item.DomainHash == "" {
		return nil, fmt.Errorf("missing semantic domain metadata in request item")
	}
	var found bool
	for _, item := range manifest.Items {
		if item.ID != request.Item.ID {
			continue
		}
		found = true
		if !reflect.DeepEqual(item, request.Item) {
			return nil, fmt.Errorf("request item or domain differs from the hash-validated manifest item; hashes do not authenticate identity")
		}
		break
	}
	if !found {
		return nil, fmt.Errorf("request item %q is absent from the manifest", request.Item.ID)
	}
	return source, nil
}

// leanArtifact describes private, file-backed synthetic mechanics evidence.
// It is not part of VerifySpec or any exported production API. ProofClosure
// includes the specification declaration itself and every reported theorem.
type leanArtifact struct {
	Request        specVerificationRequest
	SourcePath     string
	SourceSHA256   [sha256.Size]byte
	ArtifactPath   string
	ArtifactSHA256 [sha256.Size]byte
	Specification  string
	ProofClosure   []string
}

type leanArtifactContents struct {
	Source   []byte
	Artifact []byte
}

// loadLeanArtifact validates synthetic integrity hashes before returning bytes.
// All opens use the existing no-follow regular-file primitive. A hash match is
// an integrity check, not authentication or a source-to-IR fidelity proof.
func loadLeanArtifact(artifact leanArtifact) (*leanArtifactContents, error) {
	source, err := validateSpecVerificationRequestWithSource(artifact.Request)
	if err != nil {
		return nil, err
	}
	if artifact.SourcePath == "" || !filepath.IsAbs(artifact.SourcePath) || filepath.Clean(artifact.SourcePath) != artifact.SourcePath {
		return nil, fmt.Errorf("artifact source path is not a canonical absolute path")
	}
	if artifact.SourcePath != artifact.Request.Function.IR.Source.Path {
		return nil, fmt.Errorf("artifact source path differs from request source")
	}
	if artifact.SourceSHA256 != artifact.Request.Function.IR.Source.SHA256 || sha256.Sum256(source) != artifact.SourceSHA256 {
		return nil, fmt.Errorf("artifact source hash is stale or tampered")
	}
	if artifact.ArtifactPath == "" || !filepath.IsAbs(artifact.ArtifactPath) || filepath.Clean(artifact.ArtifactPath) != artifact.ArtifactPath {
		return nil, fmt.Errorf("artifact path is not a canonical absolute path")
	}
	if artifact.ArtifactPath == artifact.SourcePath {
		return nil, fmt.Errorf("artifact and source paths must differ")
	}
	artifactBytes, err := readManifestRegularFile(artifact.ArtifactPath)
	if err != nil {
		return nil, fmt.Errorf("read Lean artifact: %w", err)
	}
	if sha256.Sum256(artifactBytes) != artifact.ArtifactSHA256 {
		return nil, fmt.Errorf("Lean artifact hash is stale or tampered")
	}
	if len(artifactBytes) == 0 {
		return nil, fmt.Errorf("Lean artifact is empty")
	}
	if artifact.Specification != artifact.Request.Item.LeanName || !validManifestDomain(artifact.Specification) {
		return nil, fmt.Errorf("artifact specification declaration does not match the request item")
	}
	if err := validateLeanProofClosure(artifact.ProofClosure); err != nil {
		return nil, err
	}
	rootSeen := false
	for _, name := range artifact.ProofClosure {
		if name == artifact.Specification {
			rootSeen = true
		}
	}
	if !rootSeen {
		return nil, fmt.Errorf("proof closure is missing the specification declaration")
	}
	if err := validateLeanArtifactCommands(artifactBytes, artifact.ProofClosure); err != nil {
		return nil, err
	}
	return &leanArtifactContents{Source: source, Artifact: artifactBytes}, nil
}

func validateLeanProofClosure(closure []string) error {
	if len(closure) == 0 {
		return fmt.Errorf("proof closure is empty")
	}
	seen := make(map[string]struct{}, len(closure))
	for _, name := range closure {
		if !validManifestDomain(name) {
			return fmt.Errorf("proof closure contains invalid Lean name %q", name)
		}
		if _, duplicate := seen[name]; duplicate {
			return fmt.Errorf("proof closure contains duplicate declaration %q", name)
		}
		seen[name] = struct{}{}
	}
	return nil
}

// validateLeanArtifactCommands accepts only the runner-generated audit grammar:
// one column-zero import followed by exactly one column-zero #print axioms
// command per closure entry. It is an exact byte grammar, not a general Lean
// parser. Indented, tabbed, extra, duplicate, missing, or malformed commands and
// all forged declarations are rejected.
func validateLeanArtifactCommands(artifact []byte, closure []string) error {
	if err := validateLeanProofClosure(closure); err != nil {
		return err
	}
	if !utf8.Valid(artifact) {
		return fmt.Errorf("Lean audit module is not valid UTF-8")
	}
	text := string(artifact)
	if strings.ContainsRune(text, '\r') || strings.ContainsRune(text, '\x00') || !strings.HasSuffix(text, "\n") || strings.HasSuffix(text, "\n\n") {
		return fmt.Errorf("Lean audit module contains malformed line endings, NUL, or a missing final newline")
	}
	lines := strings.Split(text, "\n")
	if len(lines) < 3 {
		return fmt.Errorf("Lean audit module is incomplete")
	}
	importLine := lines[0]
	if !strings.HasPrefix(importLine, "import ") || strings.Count(importLine, " ") != 1 {
		return fmt.Errorf("Lean audit module line 1 has a malformed import command")
	}
	module := strings.TrimPrefix(importLine, "import ")
	if !validManifestDomain(module) {
		return fmt.Errorf("Lean audit module line 1 has an invalid import declaration")
	}
	expected := make(map[string]struct{}, len(closure))
	for _, name := range closure {
		expected[name] = struct{}{}
	}
	seen := make(map[string]struct{}, len(closure))
	for index, line := range lines[1 : len(lines)-1] {
		lineNumber := index + 2
		if !strings.HasPrefix(line, "#print") {
			return fmt.Errorf("Lean audit module line %d contains a non-audit declaration or indented/malformed command", lineNumber)
		}
		if !strings.HasPrefix(line, "#print axioms ") || strings.Count(line, " ") != 2 {
			return fmt.Errorf("Lean audit module line %d has a malformed #print axioms command", lineNumber)
		}
		name := strings.TrimPrefix(line, "#print axioms ")
		if !validManifestDomain(name) {
			return fmt.Errorf("Lean audit module line %d has an invalid axiom declaration", lineNumber)
		}
		if _, ok := expected[name]; !ok {
			return fmt.Errorf("Lean audit module line %d reports an unlisted declaration %q", lineNumber, name)
		}
		if _, duplicate := seen[name]; duplicate {
			return fmt.Errorf("Lean audit module line %d duplicates axiom report for %q", lineNumber, name)
		}
		seen[name] = struct{}{}
	}
	for name := range expected {
		if _, ok := seen[name]; !ok {
			return fmt.Errorf("Lean audit module is missing #print axioms closure for %q", name)
		}
	}
	if len(lines)-2 != len(closure) {
		return fmt.Errorf("Lean audit module has %d commands, want exactly %d", len(lines)-2, len(closure))
	}
	if text != string(leanAuditModule(module, closure)) {
		return fmt.Errorf("Lean audit module commands are not in exact closure order or have malformed spacing")
	}
	return nil
}

func validateLeanAuditModule(artifact []byte, module string, closure []string) error {
	if !validManifestDomain(module) {
		return fmt.Errorf("compiled Lean module name %q is invalid", module)
	}
	if err := validateLeanArtifactCommands(artifact, closure); err != nil {
		return err
	}
	if !strings.HasPrefix(string(artifact), "import "+module+"\n") {
		return fmt.Errorf("Lean audit module imports %q instead of compiled module %q", strings.SplitN(string(artifact), "\n", 2)[0], module)
	}
	return nil
}

func leanAuditModule(module string, closure []string) []byte {
	var moduleBytes strings.Builder
	fmt.Fprintf(&moduleBytes, "import %s\n", module)
	for _, name := range closure {
		fmt.Fprintf(&moduleBytes, "#print axioms %s\n", name)
	}
	return []byte(moduleBytes.String())
}

var permittedLeanAxioms = map[string]struct{}{
	"propext":          {},
	"Classical.choice": {},
	"Quot.sound":       {},
}

// parseLeanAxiomReport parses only Lean's complete #print axioms report forms.
// It requires exactly one report for every closure entry, no extra reports, no
// duplicate declarations or axioms, and no axiom outside the small allowlist.
func parseLeanAxiomReport(output []byte, closure []string) (map[string][]string, error) {
	if err := validateLeanProofClosure(closure); err != nil {
		return nil, err
	}
	if !utf8.Valid(output) {
		return nil, fmt.Errorf("axiom report is not valid UTF-8")
	}
	text := string(output)
	if strings.ContainsRune(text, '\r') || strings.ContainsRune(text, '\x00') {
		return nil, fmt.Errorf("axiom report contains malformed line endings or NUL")
	}
	if text == "" {
		return nil, fmt.Errorf("axiom report is empty")
	}
	text = strings.TrimSuffix(text, "\n")
	lines := strings.Split(text, "\n")
	if len(lines) != len(closure) {
		return nil, fmt.Errorf("axiom report has %d lines, want exactly %d", len(lines), len(closure))
	}
	expected := make(map[string]struct{}, len(closure))
	for _, name := range closure {
		expected[name] = struct{}{}
	}
	reports := make(map[string][]string, len(closure))
	for lineNumber, line := range lines {
		name, axioms, err := parseLeanAxiomLine(line)
		if err != nil {
			return nil, fmt.Errorf("malformed axiom report line %d: %w", lineNumber+1, err)
		}
		if _, ok := expected[name]; !ok {
			return nil, fmt.Errorf("axiom report line %d is for unlisted declaration %q", lineNumber+1, name)
		}
		if _, duplicate := reports[name]; duplicate {
			return nil, fmt.Errorf("axiom report duplicates declaration %q", name)
		}
		reports[name] = axioms
	}
	for name := range expected {
		if _, ok := reports[name]; !ok {
			return nil, fmt.Errorf("axiom report is missing closure for %q", name)
		}
	}
	return reports, nil
}

func parseLeanAxiomLine(line string) (string, []string, error) {
	if !strings.HasPrefix(line, "'") {
		return "", nil, fmt.Errorf("report must start with a quoted declaration")
	}
	if strings.HasSuffix(line, "' does not depend on any axioms") {
		name := strings.TrimSuffix(strings.TrimPrefix(line, "'"), "' does not depend on any axioms")
		if !validManifestDomain(name) {
			return "", nil, fmt.Errorf("invalid declaration name %q", name)
		}
		return name, []string{}, nil
	}
	const marker = "' depends on axioms: ["
	const suffix = "]"
	if !strings.HasSuffix(line, suffix) {
		return "", nil, fmt.Errorf("report has no complete axioms list")
	}
	// The marker begins at the closing quote of the declaration. Taking the
	// name between the opening and that quote permits apostrophes in Lean
	// identifiers without interpreting arbitrary report text.
	bodyStart := strings.Index(line, marker)
	if bodyStart <= 1 {
		return "", nil, fmt.Errorf("report is not a recognized #print axioms form")
	}
	name := line[1:bodyStart]
	if !validManifestDomain(name) {
		return "", nil, fmt.Errorf("invalid declaration name %q", name)
	}
	body := strings.TrimSuffix(line[bodyStart+len(marker):], suffix)
	if body == "" {
		return name, []string{}, nil
	}
	parts := strings.Split(body, ", ")
	axioms := make([]string, 0, len(parts))
	seen := make(map[string]struct{}, len(parts))
	for _, axiom := range parts {
		if axiom == "sorryAx" {
			return "", nil, fmt.Errorf("sorryAx is forbidden")
		}
		if _, allowed := permittedLeanAxioms[axiom]; !allowed {
			return "", nil, fmt.Errorf("axiom %q is not in the permitted closure", axiom)
		}
		if _, duplicate := seen[axiom]; duplicate {
			return "", nil, fmt.Errorf("duplicate axiom %q", axiom)
		}
		seen[axiom] = struct{}{}
		axioms = append(axioms, axiom)
	}
	return name, axioms, nil
}

func auditLeanAxioms(output []byte, closure []string) error {
	_, err := parseLeanAxiomReport(output, closure)
	return err
}
