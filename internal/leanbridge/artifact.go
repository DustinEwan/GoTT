package leanbridge

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"os"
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

// appSpecArtifactOperations is an explicit fault-injection seam. Production
// always uses the real U2 binder, U3 session, and U4 pinned runner.
type appSpecArtifactOperations struct {
	bind       func(any, SpecBinding) (*appEntrypointBinding, error)
	newSession func(*appEntrypointBinding, string) (*appEntrypointManifestSession, error)
	mkdirTemp  func(string, string) (string, error)
	chmod      func(string, os.FileMode) error
	stat       func(string) (os.FileInfo, error)
	removeAll  func(string) error
	run        func(context.Context, signed64GeqRunnerMetadata, string) (signed64GeqRunnerEvidence, error)
}

func appSpecArtifactOperationsForProduction() appSpecArtifactOperations {
	return appSpecArtifactOperations{
		bind: bindAppEntrypoint, newSession: newAppEntrypointManifestSession,
		mkdirTemp: os.MkdirTemp, chmod: os.Chmod, stat: os.Stat, removeAll: os.RemoveAll,
		run: runSigned64GeqEntrypoint,
	}
}

// VerifyAppSpecWithBinding is the complete generalized app-owned path:
// authenticate binding/source/SSA/spec/domain -> deterministic ephemeral
// manifest -> authenticated artifacts -> pinned Lean runner -> checked evidence.
// The legacy fixed RestartCapReached VerifySpec path is separate and unchanged.
func VerifyAppSpecWithBinding(ctx context.Context, fn any, binding SpecBinding) (VerificationResult, appEntrypointEvidence, error) {
	return verifyAppSpecWithBindingWithOperations(ctx, fn, binding, appSpecArtifactOperationsForProduction())
}

func verifyAppSpecWithBindingWithOperations(ctx context.Context, fn any, binding SpecBinding, operations appSpecArtifactOperations) (result VerificationResult, evidence appEntrypointEvidence, retErr error) {
	result = Unsupported
	var session *appEntrypointManifestSession
	var tempParent string
	defer func() {
		if recovered := recover(); recovered != nil {
			retErr = verificationUnsupportedError("app verification panic", fmt.Errorf("%v", recovered))
		}
		if session != nil {
			if err := session.Close(); err != nil {
				retErr = errors.Join(retErr, verificationUnsupportedError("close app manifest session", err))
			}
		}
		if tempParent != "" && operations.removeAll != nil {
			if err := operations.removeAll(tempParent); err != nil {
				retErr = errors.Join(retErr, verificationUnsupportedError("remove app verification temp parent", err))
			}
		}
		if retErr != nil {
			result = Unsupported
			evidence = appEntrypointEvidence{}
			if !errors.Is(retErr, ErrUnsupported) {
				retErr = verificationUnsupportedError("app specification verification", retErr)
			}
			return
		}
		if result != LeanImplementationLevel {
			result = Unsupported
			evidence = appEntrypointEvidence{}
			retErr = verificationUnsupportedMessage("app verification did not reach LeanImplementationLevel")
		}
	}()
	if ctx == nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedMessage("app verification context is nil")
	}
	if operations.bind == nil || operations.newSession == nil || operations.mkdirTemp == nil ||
		operations.chmod == nil || operations.stat == nil || operations.removeAll == nil || operations.run == nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedMessage("app artifact operations are incomplete")
	}
	appBinding, err := operations.bind(fn, binding)
	if err != nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedError("bind app-owned entrypoint", err)
	}
	if appBinding == nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedMessage("app binder returned a nil binding")
	}
	tempParent, err = operations.mkdirTemp("", appEntrypointVerificationTempPattern)
	if err != nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedError("create app verification temp parent", err)
	}
	canonicalParent, err := manifestCanonicalTempParent(tempParent)
	if err != nil || canonicalParent != tempParent {
		if err == nil {
			err = fmt.Errorf("temporary parent path is an alias")
		}
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedError("validate app verification temp parent", err)
	}
	if err := operations.chmod(tempParent, 0o700); err != nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedError("set app verification temp parent mode", err)
	}
	info, err := operations.stat(tempParent)
	if err != nil || !info.IsDir() || info.Mode().Perm() != 0o700 {
		if err == nil {
			err = fmt.Errorf("mode is not exactly 0700")
		}
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedError("inspect app verification temp parent", err)
	}
	session, err = operations.newSession(appBinding, tempParent)
	if err != nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedError("generate app entrypoint manifest", err)
	}
	if session == nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedMessage("app manifest generator returned a nil session")
	}
	authenticated, err := session.Authenticate(appBinding)
	if err != nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedError("authenticate app manifest artifacts", err)
	}
	if err := validateAppEntrypointEvidenceBase(authenticated); err != nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedError("validate authenticated app evidence", err)
	}
	runnerEvidence, err := runAppSigned64GeqEntrypoint(ctx, session, authenticated, operations.run)
	if err != nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedError("run pinned app Lean entrypoint", err)
	}
	evidence, err = convertSigned64GeqRunnerEvidence(authenticated, runnerEvidence)
	if err != nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedError("authenticate app runner evidence", err)
	}
	if err := validateAppEntrypointEvidenceBase(evidence); err != nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedError("validate final app evidence", err)
	}
	return LeanImplementationLevel, evidence, nil
}

func runAppSigned64GeqEntrypoint(ctx context.Context, session *appEntrypointManifestSession, evidence appEntrypointEvidence, run func(context.Context, signed64GeqRunnerMetadata, string) (signed64GeqRunnerEvidence, error)) (signed64GeqRunnerEvidence, error) {
	if session == nil || run == nil {
		return signed64GeqRunnerEvidence{}, fmt.Errorf("app runner session or operation is nil")
	}
	session.mu.Lock()
	defer session.mu.Unlock()
	if session.closed {
		return signed64GeqRunnerEvidence{}, fmt.Errorf("app manifest session is closed")
	}
	return run(ctx, session.runnerMetadataLocked(evidence), session.dir)
}

// convertSigned64GeqRunnerEvidence combines U3's authenticated binding and U4's
// runner evidence only when every artifact, digest, closure, audit report, and
// pinned TCB field agrees.
func convertSigned64GeqRunnerEvidence(authenticated appEntrypointEvidence, runner signed64GeqRunnerEvidence) (appEntrypointEvidence, error) {
	if err := validateAppEntrypointEvidenceBase(authenticated); err != nil {
		return appEntrypointEvidence{}, err
	}
	if runner.SpecID != authenticated.SpecID || runner.Lowering != authenticated.Lowering || runner.Toolchain != authenticated.Toolchain ||
		!reflect.DeepEqual(runner.Closure, authenticated.Closure) || !reflect.DeepEqual(runner.Domain, signed64GeqRunnerDomain{
		GoType: authenticated.Domain.GoType, LeanType: authenticated.Domain.LeanType, Representation: authenticated.Domain.Representation,
		Width: authenticated.Domain.Width, Signed: authenticated.Domain.Signed, Min: authenticated.Domain.Min, Max: authenticated.Domain.Max,
	}) {
		return appEntrypointEvidence{}, fmt.Errorf("runner identity, domain, lowering, or closure differs from authenticated evidence")
	}
	pairs := []struct {
		name string
		data []byte
		got  [sha256.Size]byte
		want [sha256.Size]byte
	}{
		{"source", runner.Source, runner.SourceSHA256, authenticated.SourceSHA256},
		{"canonical IR", runner.CanonicalIR, runner.CanonicalIRSHA256, authenticated.CanonicalIRSHA256},
		{"specification", runner.Spec, runner.SpecSHA256, authenticated.SpecSHA256},
		{"domain", runner.DomainBytes, runner.DomainSHA256, authenticated.DomainSHA256},
		{"implementation", runner.Implementation, runner.ImplementationSHA256, authenticated.ImplementationSHA256},
		{"manifest", runner.Manifest, runner.ManifestSHA256, authenticated.ManifestSHA256},
	}
	for _, pair := range pairs {
		if len(pair.data) == 0 || sha256.Sum256(pair.data) != pair.got || pair.got != pair.want || !bytes.Equal(pair.data, map[string][]byte{
			"source": authenticated.Source, "canonical IR": authenticated.CanonicalIR, "specification": authenticated.Spec,
			"domain": authenticated.DomainBytes, "implementation": authenticated.Implementation, "manifest": authenticated.Manifest,
		}[pair.name]) {
			return appEntrypointEvidence{}, fmt.Errorf("runner %s artifact/hash is stale or tampered", pair.name)
		}
	}
	if runner.TCB.LeanRunner != appEntrypointRunnerTCB || runner.TCB.LeanToolchain != PinnedLeanToolchain ||
		!filepath.IsAbs(runner.TCB.LeanExecutable) || filepath.Clean(runner.TCB.LeanExecutable) != runner.TCB.LeanExecutable ||
		!validAppSHA256Text(runner.TCB.LeanExecutableSHA256) || !reflect.DeepEqual(runner.TCB.StandardAxioms, restartCapStandardAxiomAllowlist) {
		return appEntrypointEvidence{}, fmt.Errorf("runner TCB is not the exact pinned executable and axiom boundary")
	}
	if len(runner.AuditStderr) != 0 {
		return appEntrypointEvidence{}, fmt.Errorf("runner audit emitted stderr")
	}
	parsedAxioms, err := parseLeanAxiomReport(runner.AuditStdout, runner.Closure)
	if err != nil || !reflect.DeepEqual(parsedAxioms, runner.Axioms) {
		if err == nil {
			err = fmt.Errorf("runner axiom map differs from audit report")
		}
		return appEntrypointEvidence{}, fmt.Errorf("validate runner axiom audit: %w", err)
	}
	if err := requireSigned64GeqStandardAxiomAllowlist(parsedAxioms, runner.Closure); err != nil {
		return appEntrypointEvidence{}, err
	}
	if !reflect.DeepEqual(runner.TCB.ObservedStandardAxioms, observedEntrypointStandardAxioms(parsedAxioms, runner.Closure)) {
		return appEntrypointEvidence{}, fmt.Errorf("observed standard axioms differ from parsed audit")
	}
	combined := append([]byte(nil), runner.Implementation...)
	if len(combined) == 0 || combined[len(combined)-1] != '\n' {
		combined = append(combined, '\n')
	}
	combined = append(combined, runner.Spec...)
	if sha256.Sum256(combined) != runner.CombinedSourceSHA256 {
		return appEntrypointEvidence{}, fmt.Errorf("combined runner source hash is stale or tampered")
	}
	converted := cloneAppEntrypointEvidence(authenticated)
	converted.CombinedSourceSHA256 = runner.CombinedSourceSHA256
	converted.AuditStdout = append([]byte(nil), runner.AuditStdout...)
	converted.AuditStderr = append([]byte(nil), runner.AuditStderr...)
	converted.TCB.LeanRunner = runner.TCB.LeanRunner
	converted.TCB.LeanToolchain = runner.TCB.LeanToolchain
	converted.TCB.LeanExecutable = runner.TCB.LeanExecutable
	converted.TCB.LeanExecutableSHA256 = runner.TCB.LeanExecutableSHA256
	converted.TCB.StandardAxioms = append([]string(nil), runner.TCB.StandardAxioms...)
	converted.TCB.ObservedStandardAxioms = append([]string(nil), runner.TCB.ObservedStandardAxioms...)
	converted.Closure = append([]string(nil), runner.Closure...)
	converted.Axioms = cloneEntrypointAxiomMap(parsedAxioms)
	return converted, nil
}

// validateAppEntrypointEvidenceBase independently rechecks the internal
// evidence rather than treating a struct populated by another stage as trusted.
func validateAppEntrypointEvidenceBase(evidence appEntrypointEvidence) error {
	if evidence.SpecID == "" || evidence.Lowering != appEntrypointLowering || evidence.Toolchain != PinnedLeanToolchain {
		return fmt.Errorf("app evidence identity, lowering, or toolchain is invalid")
	}
	pairs := []struct {
		name string
		data []byte
		got  [sha256.Size]byte
	}{
		{"source", evidence.Source, evidence.SourceSHA256}, {"canonical IR", evidence.CanonicalIR, evidence.CanonicalIRSHA256},
		{"specification", evidence.Spec, evidence.SpecSHA256}, {"domain", evidence.DomainBytes, evidence.DomainSHA256},
		{"implementation", evidence.Implementation, evidence.ImplementationSHA256}, {"manifest", evidence.Manifest, evidence.ManifestSHA256},
	}
	for _, pair := range pairs {
		if len(pair.data) == 0 || sha256.Sum256(pair.data) != pair.got {
			return fmt.Errorf("app evidence %s hash is stale or tampered", pair.name)
		}
	}
	domainBytes, err := appSemanticDomainJSON(evidence.Domain)
	if err != nil || !bytes.Equal(domainBytes, evidence.DomainBytes) {
		return fmt.Errorf("app evidence domain bytes differ from canonical domain JSON")
	}
	binding := SpecBinding{ID: evidence.SpecID, SpecFile: string(evidence.Spec), SpecSHA256: restartCapHashHex(evidence.SpecSHA256)}
	metadata, err := authenticateAppOwnedSpec(binding, evidence.Spec)
	if err != nil || metadata.domain != evidence.Domain {
		if err == nil {
			err = fmt.Errorf("domain differs from authenticated spec")
		}
		return fmt.Errorf("authenticate app evidence spec: %w", err)
	}
	if !bytes.Equal(evidence.Implementation, expectedAppEntrypointImplementation(metadata.implementationDeclaration, metadata.constant)) {
		return fmt.Errorf("app evidence implementation differs from the approved lowering")
	}
	manifest, err := decodeAppEntrypointManifestStrict(evidence.Manifest)
	if err != nil {
		return err
	}
	canonicalManifest, err := encodeAppEntrypointManifest(manifest)
	if err != nil || !bytes.Equal(canonicalManifest, evidence.Manifest) {
		return fmt.Errorf("app evidence manifest is not canonical deterministic JSON")
	}
	expectedLowering := restartCapManifestLowering{
		Operation: appEntrypointLowering, Signed: true, Left: "arg0", Right: fmt.Sprintf("%d", metadata.constant), ResultType: "Bool",
		Body: fmt.Sprintf("if arg0 >= (%d : Int) then true else false", metadata.constant),
	}
	expectedArtifacts := appEntrypointManifestArtifacts{
		Manifest: appEntrypointManifestFilename, Source: appEntrypointSourceFilename, Specification: appEntrypointSpecFilename,
		Implementation: appEntrypointImplementationFilename, CanonicalIR: appEntrypointCanonicalIRFilename, Domain: appEntrypointDomainFilename,
	}
	if manifest.Schema != appEntrypointManifestSchema || manifest.Version != appEntrypointManifestVersion || manifest.SpecID != evidence.SpecID ||
		manifest.Constant != metadata.constant || manifest.Domain != evidence.Domain || manifest.Toolchain != PinnedLeanToolchain ||
		manifest.ImplementationDeclaration != metadata.implementationDeclaration || manifest.SpecificationDeclaration != metadata.specificationDeclaration ||
		manifest.ProofDeclaration != metadata.proofDeclaration || manifest.Source.SHA256 != restartCapHashHex(evidence.SourceSHA256) ||
		manifest.Hashes.CanonicalIR != restartCapHashHex(evidence.CanonicalIRSHA256) || manifest.Hashes.Implementation != restartCapHashHex(evidence.ImplementationSHA256) ||
		manifest.Hashes.Specification != restartCapHashHex(evidence.SpecSHA256) || manifest.Hashes.Domain != restartCapHashHex(evidence.DomainSHA256) ||
		manifest.Lowering != expectedLowering || manifest.Artifacts != expectedArtifacts ||
		!validManifestMetadataText(manifest.Function.ID) || !validManifestMetadataText(manifest.Function.PackagePath) ||
		!validManifestMetadataText(manifest.Function.PackageName) || !validManifestMetadataText(manifest.Function.Name) {
		return fmt.Errorf("app evidence manifest fields do not match authenticated evidence")
	}
	closure := []string{metadata.implementationDeclaration, metadata.specificationDeclaration, metadata.proofDeclaration}
	if err := validateLeanProofClosure(closure); err != nil || !reflect.DeepEqual(evidence.Closure, closure) {
		if err == nil {
			err = fmt.Errorf("closure differs from declarations")
		}
		return fmt.Errorf("validate app proof closure: %w", err)
	}
	var canonical restartCapCanonicalSupportedIR
	if err := json.Unmarshal(evidence.CanonicalIR, &canonical); err != nil {
		return fmt.Errorf("decode app canonical IR evidence: %w", err)
	}
	canonicalBytes, err := json.Marshal(canonical)
	if err != nil || !bytes.Equal(canonicalBytes, evidence.CanonicalIR) || canonical.Shape != appEntrypointCanonicalIRShape ||
		canonical.Constant.Payload == nil || canonical.Constant.Payload.Type != ir.TypeInt.String() || canonical.Constant.Payload.Int != fmt.Sprintf("%d", metadata.constant) ||
		canonical.Function.ID != manifest.Function.ID || canonical.Function.PackagePath != manifest.Function.PackagePath ||
		canonical.Function.Name != manifest.Function.Name || !reflect.DeepEqual(canonical.Function.Signature, manifest.Function.Signature) ||
		!reflect.DeepEqual(canonical.Function.Signature.Params, []string{ir.TypeInt.String()}) || !reflect.DeepEqual(canonical.Function.Signature.Results, []string{ir.TypeBool.String()}) ||
		canonical.Function.SourceSHA256 != manifest.Source.SHA256 || canonical.Block.ID == "" ||
		canonical.Parameter.Kind != ir.ValueParameter.String() || canonical.Parameter.Type != ir.TypeInt.String() ||
		canonical.Constant.Kind != ir.ValueConstant.String() || canonical.Constant.Type != ir.TypeInt.String() ||
		canonical.Result.Kind != ir.ValueInstruction.String() || canonical.Result.Type != ir.TypeBool.String() ||
		canonical.Geq.Op != string(ir.OpGeq) || canonical.Geq.ResultID != canonical.Result.ID ||
		len(canonical.Geq.OperandIDs) != 2 || canonical.Geq.OperandIDs[0] != canonical.Parameter.ID || canonical.Geq.OperandIDs[1] != canonical.Constant.ID ||
		canonical.Return.Op != string(ir.OpReturn) || canonical.Return.ResultID != canonical.Result.ID {
		return fmt.Errorf("app canonical IR evidence is malformed or stale")
	}
	expectedTCB := restartCapManifestTCB{
		Resolver: restartCapManifestResolverTCB, Extractor: restartCapManifestExtractorTCB,
		ManifestGenerator: appEntrypointManifestGeneratorTCB, Exporter: appEntrypointExporterTCB,
		LeanToolchain: PinnedLeanToolchain, FormalSemantics: restartCapManifestSemanticsTCB, Runner: appEntrypointRunnerTCB,
	}
	if manifest.TCB != expectedTCB || evidence.TCB.FunctionResolution != restartCapManifestResolverTCB ||
		evidence.TCB.SSAExtraction != restartCapManifestExtractorTCB || evidence.TCB.ManifestGeneration != appEntrypointManifestGeneratorTCB ||
		evidence.TCB.Export != appEntrypointExporterTCB || evidence.TCB.LeanToolchain != PinnedLeanToolchain ||
		evidence.TCB.LeanRunner != appEntrypointRunnerTCB {
		return fmt.Errorf("app evidence TCB is not the exact pinned boundary")
	}
	return nil
}

func validAppSHA256Text(value string) bool {
	if len(value) != sha256.Size*2 {
		return false
	}
	for _, c := range []byte(value) {
		if (c < '0' || c > '9') && (c < 'a' || c > 'f') {
			return false
		}
	}
	return true
}
