package leanbridge

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"time"

	"github.com/DustinEwan/GoTT/internal/leanbridge/leanexport"
)

const restartCapSpecificationMatchesDeclaration = "GoTT.RestartCap.RestartCapReachedMatchesSpecification"

var restartCapEntrypointClosure = []string{
	restartCapImplementationDecl,
	restartCapSpecificationDecl,
	restartCapSpecificationMatchesDeclaration,
}

// restartCapStandardAxiomAllowlist is the complete set of standard Lean
// axioms whose presence is recorded in the internal evidence. The report
// parser independently enforces this same allowlist and rejects sorryAx.
var restartCapStandardAxiomAllowlist = []string{
	"propext",
	"Classical.choice",
	"Quot.sound",
}

// restartCapEntrypointRunnerTCBEvidence records the executable and the standard
// axioms that are part of this backend's trust boundary. It is deliberately
// internal evidence, not a public verification-level result.
type restartCapEntrypointRunnerTCBEvidence struct {
	Runner                 string
	LeanToolchain          string
	LeanExecutable         string
	LeanExecutableSHA256   string
	StandardAxioms         []string
	ObservedStandardAxioms []string
}

// restartCapEntrypointEvidence is returned only by the internal backend. In
// particular, its existence does not install or imply a VerifySpec result.
type restartCapEntrypointEvidence struct {
	SpecID               string
	ManifestSHA256       string
	SourceSHA256         string
	SpecificationSHA256  string
	ImplementationSHA256 string
	CanonicalIRSHA256    string
	CombinedSourceSHA256 string
	Closure              []string
	Axioms               map[string][]string
	AuditStdout          []byte
	AuditStderr          []byte
	TCB                  restartCapEntrypointRunnerTCBEvidence
}

// restartCapEntrypointRunnerOperations is an internal fault-injection seam.
// Production uses os.Environ, the no-follow regular-file reader, the pinned
// executable resolver, and runPinnedLean. No operation can install a proof or
// a public verification result.
type restartCapEntrypointRunnerOperations struct {
	environ           func() []string
	safeElanHome      func(string) (string, error)
	resolveExecutable func(string, []string) (string, manifestExecutableIdentity, error)
	readFile          func(string) ([]byte, error)
	run               func(context.Context, *manifestLockedTools, string, []byte, []string, time.Duration) (pinnedLeanResult, error)
}

func restartCapEntrypointRunnerOperationsForProduction() restartCapEntrypointRunnerOperations {
	return restartCapEntrypointRunnerOperations{
		environ:           os.Environ,
		safeElanHome:      manifestSafeElanHome,
		resolveExecutable: manifestExecutableIdentityFromEnvironment,
		readFile:          readManifestRegularFile,
		run:               runPinnedLean,
	}
}

// runRestartCapEntrypointBackend authenticates the actual B1 binding and E1
// session, compiles only the reviewed implementation and specification bytes,
// and audits the three fixed declarations with the existing pinned runner.
// Every failure is internal and wraps ErrUnsupported.
func runRestartCapEntrypointBackend(ctx context.Context, binding *restartCapEntrypointBinding, session *restartCapManifestSession) (evidence restartCapEntrypointEvidence, retErr error) {
	return runRestartCapEntrypointBackendWithOperations(ctx, binding, session, restartCapEntrypointRunnerOperationsForProduction())
}

func runRestartCapEntrypointBackendWithOperations(ctx context.Context, binding *restartCapEntrypointBinding, session *restartCapManifestSession, operations restartCapEntrypointRunnerOperations) (evidence restartCapEntrypointEvidence, retErr error) {
	defer func() {
		if recovered := recover(); recovered != nil {
			evidence = restartCapEntrypointEvidence{}
			retErr = verificationUnsupportedError("RestartCap pinned Lean entrypoint backend", fmt.Errorf("internal backend panic: %v", recovered))
			return
		}
		if retErr == nil {
			return
		}
		evidence = restartCapEntrypointEvidence{}
		retErr = verificationUnsupportedError("RestartCap pinned Lean entrypoint backend", retErr)
	}()
	if ctx == nil {
		return evidence, fmt.Errorf("nil context")
	}
	if binding == nil || session == nil {
		return evidence, fmt.Errorf("binding or manifest session is nil")
	}
	if operations.environ == nil || operations.safeElanHome == nil || operations.resolveExecutable == nil ||
		operations.readFile == nil || operations.run == nil {
		return evidence, fmt.Errorf("entrypoint runner operations are incomplete")
	}

	// Keep the session locked for the complete authentication and execution.
	// Close therefore cannot remove artifacts or the runner workspace while
	// they are in use. Bytes and Manifest are not called while holding mu.
	session.mu.Lock()
	defer session.mu.Unlock()
	if session.closed {
		return evidence, fmt.Errorf("manifest session is closed")
	}
	manifestBytes := append([]byte(nil), session.data...)
	dir := session.dir
	if dir == "" || !filepath.IsAbs(dir) || filepath.Clean(dir) != dir {
		return evidence, fmt.Errorf("manifest session directory is not a canonical absolute path")
	}

	authenticated, err := authenticateRestartCapEntrypointSession(binding, dir, manifestBytes, operations)
	if err != nil {
		return evidence, err
	}
	tools, err := restartCapEntrypointLockedTools(operations)
	if err != nil {
		return evidence, fmt.Errorf("construct pinned Lean tools: %w", err)
	}
	closure := append([]string(nil), restartCapEntrypointClosure...)
	result, err := operations.run(ctx, tools, dir, authenticated.combined, closure, defaultPinnedLeanProofTimeout)
	if err != nil {
		return evidence, fmt.Errorf("run pinned Lean entrypoint audit: %w", err)
	}
	if len(result.Stderr) != 0 {
		return evidence, fmt.Errorf("pinned Lean entrypoint audit emitted stderr: %s", strings.TrimSpace(string(result.Stderr)))
	}
	// Parse Stdout again at this backend boundary rather than trusting an
	// injected or future runner's Axioms map. This requires exactly one report
	// for every closure entry and rejects missing reports, sorryAx, and every
	// axiom outside the standard allowlist.
	axioms, err := parseLeanAxiomReport(result.Stdout, closure)
	if err != nil {
		return evidence, fmt.Errorf("audit RestartCap entrypoint closure: %w", err)
	}
	if err := requireRestartCapStandardAxiomAllowlist(axioms, closure); err != nil {
		return evidence, err
	}
	if result.Axioms != nil && !restartCapAxiomMapsEqual(result.Axioms, axioms) {
		return evidence, fmt.Errorf("pinned Lean runner axiom map differs from its audit report")
	}
	observed := restartCapObservedStandardAxioms(axioms, closure)
	evidence = restartCapEntrypointEvidence{
		SpecID:               binding.SpecID,
		ManifestSHA256:       restartCapHashHex(authenticated.manifestDigest),
		SourceSHA256:         restartCapSourceSHA256,
		SpecificationSHA256:  restartCapSpecSHA256,
		ImplementationSHA256: restartCapImplementationSHA256,
		CanonicalIRSHA256:    restartCapCanonicalIRSHA256,
		CombinedSourceSHA256: restartCapHashHex(sha256.Sum256(authenticated.combined)),
		Closure:              closure,
		Axioms:               cloneRestartCapAxiomMap(axioms),
		AuditStdout:          append([]byte(nil), result.Stdout...),
		AuditStderr:          append([]byte(nil), result.Stderr...),
		TCB: restartCapEntrypointRunnerTCBEvidence{
			Runner:                 restartCapManifestRunnerTCB,
			LeanToolchain:          PinnedLeanToolchain,
			LeanExecutable:         tools.lean,
			LeanExecutableSHA256:   restartCapHashHex(tools.leanIdentity.digest),
			StandardAxioms:         append([]string(nil), restartCapStandardAxiomAllowlist...),
			ObservedStandardAxioms: observed,
		},
	}
	return evidence, nil
}

type restartCapAuthenticatedEntrypoint struct {
	manifest       restartCapEntrypointManifest
	manifestDigest [sha256.Size]byte
	combined       []byte
}

// authenticateRestartCapEntrypointSession revalidates the resolved source and
// specification, regenerates the reviewed implementation from the binding,
// strictly decodes the exact manifest, and reads every session artifact via the
// supplied no-follow regular-file operation.
func authenticateRestartCapEntrypointSession(binding *restartCapEntrypointBinding, dir string, manifestBytes []byte, operations restartCapEntrypointRunnerOperations) (restartCapAuthenticatedEntrypoint, error) {
	var authenticated restartCapAuthenticatedEntrypoint
	if binding.Function == nil || binding.Function.IR == nil || binding.Function.Package == nil || binding.Function.Function == nil {
		return authenticated, fmt.Errorf("resolved binding is incomplete")
	}
	if binding.SpecID != GOTTRestartCapReachedSpecID || binding.MaxConstant != restartCapMaxConstant ||
		binding.ImplementationDeclaration != restartCapImplementationDecl {
		return authenticated, fmt.Errorf("binding is not the reviewed RestartCap entrypoint")
	}
	expectedSourcePath, err := restartCapExpectedSourcePath()
	if err != nil {
		return authenticated, err
	}
	if binding.SourcePath != expectedSourcePath || binding.Function.IR.Source.Path != expectedSourcePath ||
		binding.Function.IR.Position.File != expectedSourcePath {
		return authenticated, fmt.Errorf("binding source path is not the fixed repository source")
	}
	if _, err := validateRestartCapResolvedFunction((func(int) bool)(nil), binding.Function); err != nil {
		return authenticated, fmt.Errorf("revalidate resolved function: %w", err)
	}
	if restartCapHashHex(binding.Function.IR.Source.SHA256) != restartCapSourceSHA256 ||
		restartCapHashHex(binding.SourceSHA256) != restartCapSourceSHA256 {
		return authenticated, fmt.Errorf("binding source hash does not match the reviewed source")
	}
	if !bytes.Equal(binding.SpecBytes, restartCapEmbeddedSpec) ||
		restartCapHashHex(binding.SpecSHA256) != restartCapSpecSHA256 ||
		sha256.Sum256(binding.SpecBytes) != binding.SpecSHA256 {
		return authenticated, fmt.Errorf("binding specification bytes or hash do not match the reviewed specification")
	}
	domain := binding.Int64Domain
	if domain.GoType != "int" || domain.LeanType != "Int" || domain.Width != 64 || !domain.Signed ||
		domain.Min != restartCapInt64Min || domain.Max != restartCapInt64Max {
		return authenticated, fmt.Errorf("binding does not have the reviewed signed int64 domain")
	}
	canonical, err := restartCapCanonicalSupportedIRJSON(binding.Function.IR)
	if err != nil {
		return authenticated, fmt.Errorf("revalidate canonical IR: %w", err)
	}
	canonicalDigest := sha256.Sum256(canonical)
	if restartCapHashHex(canonicalDigest) != restartCapCanonicalIRSHA256 {
		return authenticated, fmt.Errorf("canonical IR hash does not match the reviewed shape")
	}

	// Re-read the resolved Go source through the same no-follow regular-file
	// primitive used for session artifacts. Source.go is authenticated, but is
	// never included in the Lean compilation input.
	sourceBytes, err := operations.readFile(binding.SourcePath)
	if err != nil {
		return authenticated, fmt.Errorf("re-read resolved Go source: %w", err)
	}
	sourceDigest := sha256.Sum256(sourceBytes)
	if restartCapHashHex(sourceDigest) != restartCapSourceSHA256 || sourceDigest != binding.SourceSHA256 ||
		sourceDigest != binding.Function.IR.Source.SHA256 {
		return authenticated, fmt.Errorf("resolved Go source changed after binding")
	}
	implementation, err := leanexport.ExportSigned64Geq(binding.Function.IR, binding.ImplementationDeclaration)
	if err != nil {
		return authenticated, fmt.Errorf("re-export reviewed implementation: %w", err)
	}
	implementationDigest := sha256.Sum256(implementation)
	if restartCapHashHex(implementationDigest) != restartCapImplementationSHA256 {
		return authenticated, fmt.Errorf("re-exported implementation hash does not match the reviewed implementation")
	}

	manifest, err := decodeRestartCapEntrypointManifestStrict(manifestBytes)
	if err != nil {
		return authenticated, err
	}
	expected := expectedRestartCapEntrypointManifest(binding)
	if !reflect.DeepEqual(manifest, expected) {
		return authenticated, fmt.Errorf("manifest binding, domain, TCB, or artifact identity differs from the reviewed entrypoint")
	}
	expectedManifestBytes, err := json.Marshal(expected)
	if err != nil {
		return authenticated, fmt.Errorf("encode reviewed RestartCap manifest: %w", err)
	}
	expectedManifestBytes = append(expectedManifestBytes, '\n')
	expectedManifestDigest := sha256.Sum256(expectedManifestBytes)
	if sha256.Sum256(manifestBytes) != expectedManifestDigest {
		return authenticated, fmt.Errorf("manifest hash does not match the reviewed E1 manifest")
	}
	manifestOnDisk, err := operations.readFile(filepath.Join(dir, restartCapManifestFilename))
	if err != nil {
		return authenticated, fmt.Errorf("read manifest artifact without following links: %w", err)
	}
	manifestDigest := sha256.Sum256(manifestBytes)
	if !bytes.Equal(manifestOnDisk, manifestBytes) || sha256.Sum256(manifestOnDisk) != manifestDigest {
		return authenticated, fmt.Errorf("manifest artifact bytes or hash differ from the E1 session")
	}

	artifacts := make(map[string][]byte, 3)
	for _, artifact := range []struct {
		name   string
		want   []byte
		digest [sha256.Size]byte
	}{
		{name: restartCapManifestSourceFilename, want: sourceBytes, digest: sourceDigest},
		{name: restartCapManifestSpecFilename, want: restartCapEmbeddedSpec, digest: sha256.Sum256(restartCapEmbeddedSpec)},
		{name: restartCapManifestImplFilename, want: implementation, digest: implementationDigest},
	} {
		got, err := operations.readFile(filepath.Join(dir, artifact.name))
		if err != nil {
			return authenticated, fmt.Errorf("read %s without following links: %w", artifact.name, err)
		}
		if !bytes.Equal(got, artifact.want) || sha256.Sum256(got) != artifact.digest {
			return authenticated, fmt.Errorf("%s bytes or hash differ from the reviewed artifact", artifact.name)
		}
		artifacts[artifact.name] = got
	}

	// Only these two hash-verified Lean artifacts enter compilation. Add a
	// separator only when the implementation does not already end in LF.
	combined := append([]byte(nil), artifacts[restartCapManifestImplFilename]...)
	if len(combined) == 0 || combined[len(combined)-1] != '\n' {
		combined = append(combined, '\n')
	}
	combined = append(combined, artifacts[restartCapManifestSpecFilename]...)
	authenticated.manifest = manifest
	authenticated.manifestDigest = manifestDigest
	authenticated.combined = combined
	return authenticated, nil
}

func decodeRestartCapEntrypointManifestStrict(data []byte) (restartCapEntrypointManifest, error) {
	var manifest restartCapEntrypointManifest
	decoder := json.NewDecoder(bytes.NewReader(data))
	decoder.DisallowUnknownFields()
	if err := decoder.Decode(&manifest); err != nil {
		return manifest, fmt.Errorf("strictly decode RestartCap manifest: %w", err)
	}
	var trailing json.RawMessage
	if err := decoder.Decode(&trailing); err != io.EOF {
		if err == nil {
			return manifest, fmt.Errorf("RestartCap manifest has trailing JSON data")
		}
		return manifest, fmt.Errorf("RestartCap manifest has invalid trailing data: %w", err)
	}
	// E1 manifests have one deterministic encoding and one final LF. This also
	// rejects duplicate keys and alternate whitespace rather than silently
	// authenticating a different byte representation.
	canonical, err := json.Marshal(manifest)
	if err != nil {
		return manifest, fmt.Errorf("canonicalize decoded RestartCap manifest: %w", err)
	}
	canonical = append(canonical, '\n')
	if !bytes.Equal(data, canonical) {
		return manifest, fmt.Errorf("RestartCap manifest is not the exact deterministic E1 encoding")
	}
	return manifest, nil
}

func expectedRestartCapEntrypointManifest(binding *restartCapEntrypointBinding) restartCapEntrypointManifest {
	return restartCapEntrypointManifest{
		Schema:                   restartCapManifestSchema,
		Version:                  restartCapManifestVersion,
		SpecID:                   GOTTRestartCapReachedSpecID,
		SpecificationDeclaration: restartCapSpecificationDecl,
		Function: restartCapManifestFunction{
			ID:          binding.Function.IR.ID,
			PackagePath: restartCapPackagePath,
			PackageName: restartCapPackageName,
			Name:        restartCapFunctionName,
			Signature: restartCapManifestSignature{
				Params:  []string{binding.Function.IR.Signature.Params[0].String()},
				Results: []string{binding.Function.IR.Signature.Results[0].String()},
			},
		},
		Source: restartCapManifestSource{Path: restartCapSourceRepositoryPath, SHA256: restartCapSourceSHA256},
		Hashes: restartCapManifestHashes{
			Source:         restartCapSourceSHA256,
			CanonicalIR:    restartCapCanonicalIRSHA256,
			Implementation: restartCapImplementationSHA256,
			Specification:  restartCapSpecSHA256,
		},
		Domain: restartCapManifestDomain{
			GoType:         "int",
			LeanType:       "Int",
			Representation: "signed-int64",
			Width:          64,
			Signed:         true,
			Range:          restartCapManifestInt64Range,
			Min:            restartCapManifestInt64MinString,
			Max:            restartCapManifestInt64MaxString,
		},
		Constant: restartCapMaxConstant,
		Lowering: restartCapManifestLowering{
			Operation:  ">=",
			Signed:     true,
			Left:       "arg0",
			Right:      "3",
			ResultType: "Bool",
			Body:       restartCapManifestLoweringBody,
		},
		ImplementationDeclaration: restartCapImplementationDecl,
		TCB: restartCapManifestTCB{
			Resolver:          restartCapManifestResolverTCB,
			Extractor:         restartCapManifestExtractorTCB,
			Exporter:          restartCapManifestExporterTCB,
			ManifestGenerator: restartCapManifestGeneratorTCB,
			FormalSemantics:   restartCapManifestSemanticsTCB,
			Runner:            restartCapManifestRunnerTCB,
			LeanToolchain:     PinnedLeanToolchain,
		},
		Artifacts: restartCapManifestArtifacts{
			Manifest:       restartCapManifestFilename,
			Source:         restartCapManifestSourceFilename,
			Specification:  restartCapManifestSpecFilename,
			Implementation: restartCapManifestImplFilename,
		},
	}
}

// restartCapEntrypointLockedTools snapshots and sanitizes the process
// environment directly. It never calls Lake, GenerateManifest, or consults
// microPi metadata. ELAN_HOME is derived from this same snapshot and validated
// before the Lean executable is resolved and hashed.
func restartCapEntrypointLockedTools(operations restartCapEntrypointRunnerOperations) (*manifestLockedTools, error) {
	input := operations.environ()
	env := make([]string, 0, len(input)+2)
	elanHomeValues := make([]string, 0, 1)
	for _, entry := range input {
		name, value, ok := strings.Cut(entry, "=")
		if !ok || !validManifestEnvironmentName(name) {
			return nil, fmt.Errorf("process environment contains a malformed entry %q", entry)
		}
		switch strings.ToUpper(name) {
		case "ELAN_TOOLCHAIN", "ELAN_HOME", "GOTT_MICROPI_DIR":
			if strings.EqualFold(name, "ELAN_HOME") {
				elanHomeValues = append(elanHomeValues, value)
			}
			continue
		default:
			env = append(env, entry)
		}
	}
	if len(elanHomeValues) > 1 {
		return nil, fmt.Errorf("process environment contains multiple ELAN_HOME values")
	}
	elanHome := ""
	if len(elanHomeValues) == 1 {
		elanHome = elanHomeValues[0]
	}
	if elanHome == "" {
		homeValues := make([]string, 0, 1)
		for _, entry := range env {
			if strings.HasPrefix(entry, "HOME=") {
				homeValues = append(homeValues, strings.TrimPrefix(entry, "HOME="))
			}
		}
		if len(homeValues) != 1 || homeValues[0] == "" {
			return nil, fmt.Errorf("validated ELAN_HOME requires exactly one nonempty HOME fallback")
		}
		elanHome = filepath.Join(homeValues[0], ".elan")
	}
	checkedHome, err := operations.safeElanHome(elanHome)
	if err != nil {
		return nil, fmt.Errorf("validate ELAN_HOME: %w", err)
	}
	env = append(env, "ELAN_HOME="+checkedHome, "ELAN_TOOLCHAIN="+PinnedLeanToolchain)
	if err := validatePinnedLeanEnvironment(env); err != nil {
		return nil, err
	}
	lean, identity, err := operations.resolveExecutable("lean", env)
	if err != nil {
		return nil, fmt.Errorf("resolve and hash pinned Lean executable: %w", err)
	}
	if lean == "" || !filepath.IsAbs(lean) || filepath.Clean(lean) != lean || identity.info == nil {
		return nil, fmt.Errorf("pinned Lean resolver returned an incomplete executable identity")
	}
	return &manifestLockedTools{lean: lean, leanIdentity: identity, env: env}, nil
}

func restartCapAxiomMapsEqual(left, right map[string][]string) bool {
	if len(left) != len(right) {
		return false
	}
	for name, leftAxioms := range left {
		rightAxioms, ok := right[name]
		if !ok || len(leftAxioms) != len(rightAxioms) {
			return false
		}
		for i := range leftAxioms {
			if leftAxioms[i] != rightAxioms[i] {
				return false
			}
		}
	}
	return true
}

func requireRestartCapStandardAxiomAllowlist(axioms map[string][]string, closure []string) error {
	allowed := make(map[string]struct{}, len(restartCapStandardAxiomAllowlist))
	for _, axiom := range restartCapStandardAxiomAllowlist {
		allowed[axiom] = struct{}{}
	}
	for _, name := range closure {
		for _, axiom := range axioms[name] {
			if axiom == "sorryAx" {
				return fmt.Errorf("audit RestartCap entrypoint closure: sorryAx is forbidden")
			}
			if _, ok := allowed[axiom]; !ok {
				return fmt.Errorf("audit RestartCap entrypoint closure: axiom %q is not in the explicit standard allowlist", axiom)
			}
		}
	}
	return nil
}

func cloneRestartCapAxiomMap(input map[string][]string) map[string][]string {
	out := make(map[string][]string, len(input))
	for name, axioms := range input {
		out[name] = append([]string{}, axioms...)
	}
	return out
}

func restartCapObservedStandardAxioms(axioms map[string][]string, closure []string) []string {
	var observed []string
	for _, allowed := range restartCapStandardAxiomAllowlist {
		for _, name := range closure {
			found := false
			for _, axiom := range axioms[name] {
				if axiom == allowed {
					found = true
					break
				}
			}
			if found {
				observed = append(observed, allowed)
				break
			}
		}
	}
	return observed
}
