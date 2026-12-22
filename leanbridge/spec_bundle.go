package leanbridge

import (
	"context"
	"crypto/sha256"
	"fmt"
	"reflect"
	"strings"
	"testing"

	internal "github.com/DustinEwan/GoTT/internal/leanbridge"
)

// SpecBundleModule is one app-owned Lean module in a SpecBundleBinding.
// Source is exact UTF-8 Lean source bytes and SHA256 is its lower-case
// hexadecimal SHA-256 digest. The specification and its imported model closure
// must not import or alias generated Implementation symbols; the proof module
// imports the implementation to state and prove the equality contract.
type SpecBundleModule struct {
	Name   string
	Source string
	SHA256 string
}

// SpecBundleBinding binds a self-contained app-owned Lean specification and
// proof bundle to the entrypoint passed to VerifySpecBundle. The binding is
// ephemeral: it is never persisted, cached, or registered globally, and the
// exact source bytes/hashes supplied here are verified on every check.
type SpecBundleBinding struct {
	ID      string
	Modules []SpecBundleModule
}

// BundleSourceEvidence records one extracted Go source file and its exact
// bytes/digest.
type BundleSourceEvidence struct {
	Name   string
	SHA256 [sha256.Size]byte
	Source []byte
}

// BundleModuleEvidence records one app-owned Lean module, its exact bytes,
// and its digest in canonical bundle order.
type BundleModuleEvidence struct {
	Name   string
	SHA256 [sha256.Size]byte
	Source []byte
}

// BundleTCBEvidence records the pinned toolchain, executable identity, runner
// binding, and axiom boundary used by a successful bundle check.
type BundleTCBEvidence struct {
	FunctionResolution     string
	SemanticExtraction     string
	Lowering               string
	LeanBundle             string
	LeanToolchain          string
	LeanRunner             string
	LeanExecutable         string
	LeanExecutableSHA256   string
	ELANHome               string
	WorkspaceBinding       string
	StandardAxioms         []string
	ObservedStandardAxioms []string
}

// BundleEvidence is structured, deterministic evidence returned only after a
// successful Lean implementation-level contract check. It contains no
// temporary workspace paths and is reauthenticated against the current
// function resolution, semantic extraction, lowering, spec bundle, toolchain
// identity, closure, and axiom report before being exposed.
type BundleEvidence struct {
	SpecID                        string
	BindingSHA256                 [sha256.Size]byte
	GoEntrypoint                  string
	Entrypoint                    string
	EntryName                     string
	InputType                     string
	ResultType                    string
	PackagePath                   string
	PackageName                   string
	Sources                       []BundleSourceEvidence
	SourceSHA256                  [sha256.Size]byte
	SemanticIR                    []byte
	SemanticIRSHA256              [sha256.Size]byte
	RuntimeSource                 []byte
	RuntimeSHA256                 [sha256.Size]byte
	GeneratedTypes                []byte
	GeneratedTypesSHA256          [sha256.Size]byte
	GeneratedImplementation       []byte
	GeneratedImplementationSHA256 [sha256.Size]byte
	LoweringMetadata              []byte
	LoweringMetadataSHA256        [sha256.Size]byte
	AppModules                    []BundleModuleEvidence
	AppBundleSHA256               [sha256.Size]byte
	Contract                      []byte
	ContractSHA256                [sha256.Size]byte
	Manifest                      []byte
	ManifestSHA256                [sha256.Size]byte
	CompileOrder                  []string
	Closure                       []string
	Axioms                        map[string][]string
	TCB                           BundleTCBEvidence
}

// VerifySpecBundle verifies fn against the exact app-owned Lean specification
// and proof bundle in binding. On any failure it returns Unsupported and an
// error wrapping ErrUnsupported.
func VerifySpecBundle(t *testing.T, fn any, binding SpecBundleBinding) (VerificationResult, error) {
	result, _, err := VerifySpecBundleWithEvidence(t, fn, binding)
	return result, err
}

// VerifySpecBundleWithEvidence verifies fn against binding and returns
// authenticated evidence only on LeanImplementationLevel success. All failure
// paths return Unsupported, zero evidence, and an error wrapping
// ErrUnsupported.
func VerifySpecBundleWithEvidence(t *testing.T, fn any, binding SpecBundleBinding) (VerificationResult, BundleEvidence, error) {
	if t == nil {
		return Unsupported, BundleEvidence{}, unsupportedVerificationError(fmt.Errorf("testing.T is nil"))
	}
	internalBinding, err := convertSpecBundleBinding(binding)
	if err != nil {
		return Unsupported, BundleEvidence{}, unsupportedVerificationError(err)
	}
	if fn == nil {
		return Unsupported, BundleEvidence{}, unsupportedVerificationError(fmt.Errorf("entrypoint function is nil"))
	}
	internalEvidence, err := internal.VerifyGeneralSpecBundle(context.Background(), fn, internalBinding)
	if err != nil {
		return Unsupported, BundleEvidence{}, unsupportedVerificationError(err)
	}
	// The internal result is reauthenticated at this public boundary before it
	// can be converted or exposed. A mismatch is fail-closed zero evidence.
	if err := internal.ReauthenticateGeneralEvidence(context.Background(), fn, internalBinding, internalEvidence); err != nil {
		return Unsupported, BundleEvidence{}, unsupportedVerificationError(fmt.Errorf("reauthenticate bundle evidence: %w", err))
	}
	evidence := convertBundleEvidence(internalEvidence)
	if reflect.DeepEqual(evidence, BundleEvidence{}) {
		return Unsupported, BundleEvidence{}, unsupportedVerificationError(fmt.Errorf("authenticated bundle evidence is empty"))
	}
	if err := validatePublicBundleEvidenceShape(evidence, binding); err != nil {
		return Unsupported, BundleEvidence{}, unsupportedVerificationError(err)
	}
	return LeanImplementationLevel, evidence, nil
}

func convertSpecBundleBinding(binding SpecBundleBinding) (internal.GeneralSpecBinding, error) {
	if strings.TrimSpace(binding.ID) == "" {
		return internal.GeneralSpecBinding{}, fmt.Errorf("spec bundle ID is empty")
	}
	if len(binding.Modules) == 0 {
		return internal.GeneralSpecBinding{}, fmt.Errorf("spec bundle modules are empty")
	}
	modules := make([]internal.GeneralSpecModule, 0, len(binding.Modules))
	seen := make(map[string]bool, len(binding.Modules))
	for _, module := range binding.Modules {
		if module.Name == "" {
			return internal.GeneralSpecBinding{}, fmt.Errorf("spec bundle module name is empty")
		}
		if seen[module.Name] {
			return internal.GeneralSpecBinding{}, fmt.Errorf("spec bundle contains duplicate module %q", module.Name)
		}
		seen[module.Name] = true
		modules = append(modules, internal.GeneralSpecModule{
			Name:   module.Name,
			Source: module.Source,
			SHA256: module.SHA256,
		})
	}
	return internal.GeneralSpecBinding{ID: binding.ID, Modules: modules}, nil
}

func convertBundleEvidence(in internal.GeneralEvidence) BundleEvidence {
	out := BundleEvidence{
		SpecID:                        in.SpecID,
		BindingSHA256:                 in.BindingSHA256,
		GoEntrypoint:                  in.GoEntrypoint,
		Entrypoint:                    in.Entrypoint,
		EntryName:                     in.EntryName,
		InputType:                     in.InputType,
		ResultType:                    in.ResultType,
		PackagePath:                   in.PackagePath,
		PackageName:                   in.PackageName,
		SourceSHA256:                  in.SourceSHA256,
		SemanticIR:                    append([]byte(nil), in.SemanticIR...),
		SemanticIRSHA256:              in.SemanticIRSHA256,
		RuntimeSource:                 append([]byte(nil), in.RuntimeSource...),
		RuntimeSHA256:                 in.RuntimeSHA256,
		GeneratedTypes:                append([]byte(nil), in.GeneratedTypes...),
		GeneratedTypesSHA256:          in.GeneratedTypesSHA256,
		GeneratedImplementation:       append([]byte(nil), in.GeneratedImplementation...),
		GeneratedImplementationSHA256: in.GeneratedImplementationSHA256,
		LoweringMetadata:              append([]byte(nil), in.LoweringMetadata...),
		LoweringMetadataSHA256:        in.LoweringMetadataSHA256,
		AppBundleSHA256:               in.AppBundleSHA256,
		Contract:                      append([]byte(nil), in.Contract...),
		ContractSHA256:                in.ContractSHA256,
		Manifest:                      append([]byte(nil), in.Manifest...),
		ManifestSHA256:                in.ManifestSHA256,
		CompileOrder:                  append([]string(nil), in.CompileOrder...),
		Closure:                       append([]string(nil), in.Closure...),
		Axioms:                        make(map[string][]string, len(in.Axioms)),
		TCB: BundleTCBEvidence{
			FunctionResolution:     in.TCB.FunctionResolution,
			SemanticExtraction:     in.TCB.SemanticExtraction,
			Lowering:               in.TCB.Lowering,
			LeanBundle:             in.TCB.LeanBundle,
			LeanToolchain:          in.TCB.LeanToolchain,
			LeanRunner:             in.TCB.LeanRunner,
			LeanExecutable:         in.TCB.LeanExecutable,
			LeanExecutableSHA256:   in.TCB.LeanExecutableSHA256,
			ELANHome:               in.TCB.ELANHome,
			WorkspaceBinding:       in.TCB.WorkspaceBinding,
			StandardAxioms:         append([]string(nil), in.TCB.StandardAxioms...),
			ObservedStandardAxioms: append([]string(nil), in.TCB.ObservedStandardAxioms...),
		},
	}
	out.Sources = make([]BundleSourceEvidence, len(in.Sources))
	for i := range in.Sources {
		out.Sources[i] = BundleSourceEvidence{
			Name:   in.Sources[i].Name,
			SHA256: in.Sources[i].SHA256,
			Source: append([]byte(nil), in.Sources[i].Source...),
		}
	}
	out.AppModules = make([]BundleModuleEvidence, len(in.AppModules))
	for i := range in.AppModules {
		out.AppModules[i] = BundleModuleEvidence{
			Name:   in.AppModules[i].Name,
			SHA256: in.AppModules[i].SHA256,
			Source: append([]byte(nil), in.AppModules[i].Source...),
		}
	}
	for key, values := range in.Axioms {
		out.Axioms[key] = append([]string(nil), values...)
	}
	return out
}

func validatePublicBundleEvidenceShape(evidence BundleEvidence, binding SpecBundleBinding) error {
	if evidence.SpecID != binding.ID {
		return fmt.Errorf("evidence spec ID %q differs from binding ID %q", evidence.SpecID, binding.ID)
	}
	if len(evidence.Sources) == 0 || len(evidence.AppModules) == 0 {
		return fmt.Errorf("evidence is missing source or app module bytes")
	}
	if evidence.TCB.LeanToolchain == "" || evidence.TCB.LeanExecutableSHA256 == "" {
		return fmt.Errorf("evidence is missing pinned toolchain identity")
	}
	for _, source := range evidence.Sources {
		if sha256.Sum256(source.Source) != source.SHA256 {
			return fmt.Errorf("evidence source %q digest does not match bytes", source.Name)
		}
	}
	for _, module := range evidence.AppModules {
		if sha256.Sum256(module.Source) != module.SHA256 {
			return fmt.Errorf("evidence app module %q digest does not match bytes", module.Name)
		}
	}
	if sha256.Sum256(evidence.GeneratedTypes) != evidence.GeneratedTypesSHA256 {
		return fmt.Errorf("evidence generated types digest does not match bytes")
	}
	if sha256.Sum256(evidence.GeneratedImplementation) != evidence.GeneratedImplementationSHA256 {
		return fmt.Errorf("evidence generated implementation digest does not match bytes")
	}
	if sha256.Sum256(evidence.RuntimeSource) != evidence.RuntimeSHA256 {
		return fmt.Errorf("evidence runtime digest does not match bytes")
	}
	if sha256.Sum256(evidence.SemanticIR) != evidence.SemanticIRSHA256 {
		return fmt.Errorf("evidence semantic IR digest does not match bytes")
	}
	if sha256.Sum256(evidence.Contract) != evidence.ContractSHA256 {
		return fmt.Errorf("evidence contract digest does not match bytes")
	}
	if sha256.Sum256(evidence.Manifest) != evidence.ManifestSHA256 {
		return fmt.Errorf("evidence manifest digest does not match bytes")
	}
	if len(evidence.Closure) == 0 || len(evidence.Axioms) != len(evidence.Closure) {
		return fmt.Errorf("evidence axiom closure is incomplete")
	}
	for _, declaration := range evidence.Closure {
		if _, ok := evidence.Axioms[declaration]; !ok {
			return fmt.Errorf("evidence axiom report omits closure declaration %q", declaration)
		}
	}
	return nil
}
