// Package leanbridge exposes GoTT's verified Lean entrypoint boundary.
//
// A binding identifies one Go implementation function and the exact Lean
// specification text that must be verified for it. Verification is fail-closed:
// only LeanImplementationLevel is a successful result.
package leanbridge

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"reflect"
	"testing"

	internal "github.com/DustinEwan/GoTT/internal/leanbridge"
)

// SpecBinding binds one implementation entrypoint to its authoritative Lean
// specification. SpecFile contains the exact Lean source text (for example,
// from go:embed), not a filesystem path. SpecSHA256 pins those exact bytes.
type SpecBinding struct {
	ID         string
	SpecFile   string
	SpecSHA256 string
}

// VerificationResult is the public verification level. Only
// LeanImplementationLevel denotes a successful verified entrypoint.
type VerificationResult = internal.VerificationResult

const (
	// Unsupported means that verification did not establish LeanImplementationLevel.
	Unsupported = internal.Unsupported
	// StructuralOnly means that only structural verification completed.
	StructuralOnly = internal.StructuralOnly
	// Differential means that only differential verification completed.
	Differential = internal.Differential
	// ModelLevel means that only model-level verification completed.
	ModelLevel = internal.ModelLevel
	// LeanImplementationLevel means the named Lean implementation was verified.
	LeanImplementationLevel = internal.LeanImplementationLevel
)

// ErrUnsupported is returned for every verification failure.
var ErrUnsupported = internal.ErrUnsupported

// VerificationDomain describes the explicit signed domain checked by the
// verified Lean equivalence theorem.
type VerificationDomain struct {
	GoType         string
	LeanType       string
	Representation string
	Width          int
	Signed         bool
	Min            string
	Max            string
}

// VerificationTCBEvidence records the stages and executable in the
// verification trust boundary.
type VerificationTCBEvidence struct {
	FunctionResolution     string
	SSAExtraction          string
	ManifestGeneration     string
	Export                 string
	LeanToolchain          string
	LeanRunner             string
	LeanExecutable         string
	LeanExecutableSHA256   string
	StandardAxioms         []string
	ObservedStandardAxioms []string
}

// VerificationEvidence is structured evidence returned after successful
// verification. Byte slices, closure, and axiom lists are independent copies;
// callers may inspect or modify them without changing internal evidence.
type VerificationEvidence struct {
	SpecID               string
	Source               []byte
	CanonicalIR          []byte
	Spec                 []byte
	DomainBytes          []byte
	Implementation       []byte
	Manifest             []byte
	Domain               VerificationDomain
	SourceSHA256         [sha256.Size]byte
	CanonicalIRSHA256    [sha256.Size]byte
	SpecSHA256           [sha256.Size]byte
	DomainSHA256         [sha256.Size]byte
	ImplementationSHA256 [sha256.Size]byte
	ManifestSHA256       [sha256.Size]byte
	CombinedSourceSHA256 [sha256.Size]byte
	Lowering             string
	Toolchain            string
	AuditStdout          []byte
	AuditStderr          []byte
	TCB                  VerificationTCBEvidence
	Closure              []string
	Axioms               map[string][]string
}

// validateSpecBinding checks the public authentication boundary before any
// function resolution or SSA extraction. The internal artifact path repeats
// these checks as part of its authenticated binding/session construction.
func validateSpecBinding(binding SpecBinding) error {
	if binding.ID == "" {
		return fmt.Errorf("specification ID is empty")
	}
	if binding.SpecFile == "" {
		return fmt.Errorf("Lean specification text is empty")
	}
	if len(binding.SpecSHA256) != sha256.Size*2 {
		return fmt.Errorf("specification SHA-256 must contain exactly 64 hexadecimal digits")
	}
	for _, c := range []byte(binding.SpecSHA256) {
		if !((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f')) {
			return fmt.Errorf("specification SHA-256 must be lowercase hexadecimal")
		}
	}
	sum := sha256.Sum256([]byte(binding.SpecFile))
	if binding.SpecSHA256 != hex.EncodeToString(sum[:]) {
		return fmt.Errorf("specification SHA-256 does not match SpecFile")
	}
	return nil
}

// VerifySpec verifies fn against binding. It returns LeanImplementationLevel
// only on success; every failure returns Unsupported and an error wrapping
// ErrUnsupported.
func VerifySpec(t *testing.T, fn any, binding SpecBinding) (VerificationResult, error) {
	result, _, err := VerifySpecWithEvidence(t, fn, binding)
	return result, err
}

// VerifySpecWithEvidence verifies fn against binding and returns structured
// evidence only after LeanImplementationLevel success. Every failure returns
// Unsupported, zero evidence, and an error wrapping ErrUnsupported.
func VerifySpecWithEvidence(t *testing.T, fn any, binding SpecBinding) (VerificationResult, VerificationEvidence, error) {
	if t == nil {
		return Unsupported, VerificationEvidence{}, unsupportedVerificationError(fmt.Errorf("testing.T is nil"))
	}
	if err := validateSpecBinding(binding); err != nil {
		return Unsupported, VerificationEvidence{}, unsupportedVerificationError(err)
	}

	internalBinding := internal.SpecBinding{
		ID:         binding.ID,
		SpecFile:   binding.SpecFile,
		SpecSHA256: binding.SpecSHA256,
	}
	result, internalEvidence, err := internal.VerifySpecWithBinding(t, fn, internalBinding)
	if err != nil {
		return Unsupported, VerificationEvidence{}, unsupportedVerificationError(err)
	}
	if result != LeanImplementationLevel {
		return Unsupported, VerificationEvidence{}, unsupportedVerificationError(nil)
	}
	// Repeat authentication at the public boundary. This is deliberately not
	// just a nonzero/zero struct check: fabricated backend evidence must never
	// become public LeanImplementationLevel evidence.
	if err := internal.ValidateAppEntrypointEvidence(fn, internalBinding, internalEvidence); err != nil {
		return Unsupported, VerificationEvidence{}, unsupportedVerificationError(err)
	}

	evidence := VerificationEvidence{
		SpecID:         internalEvidence.SpecID,
		Source:         cloneEvidenceBytes(internalEvidence.Source),
		CanonicalIR:    cloneEvidenceBytes(internalEvidence.CanonicalIR),
		Spec:           cloneEvidenceBytes(internalEvidence.Spec),
		DomainBytes:    cloneEvidenceBytes(internalEvidence.DomainBytes),
		Implementation: cloneEvidenceBytes(internalEvidence.Implementation),
		Manifest:       cloneEvidenceBytes(internalEvidence.Manifest),
		Domain: VerificationDomain{
			GoType:         internalEvidence.Domain.GoType,
			LeanType:       internalEvidence.Domain.LeanType,
			Representation: internalEvidence.Domain.Representation,
			Width:          internalEvidence.Domain.Width,
			Signed:         internalEvidence.Domain.Signed,
			Min:            internalEvidence.Domain.Min,
			Max:            internalEvidence.Domain.Max,
		},
		SourceSHA256:         internalEvidence.SourceSHA256,
		CanonicalIRSHA256:    internalEvidence.CanonicalIRSHA256,
		SpecSHA256:           internalEvidence.SpecSHA256,
		DomainSHA256:         internalEvidence.DomainSHA256,
		ImplementationSHA256: internalEvidence.ImplementationSHA256,
		ManifestSHA256:       internalEvidence.ManifestSHA256,
		CombinedSourceSHA256: internalEvidence.CombinedSourceSHA256,
		Lowering:             internalEvidence.Lowering,
		Toolchain:            internalEvidence.Toolchain,
		AuditStdout:          cloneEvidenceBytes(internalEvidence.AuditStdout),
		AuditStderr:          cloneEvidenceBytes(internalEvidence.AuditStderr),
		TCB: VerificationTCBEvidence{
			FunctionResolution:     internalEvidence.TCB.FunctionResolution,
			SSAExtraction:          internalEvidence.TCB.SSAExtraction,
			ManifestGeneration:     internalEvidence.TCB.ManifestGeneration,
			Export:                 internalEvidence.TCB.Export,
			LeanToolchain:          internalEvidence.TCB.LeanToolchain,
			LeanRunner:             internalEvidence.TCB.LeanRunner,
			LeanExecutable:         internalEvidence.TCB.LeanExecutable,
			LeanExecutableSHA256:   internalEvidence.TCB.LeanExecutableSHA256,
			StandardAxioms:         cloneEvidenceStrings(internalEvidence.TCB.StandardAxioms),
			ObservedStandardAxioms: cloneEvidenceStrings(internalEvidence.TCB.ObservedStandardAxioms),
		},
		Closure: cloneEvidenceStrings(internalEvidence.Closure),
		Axioms:  cloneEvidenceAxioms(internalEvidence.Axioms),
	}
	if reflect.DeepEqual(evidence, VerificationEvidence{}) {
		return Unsupported, VerificationEvidence{}, unsupportedVerificationError(fmt.Errorf("authenticated evidence is empty"))
	}
	return result, evidence, nil
}

func unsupportedVerificationError(err error) error {
	if err == nil {
		return fmt.Errorf("%w: verification did not reach LeanImplementationLevel", ErrUnsupported)
	}
	if errors.Is(err, ErrUnsupported) {
		return err
	}
	return fmt.Errorf("%w: %w", ErrUnsupported, err)
}

func cloneEvidenceBytes(value []byte) []byte {
	if value == nil {
		return nil
	}
	cloned := make([]byte, len(value))
	copy(cloned, value)
	return cloned
}

func cloneEvidenceStrings(value []string) []string {
	if value == nil {
		return nil
	}
	cloned := make([]string, len(value))
	copy(cloned, value)
	return cloned
}

func cloneEvidenceAxioms(value map[string][]string) map[string][]string {
	if value == nil {
		return nil
	}
	cloned := make(map[string][]string, len(value))
	for declaration, axioms := range value {
		cloned[declaration] = cloneEvidenceStrings(axioms)
	}
	return cloned
}
