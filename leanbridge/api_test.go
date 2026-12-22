package leanbridge

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"reflect"
	"strings"
	"testing"

	internal "github.com/DustinEwan/GoTT/internal/leanbridge"
)

func u1TestSpecBinding(spec string) SpecBinding {
	sum := sha256.Sum256([]byte(spec))
	return SpecBinding{
		ID:         "GOTT-TEST-SPEC-001",
		SpecFile:   spec,
		SpecSHA256: hex.EncodeToString(sum[:]),
	}
}

// The fixed internal RestartCapReached compatibility signature must remain
// source-compatible while the public binding-based API is added.
var _ func(*testing.T, any, string) (internal.VerificationResult, error) = internal.VerifySpec

func TestU1ValidateSpecBinding(t *testing.T) {
	valid := u1TestSpecBinding("theorem Example := by trivial")
	if err := validateSpecBinding(valid); err != nil {
		t.Fatalf("validateSpecBinding(valid) returned %v", err)
	}

	tests := []struct {
		name   string
		mutate func(*SpecBinding)
	}{
		{name: "missing ID", mutate: func(b *SpecBinding) { b.ID = "" }},
		{name: "missing specification", mutate: func(b *SpecBinding) { b.SpecFile = "" }},
		{name: "short hash", mutate: func(b *SpecBinding) { b.SpecSHA256 = b.SpecSHA256[:12] }},
		{name: "uppercase hash", mutate: func(b *SpecBinding) { b.SpecSHA256 = strings.ToUpper(b.SpecSHA256) }},
		{name: "non hexadecimal hash", mutate: func(b *SpecBinding) { b.SpecSHA256 = strings.Repeat("z", 64) }},
		{name: "hash does not pin source", mutate: func(b *SpecBinding) { b.SpecFile += "\n-- changed" }},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			binding := valid
			test.mutate(&binding)
			if err := validateSpecBinding(binding); err == nil {
				t.Fatal("validateSpecBinding returned nil for an invalid binding")
			}
		})
	}
}

func TestU1VerifySpecRejectsInvalidBinding(t *testing.T) {
	binding := u1TestSpecBinding("theorem Example := by trivial")
	binding.SpecFile += "\n-- unauthenticated change"
	result, err := VerifySpec(t, func(int) bool { return true }, binding)
	if result != Unsupported {
		t.Fatalf("VerifySpec result = %q, want Unsupported", result)
	}
	if !errors.Is(err, ErrUnsupported) {
		t.Fatalf("VerifySpec error = %v, want ErrUnsupported", err)
	}
}

func TestU1VerifySpecWithEvidenceFailureReturnsZeroEvidence(t *testing.T) {
	binding := u1TestSpecBinding("theorem Example := by trivial")
	binding.ID = ""
	result, evidence, err := VerifySpecWithEvidence(t, nil, binding)
	if result != Unsupported {
		t.Fatalf("VerifySpecWithEvidence result = %q, want Unsupported", result)
	}
	if !errors.Is(err, ErrUnsupported) {
		t.Fatalf("VerifySpecWithEvidence error = %v, want ErrUnsupported", err)
	}
	if !reflect.DeepEqual(evidence, VerificationEvidence{}) {
		t.Fatalf("VerifySpecWithEvidence evidence = %#v, want zero evidence", evidence)
	}
}

func TestU1VerifySpecWithEvidenceRejectsNilTestingT(t *testing.T) {
	binding := u1TestSpecBinding("theorem Example := by trivial")
	result, evidence, err := VerifySpecWithEvidence(nil, nil, binding)
	if result != Unsupported {
		t.Fatalf("VerifySpecWithEvidence result = %q, want Unsupported", result)
	}
	if !errors.Is(err, ErrUnsupported) {
		t.Fatalf("VerifySpecWithEvidence error = %v, want ErrUnsupported", err)
	}
	if !reflect.DeepEqual(evidence, VerificationEvidence{}) {
		t.Fatalf("VerifySpecWithEvidence evidence = %#v, want zero evidence", evidence)
	}
}
