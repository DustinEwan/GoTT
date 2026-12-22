package leanbridge

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/selfcontained/backoff"
	"golang.org/x/tools/go/packages"
)

const appBindingBackoffSpec = `/-
Exact bounded signed int64 entrypoint:
` + "`GoTT.Backoff.Implementation (arg0 : Int) : Bool`" + `, with ` + "`attempts`" + ` in
` + "`[-9223372036854775808, 9223372036854775807]`" + `.
The implementation bytes are supplied by the ephemeral generated manifest.
This file is a focused binding fixture and has no imports.
-/

def GoTT.Backoff.Specification (attempts : Int) : Bool :=
  if attempts < (5 : Int) then false else true

theorem GoTT.Backoff.BackoffReadyMatchesSpecification
    (attempts : Int)
    (_lowerBound : -(9223372036854775808 : Int) ≤ attempts)
    (_upperBound : attempts ≤ 9223372036854775807) :
    GoTT.Backoff.Implementation attempts = GoTT.Backoff.Specification attempts := by
  by_cases h : attempts < 5
  · simp [GoTT.Backoff.Implementation, GoTT.Backoff.Specification, h]
  · simp [GoTT.Backoff.Implementation, GoTT.Backoff.Specification, h]
    omega
`

func appBindingBackoffBinding() SpecBinding {
	digest := sha256.Sum256([]byte(appBindingBackoffSpec))
	return SpecBinding{
		ID:         "GOTT-BACKOFF-READY-001",
		SpecFile:   appBindingBackoffSpec,
		SpecSHA256: hex.EncodeToString(digest[:]),
	}
}

func TestBindAppEntrypointAuthenticatedFixture(t *testing.T) {
	binding := appBindingBackoffBinding()
	bound, err := bindAppEntrypoint(backoff.BackoffReady, binding)
	if err != nil {
		t.Fatalf("bindAppEntrypoint(backoff fixture) error = %v", err)
	}
	if bound == nil || bound.Implementation == nil || bound.Resolved == nil || bound.Resolved.IR == nil {
		t.Fatalf("bindAppEntrypoint returned incomplete binding: %+v", bound)
	}
	if bound.Spec.ID != binding.ID || bound.Spec.SpecFile != binding.SpecFile || bound.Spec.SpecSHA256 != binding.SpecSHA256 {
		t.Fatalf("bound spec metadata = %+v, want %+v", bound.Spec, binding)
	}
	if string(bound.SpecBytes) != binding.SpecFile {
		t.Fatal("bound SpecBytes differ from exact embedded SpecFile text")
	}
	if bound.Domain.GoType != "int" || bound.Domain.LeanType != "Int" || bound.Domain.Representation != "signed-int64" ||
		bound.Domain.Width != 64 || !bound.Domain.Signed || bound.Domain.Min != appOwnedInt64Min || bound.Domain.Max != appOwnedInt64Max {
		t.Fatalf("bound domain = %+v", bound.Domain)
	}
	domainJSON, err := json.Marshal(bound.Domain)
	if err != nil {
		t.Fatal(err)
	}
	if bound.DomainSHA256 != sha256.Sum256(domainJSON) {
		t.Fatalf("DomainSHA256 = %x, want sha256(json.Marshal(domain)) = %x", bound.DomainSHA256, sha256.Sum256(domainJSON))
	}
	if bound.ImplementationDeclaration != "GoTT.Backoff.Implementation" ||
		bound.SpecificationDeclaration != "GoTT.Backoff.Specification" ||
		bound.ProofDeclaration != "GoTT.Backoff.BackoffReadyMatchesSpecification" {
		t.Fatalf("bound declaration closure = %q, %q, %q", bound.ImplementationDeclaration, bound.SpecificationDeclaration, bound.ProofDeclaration)
	}
}

func TestBindAppEntrypointRejectsBeforeExtraction(t *testing.T) {
	valid := appBindingBackoffBinding()
	wrongDomain := strings.Replace(valid.SpecFile,
		"(_lowerBound : -(9223372036854775808 : Int) ≤ attempts)",
		"(_lowerBound : (0 : Int) ≤ attempts)", 1)
	if wrongDomain == valid.SpecFile {
		t.Fatal("domain fixture mutation did not apply")
	}
	wrongDomainHash := sha256.Sum256([]byte(wrongDomain))
	tests := []struct {
		name    string
		binding SpecBinding
	}{
		{
			name: "wrong spec hash",
			binding: func() SpecBinding {
				b := valid
				b.SpecSHA256 = strings.Repeat("0", 64)
				return b
			}(),
		},
		{
			name: "mismatched spec ID",
			binding: func() SpecBinding {
				b := valid
				b.ID = "GOTT-BACKOFF-READY-WRONG-001"
				return b
			}(),
		},
		{
			name: "mismatched spec domain",
			binding: SpecBinding{
				ID:         valid.ID,
				SpecFile:   wrongDomain,
				SpecSHA256: hex.EncodeToString(wrongDomainHash[:]),
			},
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			called := false
			bound, err := bindAppEntrypointWithOperations(backoff.BackoffReady, test.binding, appOwnedBindingOperations{
				intSize: 64,
				resolve: func(any) (*ResolvedFunction, error) {
					called = true
					return nil, errors.New("resolver must not be called")
				},
				readFile: os.ReadFile,
			})
			if err == nil || bound != nil {
				t.Fatalf("bindAppEntrypoint accepted invalid binding: bound=%+v err=%v", bound, err)
			}
			if called {
				t.Fatal("resolver was called before spec hash/ID/domain validation completed")
			}
			if !errors.Is(err, ErrUnsupported) {
				t.Fatalf("error = %v, want ErrUnsupported", err)
			}
		})
	}
}

func TestValidateAppOwnedModuleLayoutFailsClosed(t *testing.T) {
	if err := validateAppOwnedModuleLayout(&packages.Package{}, ""); err == nil {
		t.Fatal("nil module metadata unexpectedly accepted")
	}
	if err := validateAppOwnedModuleLayout(&packages.Package{Module: &packages.Module{Path: "example.com/other", Main: true}}, ""); err == nil {
		t.Fatal("incomplete module layout unexpectedly accepted")
	}
}

func TestAppOwnedIdentityFromProofDeclaration(t *testing.T) {
	function, id, err := appOwnedIdentityFromProofDeclaration("GoTT.Backoff.BackoffReadyMatchesSpecification")
	if err != nil {
		t.Fatal(err)
	}
	if function != "BackoffReady" || id != "GOTT-BACKOFF-READY-001" {
		t.Fatalf("identity = %q/%q", function, id)
	}
	if appBindingBackoffBinding().SpecFile != appBindingBackoffSpec {
		t.Fatal("fixture binding changed exact spec text")
	}
}
