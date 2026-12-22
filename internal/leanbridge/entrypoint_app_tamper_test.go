//go:build linux

package leanbridge

// These are negative app-binding fixtures. Recomputed hashes in the unit-test
// helper are deliberate: they let tests reach declaration, domain, and proof
// validation instead of being stopped at the outer source-hash check. No
// tampered fixture is treated as proof evidence.

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/selfcontained/backoff"
)

func appNegativeSpec(t *testing.T) string {
	t.Helper()
	contents, err := os.ReadFile(filepath.Join("..", "..", "examples", "selfcontained", "backoff", "gottspec", "backoff.lean"))
	if err != nil {
		t.Fatalf("read app-owned Backoff specification: %v", err)
	}
	return string(contents)
}

func appNegativeValidBinding(t *testing.T) SpecBinding {
	t.Helper()
	spec := appNegativeSpec(t)
	return SpecBinding{
		ID:         backoff.BackoffReadySpecID,
		SpecFile:   spec,
		SpecSHA256: appNegativeHash(spec),
	}
}

func appNegativeBindingForSpec(spec string) SpecBinding {
	return SpecBinding{
		ID:         backoff.BackoffReadySpecID,
		SpecFile:   spec,
		SpecSHA256: appNegativeHash(spec),
	}
}

func appNegativeHash(spec string) string {
	digest := sha256.Sum256([]byte(spec))
	return hex.EncodeToString(digest[:])
}

func appNegativeReplaceOnce(t *testing.T, spec, oldText, newText string) string {
	t.Helper()
	if strings.Count(spec, oldText) != 1 {
		t.Fatalf("negative fixture marker %q occurs %d times, want exactly one", oldText, strings.Count(spec, oldText))
	}
	return strings.Replace(spec, oldText, newText, 1)
}

func appNegativeReplaceTheorem(t *testing.T, spec, statement, proof string) string {
	t.Helper()
	const marker = "theorem GoTT.Backoff.BackoffReadyMatchesSpecification"
	index := strings.Index(spec, marker)
	if index < 0 || strings.Count(spec, marker) != 1 {
		t.Fatalf("app proof theorem marker occurs %d times, want exactly one", strings.Count(spec, marker))
	}
	return spec[:index] + "theorem GoTT.Backoff.BackoffReadyMatchesSpecification\n" +
		"    (attempts : Int)\n" +
		"    (_lowerBound : -(9223372036854775808 : Int) ≤ attempts)\n" +
		"    (_upperBound : attempts ≤ 9223372036854775807) :\n" +
		"    " + statement + " := by\n" + proof + "\n"
}

func appNegativeRequireUnsupported(t *testing.T, result VerificationResult, evidence appEntrypointEvidence, err error) {
	t.Helper()
	if result != Unsupported {
		t.Fatalf("VerifySpecWithBinding result = %q, want Unsupported", result)
	}
	if err == nil || !errors.Is(err, ErrUnsupported) {
		t.Fatalf("VerifySpecWithBinding error = %v, want an error wrapping ErrUnsupported", err)
	}
	if !reflect.DeepEqual(evidence, appEntrypointEvidence{}) {
		t.Fatalf("VerifySpecWithBinding returned evidence with rejection: %+v", evidence)
	}
}

func appNegativeReachedMissingLean(err error) bool {
	if err == nil {
		return false
	}
	message := strings.ToLower(err.Error())
	return strings.Contains(message, "executable file not found in $path") ||
		strings.Contains(message, "executable \"lean\" was not found")
}

func TestAppBindingRejectsIdentityAndSourceHashTampering(t *testing.T) {
	valid := appNegativeValidBinding(t)
	_, fallbackMarkers := restartCapF1PrepareToolEnvironment(t)

	t.Run("valid binding reaches pinned tool lookup", func(t *testing.T) {
		result, evidence, err := VerifySpecWithBinding(t, backoff.BackoffReady, valid)
		appNegativeRequireUnsupported(t, result, evidence, err)
		if !appNegativeReachedMissingLean(err) {
			t.Fatalf("valid app binding error = %v, want missing pinned Lean lookup", err)
		}
	})

	tamperedSource := appNegativeReplaceOnce(t, valid.SpecFile, "then false else true", "then true else false")
	tests := []struct {
		name   string
		mutate func(*SpecBinding)
		want   string
	}{
		{
			name: "relabeled wrong spec ID",
			mutate: func(binding *SpecBinding) {
				binding.ID = "GOTT-BACKOFF-READY-WRONG"
			},
			want: "spec",
		},
		{
			name: "reserved wrong spec ID",
			mutate: func(binding *SpecBinding) {
				binding.ID = GOTTRestartCapReachedSpecID
			},
			want: "spec",
		},
		{
			name: "missing spec ID",
			mutate: func(binding *SpecBinding) {
				binding.ID = ""
			},
			want: "spec",
		},
		{
			name: "wrong hash",
			mutate: func(binding *SpecBinding) {
				binding.SpecSHA256 = strings.Repeat("0", 64)
			},
			want: "sha256",
		},
		{
			name: "missing hash",
			mutate: func(binding *SpecBinding) {
				binding.SpecSHA256 = ""
			},
			want: "sha256",
		},
		{
			name: "malformed hash",
			mutate: func(binding *SpecBinding) {
				binding.SpecSHA256 = "not-a-sha256"
			},
			want: "sha256",
		},
		{
			name: "source changed without hash update",
			mutate: func(binding *SpecBinding) {
				binding.SpecFile = tamperedSource
			},
			want: "sha256",
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			binding := valid
			test.mutate(&binding)
			result, evidence, err := VerifySpecWithBinding(t, backoff.BackoffReady, binding)
			appNegativeRequireUnsupported(t, result, evidence, err)
			if !strings.Contains(strings.ToLower(err.Error()), test.want) {
				t.Fatalf("error = %q, want substring %q", err, test.want)
			}
			if appNegativeReachedMissingLean(err) {
				t.Fatalf("tampered binding reached pinned Lean lookup: %v", err)
			}
		})
	}
	restartCapF1RequireNoFallback(t, fallbackMarkers)
}

func TestAppBindingRejectsGoSourceTampering(t *testing.T) {
	binding := appNegativeValidBinding(t)
	sentinel := errors.New("injected app source read failure")
	tests := []struct {
		name     string
		readFile func(string) ([]byte, error)
		want     string
		cause    error
	}{
		{
			name: "wrong Go source after extraction",
			readFile: func(string) ([]byte, error) {
				return []byte("package backoff\n// wrong source after extraction\n"), nil
			},
			want: "hash differs from resolved extraction",
		},
		{
			name: "Go source read failure",
			readFile: func(string) ([]byte, error) {
				return nil, sentinel
			},
			want:  "re-read resolved source",
			cause: sentinel,
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			resolved, err := bindAppEntrypointWithOperations(backoff.BackoffReady, binding, appOwnedBindingOperations{
				intSize:  64,
				resolve:  ResolveFunction,
				readFile: test.readFile,
			})
			if err == nil {
				t.Fatalf("bindAppEntrypointWithOperations accepted tampered source as %+v", resolved)
			}
			if resolved != nil {
				t.Fatalf("binding returned with source rejection: %+v", resolved)
			}
			if !errors.Is(err, ErrUnsupported) {
				t.Fatalf("source rejection error = %v, want ErrUnsupported", err)
			}
			if !strings.Contains(err.Error(), test.want) {
				t.Fatalf("source rejection error = %q, want substring %q", err, test.want)
			}
			if test.cause != nil && !errors.Is(err, test.cause) {
				t.Fatalf("source rejection error = %v, want cause %v", err, test.cause)
			}
		})
	}
}

func TestAppBindingRejectsInvalidDeclarationsDomainAndProof(t *testing.T) {
	valid := appNegativeValidBinding(t)
	spec := valid.SpecFile
	_, fallbackMarkers := restartCapF1PrepareToolEnvironment(t)

	t.Run("valid binding reaches pinned tool lookup", func(t *testing.T) {
		result, evidence, err := VerifySpecWithBinding(t, backoff.BackoffReady, valid)
		appNegativeRequireUnsupported(t, result, evidence, err)
		if !appNegativeReachedMissingLean(err) {
			t.Fatalf("valid app binding error = %v, want missing pinned Lean lookup", err)
		}
	})

	specification := "def GoTT.Backoff.Specification (attempts : Int) : Bool :=\n  if attempts < (5 : Int) then false else true\n\n"
	lowerBound := "    (_lowerBound : -(9223372036854775808 : Int) ≤ attempts)\n"
	upperBound := "    (_upperBound : attempts ≤ 9223372036854775807)"
	theoremMarker := "theorem GoTT.Backoff.BackoffReadyMatchesSpecification"
	theoremIndex := strings.Index(spec, theoremMarker)
	if theoremIndex < 0 || strings.Count(spec, theoremMarker) != 1 {
		t.Fatalf("app proof theorem marker occurs %d times, want exactly one", strings.Count(spec, theoremMarker))
	}

	tests := []struct {
		name string
		spec string
	}{
		{
			name: "missing specification declaration",
			spec: appNegativeReplaceOnce(t, spec, specification, ""),
		},
		{
			name: "missing proof declaration",
			spec: spec[:theoremIndex],
		},
		{
			name: "missing lower Int64 bound",
			spec: appNegativeReplaceOnce(t, spec, lowerBound, ""),
		},
		{
			name: "missing upper Int64 bound",
			spec: appNegativeReplaceOnce(t, spec, upperBound, ""),
		},
		{
			name: "unbounded claim",
			spec: appNegativeReplaceOnce(t, appNegativeReplaceOnce(t, spec, lowerBound, ""), upperBound, ""),
		},
		{
			name: "wrong header domain width",
			spec: appNegativeReplaceOnce(t, spec,
				"`[-9223372036854775808, 9223372036854775807]`.",
				"`[-2147483648, 2147483647]`."),
		},
		{
			name: "unsigned domain declaration",
			spec: appNegativeReplaceOnce(t, spec,
				"Exact bounded signed int64 entrypoint",
				"Exact bounded unsigned int64 entrypoint"),
		},
		{
			name: "wrong theorem domain width",
			spec: appNegativeReplaceOnce(t, spec,
				"-(9223372036854775808 : Int) ≤ attempts",
				"-(2147483648 : Int) ≤ attempts"),
		},
		{
			name: "wrong lower domain",
			spec: appNegativeReplaceOnce(t, spec, lowerBound, "    (_lowerBound : (0 : Int) ≤ attempts)\n"),
		},
		{
			name: "wrong upper domain",
			spec: appNegativeReplaceOnce(t, spec, upperBound, "    (_upperBound : attempts ≤ (0 : Int))"),
		},
		{
			name: "synthetic True theorem",
			spec: appNegativeReplaceTheorem(t, spec, "True", "  trivial"),
		},
		{
			name: "self rooted implementation theorem",
			spec: appNegativeReplaceTheorem(t, spec,
				"GoTT.Backoff.Implementation attempts = GoTT.Backoff.Implementation attempts",
				"  rfl"),
		},
		{
			name: "placeholder proof",
			spec: appNegativeReplaceTheorem(t, spec,
				"GoTT.Backoff.Implementation attempts = GoTT.Backoff.Specification attempts",
				"  sorry"),
		},
		{
			name: "weaker expected result",
			spec: appNegativeReplaceTheorem(t, spec,
				"GoTT.Backoff.Implementation attempts = GoTT.Backoff.Specification 0",
				"  sorry"),
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if test.spec == spec {
				t.Fatal("negative specification fixture did not change the reviewed source")
			}
			result, evidence, err := VerifySpecWithBinding(t, backoff.BackoffReady, appNegativeBindingForSpec(test.spec))
			appNegativeRequireUnsupported(t, result, evidence, err)
			if appNegativeReachedMissingLean(err) {
				t.Fatalf("invalid app specification reached pinned Lean lookup instead of semantic rejection: %v", err)
			}
		})
	}
	restartCapF1RequireNoFallback(t, fallbackMarkers)
}
