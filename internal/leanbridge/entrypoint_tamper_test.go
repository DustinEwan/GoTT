//go:build linux

package leanbridge

// This file contains injected negative mechanics fixtures for the real B1 -> E1
// -> backend path. Tampered Lean text is never a positive proof artifact and is
// never intentionally sent to Lean. The existing synthetic public-result gate
// coverage is TestVerifySpecSyntheticFixedIDDispatchAndResultGate in verify_test.go;
// it is intentionally not duplicated here.

import (
	"bytes"
	"context"
	"crypto/sha256"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/DustinEwan/GoTT/examples/selfcontained/restartcap"
	"github.com/DustinEwan/GoTT/internal/ir"
)

func restartCapT1RequireUnsupported(t *testing.T, err error, want string) {
	t.Helper()
	if err == nil {
		t.Fatal("error = nil, want rejection")
	}
	if !errors.Is(err, ErrUnsupported) {
		t.Fatalf("error = %v, want ErrUnsupported", err)
	}
	if want != "" && !strings.Contains(err.Error(), want) {
		t.Fatalf("error = %q, want substring %q", err, want)
	}
}

// restartCapT1ForbidRun makes an accidental backend execution visible. The
// injected runner is a negative-test probe, not a source of proof evidence.
func restartCapT1ForbidRun(fixture *restartCapRunnerTestFixture, calls *int) {
	fixture.operations.run = func(context.Context, *manifestLockedTools, string, []byte, []string, time.Duration) (pinnedLeanResult, error) {
		(*calls)++
		return pinnedLeanResult{}, errors.New("injected negative runner must not be called")
	}
}

// restartCapT1TamperReader injects bytes at one authenticated read. It leaves
// the real binding and E1 session in place so rejection exercises the backend's
// reviewed-byte authentication rather than a synthetic request parser.
func restartCapT1TamperReader(fixture *restartCapRunnerTestFixture, binding *restartCapEntrypointBinding, source bool, artifact string, data []byte) {
	original := fixture.operations.readFile
	fixture.operations.readFile = func(path string) ([]byte, error) {
		if source && path == binding.SourcePath || artifact != "" && filepath.Base(path) == artifact {
			return append([]byte(nil), data...), nil
		}
		return original(path)
	}
}

func restartCapT1ReplaceOnce(t *testing.T, spec []byte, oldText, newText string) []byte {
	t.Helper()
	old := []byte(oldText)
	if bytes.Count(spec, old) != 1 {
		t.Fatalf("negative fixture marker %q occurs %d times, want exactly one", oldText, bytes.Count(spec, old))
	}
	return bytes.Replace(spec, old, []byte(newText), 1)
}

func restartCapT1RemoveBound(t *testing.T, spec []byte, bound string) []byte {
	t.Helper()
	declarations := map[string]string{
		"_lowerBound": "(_lowerBound : -(9223372036854775808 : Int) ≤ restarts)",
		"_upperBound": "(_upperBound : restarts ≤ 9223372036854775807)",
	}
	declaration, ok := declarations[bound]
	if !ok {
		t.Fatalf("unknown bound %q", bound)
	}
	return restartCapT1ReplaceOnce(t, spec, declaration, "")
}

// restartCapT1SpecWithProof replaces the reviewed proof with an injected
// negative fixture. It deliberately does not compile or claim the fixture.
func restartCapT1SpecWithProof(t *testing.T, spec []byte, proof string) []byte {
	t.Helper()
	marker := []byte(":= by")
	if bytes.Count(spec, marker) != 1 {
		t.Fatalf("proof marker occurs %d times, want exactly one", bytes.Count(spec, marker))
	}
	index := bytes.Index(spec, marker)
	out := append([]byte(nil), spec[:index+len(marker)]...)
	out = append(out, '\n')
	out = append(out, []byte("  "+proof+"\n")...)
	return out
}

// restartCapT1SpecWithTheorem substitutes a complete injected negative theorem;
// it is not a positive specification or proof construction.
func restartCapT1SpecWithTheorem(t *testing.T, spec []byte, theorem string) []byte {
	t.Helper()
	marker := []byte("theorem GoTT.RestartCap.RestartCapReachedMatchesSpecification")
	if bytes.Count(spec, marker) != 1 {
		t.Fatalf("theorem marker occurs %d times, want exactly one", bytes.Count(spec, marker))
	}
	index := bytes.Index(spec, marker)
	out := append([]byte(nil), spec[:index]...)
	out = append(out, []byte(theorem)...)
	return out
}

func TestRestartCapT1ReviewedSpecContainsBothInt64Bounds(t *testing.T) {
	specOnDisk, err := os.ReadFile(filepath.Join("gottspec", "restartcap.lean"))
	if err != nil {
		t.Fatalf("read reviewed spec: %v", err)
	}
	if !bytes.Equal(specOnDisk, restartCapEmbeddedSpec) {
		t.Fatal("reviewed on-disk spec differs from the embedded binding spec")
	}
	for _, declaration := range []string{
		"(_lowerBound : -(9223372036854775808 : Int) ≤ restarts)",
		"(_upperBound : restarts ≤ 9223372036854775807)",
	} {
		if !bytes.Contains(specOnDisk, []byte(declaration)) {
			t.Errorf("reviewed spec is missing %q", declaration)
		}
	}
	if !bytes.Contains(specOnDisk, []byte("by_cases h : restarts < 3")) {
		t.Error("reviewed spec lacks the approved by_cases proof split")
	}
}

func TestRestartCapT1MissingBoundsRejectedByBindingHash(t *testing.T) {
	for _, bound := range []string{"_lowerBound", "_upperBound"} {
		t.Run(bound, func(t *testing.T) {
			tampered := restartCapT1RemoveBound(t, restartCapEmbeddedSpec, bound)
			if bytes.Equal(tampered, restartCapEmbeddedSpec) || bytes.Contains(tampered, []byte(bound)) {
				t.Fatal("injected missing-bound fixture did not remove the requested bound")
			}
			operations := restartCapBindingOperationsForTest()
			operations.spec = tampered
			resolveCalled := false
			operations.resolve = func(any) (*ResolvedFunction, error) {
				resolveCalled = true
				return nil, errors.New("resolver must not run after spec hash rejection")
			}
			binding, err := bindRestartCapEntrypointWithOperations(restartcap.RestartCapReached, GOTTRestartCapReachedSpecID, operations)
			restartCapT1RequireUnsupported(t, err, "specification hash")
			if binding != nil {
				t.Fatalf("binding = %#v with error %v, want nil", binding, err)
			}
			if resolveCalled {
				t.Fatal("resolver ran before the tampered specification was rejected")
			}
		})
	}
}

func TestRestartCapT1BackendAuthenticationReachesRunProbe(t *testing.T) {
	// This is a failure-path mechanics control only. It proves that an unmodified
	// real B1/E1 session reaches the injected run operation; it is not proof
	// evidence and does not invoke the fake Lean executable.
	binding, session := restartCapRunnerTestSession(t)
	fixture := restartCapRunnerTestFixtureForTest(t, restartCapRunnerTestReport(nil), "")
	sentinel := errors.New("injected run probe")
	runCalls := 0
	fixture.operations.run = func(context.Context, *manifestLockedTools, string, []byte, []string, time.Duration) (pinnedLeanResult, error) {
		runCalls++
		return pinnedLeanResult{}, sentinel
	}
	_, err := runRestartCapEntrypointBackendWithOperations(context.Background(), binding, session, fixture.operations)
	restartCapT1RequireUnsupported(t, err, "run pinned Lean")
	if !errors.Is(err, sentinel) {
		t.Fatalf("error = %v, want injected run sentinel", err)
	}
	if runCalls != 1 {
		t.Fatalf("run calls = %d, want 1", runCalls)
	}
}

func TestRestartCapT1BackendRejectsTamperAndWeakEvidence(t *testing.T) {
	expectedResult := restartCapT1ReplaceOnce(t, restartCapEmbeddedSpec,
		"GoTT.RestartCap.Implementation restarts = GoTT.RestartCap.Specification restarts := by",
		"GoTT.RestartCap.Implementation restarts = GoTT.RestartCap.Specification 0 := by")
	proofTamper := restartCapT1SpecWithProof(t, restartCapEmbeddedSpec, "rfl")
	syntheticTrue := restartCapT1SpecWithTheorem(t, restartCapEmbeddedSpec,
		"theorem GoTT.RestartCap.RestartCapReachedMatchesSpecification : True := by trivial\n")
	selfRooted := restartCapT1ReplaceOnce(t, restartCapEmbeddedSpec,
		"GoTT.RestartCap.Implementation restarts = GoTT.RestartCap.Specification restarts := by",
		"GoTT.RestartCap.Implementation restarts = GoTT.RestartCap.Implementation restarts := by")
	selfRooted = restartCapT1SpecWithProof(t, selfRooted, "rfl")
	missingLower := restartCapT1RemoveBound(t, restartCapEmbeddedSpec, "_lowerBound")
	missingUpper := restartCapT1RemoveBound(t, restartCapEmbeddedSpec, "_upperBound")
	unbounded := restartCapT1RemoveBound(t, missingLower, "_upperBound")

	tests := []struct {
		name          string
		mutateBinding func(*restartCapEntrypointBinding)
		source        bool
		artifact      string
		data          []byte
		want          string
	}{
		{name: "source", source: true, data: []byte("injected source tamper\n"), want: "resolved Go source changed after binding"},
		{name: "identity", mutateBinding: func(binding *restartCapEntrypointBinding) {
			binding.Function.IR.Name = "TamperedRestartCapReached"
		}, want: "revalidate resolved function"},
		{name: "implementation", artifact: restartCapManifestImplFilename, data: []byte("injected implementation tamper\n"), want: "Implementation.lean bytes or hash differ"},
		{name: "specification", artifact: restartCapManifestSpecFilename, data: restartCapT1ReplaceOnce(t, restartCapEmbeddedSpec, "then false else true", "then true else false"), want: "Specification.lean bytes or hash differ"},
		{name: "expected result", artifact: restartCapManifestSpecFilename, data: expectedResult, want: "Specification.lean bytes or hash differ"},
		{name: "proof", artifact: restartCapManifestSpecFilename, data: proofTamper, want: "Specification.lean bytes or hash differ"},
		{name: "synthetic True", artifact: restartCapManifestSpecFilename, data: syntheticTrue, want: "Specification.lean bytes or hash differ"},
		{name: "self rooted ProofRefl over implementation", artifact: restartCapManifestSpecFilename, data: selfRooted, want: "Specification.lean bytes or hash differ"},
		{name: "missing lower Int64 bound", artifact: restartCapManifestSpecFilename, data: missingLower, want: "Specification.lean bytes or hash differ"},
		{name: "missing upper Int64 bound", artifact: restartCapManifestSpecFilename, data: missingUpper, want: "Specification.lean bytes or hash differ"},
		{name: "unbounded claim", artifact: restartCapManifestSpecFilename, data: unbounded, want: "Specification.lean bytes or hash differ"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			binding, session := restartCapRunnerTestSession(t)
			if test.mutateBinding != nil {
				test.mutateBinding(binding)
			}
			fixture := restartCapRunnerTestFixtureForTest(t, restartCapRunnerTestReport(nil), "")
			if test.source || test.artifact != "" {
				restartCapT1TamperReader(fixture, binding, test.source, test.artifact, test.data)
			}
			runCalls := 0
			restartCapT1ForbidRun(fixture, &runCalls)
			_, err := runRestartCapEntrypointBackendWithOperations(context.Background(), binding, session, fixture.operations)
			restartCapT1RequireUnsupported(t, err, test.want)
			if runCalls != 0 {
				t.Fatalf("Lean/run operation called %d times after tamper; want 0", runCalls)
			}
		})
	}
}

func TestRestartCapT1PreGenerationHashLaunderingFails(t *testing.T) {
	t.Run("specification", func(t *testing.T) {
		binding := restartCapManifestTestBinding(t)
		tampered := restartCapT1RemoveBound(t, restartCapEmbeddedSpec, "_lowerBound")
		binding.SpecBytes = append([]byte(nil), tampered...)
		// Recomputing the binding's own hash must not launder the reviewed anchor.
		binding.SpecSHA256 = sha256.Sum256(tampered)
		operations := restartCapManifestOperationsForGeneration()
		exportCalled := false
		originalExport := operations.export
		operations.export = func(function *ir.Function, declaration string) ([]byte, error) {
			exportCalled = true
			return originalExport(function, declaration)
		}
		session, err := newRestartCapManifestSessionWithOperations(binding, t.TempDir(), operations)
		if session != nil {
			t.Cleanup(func() { _ = session.Close() })
		}
		restartCapT1RequireUnsupported(t, err, "specification")
		if session != nil {
			t.Fatal("session returned for laundered specification")
		}
		if exportCalled {
			t.Fatal("exporter ran before the specification hash anchor rejected the session")
		}
	})

	t.Run("implementation", func(t *testing.T) {
		binding := restartCapManifestTestBinding(t)
		operations := restartCapManifestOperationsForGeneration()
		// INJECTED NEGATIVE FIXTURE: synthetic True is not proof evidence.
		operations.export = func(*ir.Function, string) ([]byte, error) {
			return []byte("theorem Injected.True : True := by trivial\n"), nil
		}
		session, err := newRestartCapManifestSessionWithOperations(binding, t.TempDir(), operations)
		if session != nil {
			t.Cleanup(func() { _ = session.Close() })
		}
		restartCapT1RequireUnsupported(t, err, "implementation hash")
		if session != nil {
			t.Fatal("session returned for laundered implementation")
		}
	})

	t.Run("source", func(t *testing.T) {
		binding := restartCapManifestTestBinding(t)
		tampered := []byte("injected source laundering\n")
		digest := sha256.Sum256(tampered)
		binding.SourceSHA256 = digest
		binding.Function.IR.Source.SHA256 = digest
		operations := restartCapManifestOperationsForGeneration()
		originalRead := operations.readFile
		operations.readFile = func(path string) ([]byte, error) {
			if path == binding.SourcePath {
				return append([]byte(nil), tampered...), nil
			}
			return originalRead(path)
		}
		exportCalled := false
		originalExport := operations.export
		operations.export = func(function *ir.Function, declaration string) ([]byte, error) {
			exportCalled = true
			return originalExport(function, declaration)
		}
		session, err := newRestartCapManifestSessionWithOperations(binding, t.TempDir(), operations)
		if session != nil {
			t.Cleanup(func() { _ = session.Close() })
		}
		restartCapT1RequireUnsupported(t, err, "source hash")
		if session != nil {
			t.Fatal("session returned for laundered source")
		}
		if exportCalled {
			t.Fatal("exporter ran before the source hash anchor rejected the session")
		}
	})
}

func TestRestartCapT1WrongWidthAndShape(t *testing.T) {
	t.Run("width", func(t *testing.T) {
		operations := restartCapBindingOperationsForTest()
		operations.intSize = 32
		resolveCalled := false
		operations.resolve = func(any) (*ResolvedFunction, error) {
			resolveCalled = true
			return nil, errors.New("resolver must not run for wrong width")
		}
		binding, err := bindRestartCapEntrypointWithOperations(restartcap.RestartCapReached, GOTTRestartCapReachedSpecID, operations)
		restartCapT1RequireUnsupported(t, err, "IntSize")
		if binding != nil || resolveCalled {
			t.Fatalf("width rejection returned binding=%#v resolveCalled=%t", binding, resolveCalled)
		}
	})

	for _, test := range []struct {
		name   string
		mutate func(*restartCapEntrypointBinding)
	}{
		{name: "operand order", mutate: func(binding *restartCapEntrypointBinding) {
			operands := binding.Function.IR.Entry.Instructions[0].Operands
			operands[0], operands[1] = operands[1], operands[0]
		}},
		{name: "wrong return value", mutate: func(binding *restartCapEntrypointBinding) {
			binding.Function.IR.Entry.Instructions[1].Operands[0] = binding.Function.IR.Values[0]
		}},
	} {
		t.Run(test.name, func(t *testing.T) {
			binding, session := restartCapRunnerTestSession(t)
			test.mutate(binding)
			fixture := restartCapRunnerTestFixtureForTest(t, restartCapRunnerTestReport(nil), "")
			runCalls := 0
			restartCapT1ForbidRun(fixture, &runCalls)
			_, err := runRestartCapEntrypointBackendWithOperations(context.Background(), binding, session, fixture.operations)
			restartCapT1RequireUnsupported(t, err, "canonical IR")
			if runCalls != 0 {
				t.Fatalf("Lean/run operation called %d times for wrong shape; want 0", runCalls)
			}
		})
	}
}

func restartCapT1ObservePublicBackend(t *testing.T, mutations ...func(specVerificationRequest)) *int {
	t.Helper()
	previous := verifySpecBackend
	runCalls := 0
	verifySpecBackend = specVerificationBackendFunc(func(ctx context.Context, request specVerificationRequest) (VerificationResult, error) {
		if request.goTT == nil {
			return Unsupported, errors.New("public observer missing GoTT request")
		}
		fixture := restartCapRunnerTestFixtureForTest(t, "", "")
		restartCapT1ForbidRun(fixture, &runCalls)
		if len(mutations) > 0 && request.goTT.binding != nil {
			originalDomain := request.goTT.binding.Int64Domain
			defer func() { request.goTT.binding.Int64Domain = originalDomain }()
		}
		for _, mutate := range mutations {
			if mutate != nil {
				mutate(request)
			}
		}
		_, err := runRestartCapEntrypointBackendWithOperations(ctx, request.goTT.binding, request.goTT.session, fixture.operations)
		return Unsupported, err
	})
	t.Cleanup(func() { verifySpecBackend = previous })
	return &runCalls
}

func TestRestartCapT1PublicWrongFunctionRejected(t *testing.T) {
	runCalls := restartCapT1ObservePublicBackend(t)
	result, err := VerifySpec(t, func(int) bool { return false }, GOTTRestartCapReachedSpecID)
	if result != Unsupported {
		t.Fatalf("VerifySpec result = %q, want Unsupported", result)
	}
	restartCapT1RequireUnsupported(t, err, "bind fixed RestartCap entrypoint")
	if *runCalls != 0 {
		t.Fatalf("sentinel run calls = %d, want 0", *runCalls)
	}
}

func TestRestartCapT1PublicEmbeddedSpecTamperRejected(t *testing.T) {
	runCalls := restartCapT1ObservePublicBackend(t)
	original := restartCapEmbeddedSpec
	t.Cleanup(func() { restartCapEmbeddedSpec = original })
	restartCapEmbeddedSpec = restartCapT1RemoveBound(t, original, "_lowerBound")

	result, err := VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
	if result != Unsupported {
		t.Fatalf("VerifySpec result = %q, want Unsupported", result)
	}
	restartCapT1RequireUnsupported(t, err, "specification hash")
	if *runCalls != 0 {
		t.Fatalf("sentinel run calls = %d, want 0", *runCalls)
	}
}

func TestRestartCapT1OutOfDomainMetadataRejected(t *testing.T) {
	tests := []struct {
		name   string
		mutate func(*restartCapInt64Domain)
	}{
		{name: "lower domain changed", mutate: func(domain *restartCapInt64Domain) { domain.Min = 0 }},
		{name: "upper domain changed", mutate: func(domain *restartCapInt64Domain) { domain.Max = 0 }},
		{name: "unsigned domain", mutate: func(domain *restartCapInt64Domain) { domain.Signed = false }},
		{name: "unbounded domain", mutate: func(domain *restartCapInt64Domain) {
			domain.Width = 0
			domain.Min = 0
			domain.Max = 0
		}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			binding, session := restartCapRunnerTestSession(t)
			test.mutate(&binding.Int64Domain)
			fixture := restartCapRunnerTestFixtureForTest(t, restartCapRunnerTestReport(nil), "")
			runCalls := 0
			restartCapT1ForbidRun(fixture, &runCalls)
			_, err := runRestartCapEntrypointBackendWithOperations(context.Background(), binding, session, fixture.operations)
			restartCapT1RequireUnsupported(t, err, "signed int64 domain")
			if runCalls != 0 {
				t.Fatalf("Lean/run operation called %d times for out-of-domain claim; want 0", runCalls)
			}
		})
	}
}

func TestRestartCapT1PublicArtifactAndDomainTamperRejected(t *testing.T) {
	tests := []struct {
		name           string
		artifact       string
		mutateArtifact func(*testing.T, []byte) []byte
		mutateDomain   func(*restartCapInt64Domain)
		want           string
	}{
		{name: "source", artifact: "Source.go", mutateArtifact: func(_ *testing.T, data []byte) []byte {
			return append(data, "\n// public artifact tamper\n"...)
		}, want: "Source.go bytes or hash differ from the reviewed artifact"},
		{name: "implementation", artifact: "Implementation.lean", mutateArtifact: func(_ *testing.T, data []byte) []byte {
			return append(data, "\n-- public artifact tamper\n"...)
		}, want: "Implementation.lean bytes or hash differ"},
		{name: "specification", artifact: "Specification.lean", mutateArtifact: func(t *testing.T, data []byte) []byte {
			return restartCapT1RemoveBound(t, data, "_lowerBound")
		}, want: "Specification.lean bytes or hash differ"},
		{name: "expected result", artifact: "Specification.lean", mutateArtifact: func(t *testing.T, data []byte) []byte {
			return restartCapT1ReplaceOnce(t, data,
				"GoTT.RestartCap.Implementation restarts = GoTT.RestartCap.Specification restarts := by",
				"GoTT.RestartCap.Implementation restarts = GoTT.RestartCap.Specification 0 := by")
		}, want: "Specification.lean bytes or hash differ"},
		{name: "proof", artifact: "Specification.lean", mutateArtifact: func(_ *testing.T, data []byte) []byte {
			return append(data, "\n-- public artifact tamper\n"...)
		}, want: "Specification.lean bytes or hash differ"},
		{name: "width", mutateDomain: func(domain *restartCapInt64Domain) { domain.Width = 32 }, want: "signed int64 domain"},
		{name: "out of domain", mutateDomain: func(domain *restartCapInt64Domain) { domain.Min = 0 }, want: "signed int64 domain"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			runCalls := restartCapT1ObservePublicBackend(t, func(request specVerificationRequest) {
				if test.artifact != "" {
					path := filepath.Join(request.goTT.session.dir, test.artifact)
					data, err := os.ReadFile(path)
					if err != nil {
						t.Fatalf("read current public %s: %v", test.artifact, err)
					}
					data = test.mutateArtifact(t, data)
					if err := os.WriteFile(path, data, 0o600); err != nil {
						t.Fatalf("tamper current public %s: %v", test.artifact, err)
					}
				}
				if test.mutateDomain != nil {
					test.mutateDomain(&request.goTT.binding.Int64Domain)
				}
			})
			result, err := VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
			if result != Unsupported {
				t.Fatalf("VerifySpec result = %q, want Unsupported", result)
			}
			restartCapT1RequireUnsupported(t, err, test.want)
			if *runCalls != 0 {
				t.Fatalf("sentinel run calls = %d, want 0", *runCalls)
			}
			if strings.Contains(err.Error(), "injected negative runner must not be called") {
				t.Fatalf("error = %v, want authentication/hash/domain rejection, not sentinel", err)
			}
		})
	}
}
