//go:build linux

package leanbridge

// Negative app-entrypoint fixtures. These tests never turn a test helper into
// a production verification example and never install an alternate backend.

import (
	"context"
	"errors"
	"os"
	"strings"
	"syscall"
	"testing"

	"github.com/DustinEwan/GoTT/examples/selfcontained/backoff"
)

// BackoffReady is a test-only fixture with the same reviewed declaration
// identity as the app spec but an unsupported OpLt body. It exists only so the
// app lowering path can reject the shape rather than rejecting a name mismatch.
func BackoffReady(value int) bool { return value < 5 }

// appFailureUnsupportedTwoParameters and appFailureUnsupportedResult exercise
// the resolver boundary for signatures outside the sole supported shape.
func appFailureUnsupportedTwoParameters(left, right int) bool { return left >= right }
func appFailureUnsupportedResult(value int) int               { return value }

// appFailureInstallRunnerFixture reuses the reviewed fake Lean CLI mechanics,
// installs them behind the legacy-fallback traps, and optionally alters only
// the fake audit branch. It never supplies a verification result or proof.
func appFailureInstallRunnerFixture(t *testing.T, report, auditBody string) (*restartCapRunnerTestFixture, []string) {
	t.Helper()
	bin, fallbackMarkers := restartCapF1PrepareToolEnvironment(t)
	fixture := restartCapRunnerTestFixtureForTest(t, report, "")
	script, err := os.ReadFile(fixture.leanPath)
	if err != nil {
		t.Fatalf("read fake Lean fixture: %v", err)
	}
	if auditBody != "" {
		const auditBranch = "  printf '%s' \"$FAKE_REPORT\"\n  exit 0"
		replacement := "  printf '%s' \"$FAKE_REPORT\"\n" + auditBody + "\n  exit 0"
		updated := strings.Replace(string(script), auditBranch, replacement, 1)
		if updated == string(script) {
			t.Fatal("fake Lean audit branch marker was not found")
		}
		script = []byte(updated)
	}
	if err := os.WriteFile(bin+"/lean", script, 0o700); err != nil {
		t.Fatalf("install fake Lean fixture: %v", err)
	}
	for _, entry := range fixture.env {
		name, value, ok := strings.Cut(entry, "=")
		if !ok {
			t.Fatalf("malformed fake Lean environment entry %q", entry)
		}
		if name != "PATH" {
			t.Setenv(name, value)
		}
	}
	t.Setenv("PATH", bin+":/usr/bin:/bin")
	return fixture, fallbackMarkers
}

func TestAppFailureSyntheticBackendResultGate(t *testing.T) {
	sentinel := errors.New("injected app backend failure")
	tests := []struct {
		name       string
		result     VerificationResult
		evidence   appEntrypointEvidence
		backendErr error
		wantCause  error
	}{
		{name: "structural only", result: StructuralOnly, evidence: appEntrypointEvidence{AuditStdout: []byte("synthetic")}},
		{name: "differential", result: Differential, evidence: appEntrypointEvidence{AuditStdout: []byte("synthetic")}},
		{name: "model level", result: ModelLevel, evidence: appEntrypointEvidence{AuditStdout: []byte("synthetic")}},
		{name: "unsupported", result: Unsupported, evidence: appEntrypointEvidence{AuditStdout: []byte("synthetic")}},
		{name: "unknown result", result: VerificationResult("not-a-verification-result"), evidence: appEntrypointEvidence{AuditStdout: []byte("synthetic")}},
		{name: "backend error with success result", result: LeanImplementationLevel, evidence: appEntrypointEvidence{AuditStdout: []byte("synthetic")}, backendErr: sentinel, wantCause: sentinel},
		{name: "success result without evidence", result: LeanImplementationLevel},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			previous := appSpecVerificationBackend
			defer func() { appSpecVerificationBackend = previous }()
			calls := 0
			appSpecVerificationBackend = func(ctx context.Context, fn any, binding SpecBinding) (VerificationResult, appEntrypointEvidence, error) {
				calls++
				if ctx == nil || fn == nil || binding.ID != backoff.BackoffReadySpecID {
					t.Errorf("backend received incomplete app request: ctx=%v fn=%v binding=%+v", ctx, fn, binding)
				}
				return test.result, test.evidence, test.backendErr
			}
			result, evidence, err := VerifySpecWithBinding(t, backoff.BackoffReady, appNegativeValidBinding(t))
			appNegativeRequireUnsupported(t, result, evidence, err)
			if test.wantCause != nil && !errors.Is(err, test.wantCause) {
				t.Fatalf("backend error = %v, want cause %v", err, test.wantCause)
			}
			if calls != 1 {
				t.Fatalf("app backend calls = %d, want exactly one", calls)
			}
		})
	}
}

func TestAppFailurePinnedToolFailures(t *testing.T) {
	t.Run("missing Lean tool", func(t *testing.T) {
		binding := appNegativeValidBinding(t)
		_, fallbackMarkers := restartCapF1PrepareToolEnvironment(t)
		result, evidence, err := VerifySpecWithBinding(t, backoff.BackoffReady, binding)
		appNegativeRequireUnsupported(t, result, evidence, err)
		if !appNegativeReachedMissingLean(err) {
			t.Fatalf("missing-tool error = %v, want pinned Lean lookup failure", err)
		}
		restartCapF1RequireNoFallback(t, fallbackMarkers)
	})

	t.Run("wrong pinned Lean version", func(t *testing.T) {
		binding := appNegativeValidBinding(t)
		bin, fallbackMarkers := restartCapF1PrepareToolEnvironment(t)
		marker := bin + "/lean.invoked"
		wrongVersion := strings.Replace(strings.TrimSpace(restartCapRunnerTestVersion), "4.37.0", "4.37.1", 1)
		restartCapF1WriteFailingLean(t, bin, wrongVersion, marker, "")
		result, evidence, err := VerifySpecWithBinding(t, backoff.BackoffReady, binding)
		appNegativeRequireUnsupported(t, result, evidence, err)
		if !strings.Contains(err.Error(), "version probe") {
			t.Fatalf("wrong-version error = %q, want version probe failure", err)
		}
		restartCapF1RequireLeanInvocation(t, marker, "version")
		restartCapF1RequireNoFallback(t, fallbackMarkers)
	})
}

func TestAppFailureRunnerProcessFailures(t *testing.T) {
	t.Run("compile invocation failure", func(t *testing.T) {
		binding := appNegativeValidBinding(t)
		bin, fallbackMarkers := restartCapF1PrepareToolEnvironment(t)
		restartCapF1WriteFailingLean(t, bin, strings.TrimSpace(restartCapRunnerTestVersion), bin+"/lean.invoked", "")
		result, evidence, err := VerifySpecWithBinding(t, backoff.BackoffReady, binding)
		appNegativeRequireUnsupported(t, result, evidence, err)
		if !strings.Contains(err.Error(), "run pinned Lean entrypoint audit") {
			t.Fatalf("compile-failure error = %q, want pinned audit wrapper", err)
		}
		restartCapF1RequireNoFallback(t, fallbackMarkers)
	})

	t.Run("compiled artifact is a symlink", func(t *testing.T) {
		binding := appNegativeValidBinding(t)
		bin, fallbackMarkers := restartCapF1PrepareToolEnvironment(t)
		restartCapF1WriteFailingLean(t, bin, strings.TrimSpace(restartCapRunnerTestVersion), bin+"/lean.invoked",
			"  /bin/ln -s app-failure-must-not-follow \"$output\" || exit 92")
		result, evidence, err := VerifySpecWithBinding(t, backoff.BackoffReady, binding)
		appNegativeRequireUnsupported(t, result, evidence, err)
		if !strings.Contains(err.Error(), "open compiled Lean artifact without following links") {
			t.Fatalf("artifact-I/O error = %q, want no-follow open failure", err)
		}
		if !errors.Is(err, syscall.ELOOP) {
			t.Fatalf("artifact-I/O error = %v, want ELOOP", err)
		}
		restartCapF1RequireNoFallback(t, fallbackMarkers)
	})

	validReport := appAxiomTestReport(map[string][]string{})
	tests := []struct {
		name      string
		auditBody string
		want      string
	}{
		{name: "audit invocation failure", auditBody: "  exit 95", want: "run pinned Lean entrypoint audit"},
		{name: "audit stderr", auditBody: "  printf '%s\\n' 'unexpected audit diagnostic' >&2", want: "emitted stderr"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			binding := appNegativeValidBinding(t)
			fixture, fallbackMarkers := appFailureInstallRunnerFixture(t, validReport, test.auditBody)
			result, evidence, err := VerifySpecWithBinding(t, backoff.BackoffReady, binding)
			appNegativeRequireUnsupported(t, result, evidence, err)
			if !strings.Contains(err.Error(), test.want) {
				t.Fatalf("audit failure error = %q, want substring %q", err, test.want)
			}
			captured, readErr := os.ReadFile(fixture.auditCapture)
			if readErr != nil || !strings.Contains(string(captured), "GoTT.Backoff.Implementation") {
				t.Fatalf("fake Lean audit input = %q, error = %v; want actual app implementation", captured, readErr)
			}
			restartCapF1RequireNoFallback(t, fallbackMarkers)
		})
	}
}

func TestAppFailureUnsupportedShapes(t *testing.T) {
	binding := appNegativeValidBinding(t)
	_, fallbackMarkers := restartCapF1PrepareToolEnvironment(t)
	tests := []struct {
		name string
		fn   any
		want string
	}{
		{
			name: "unsupported OpLt body",
			fn:   BackoffReady,
			want: "geq",
		},
		{
			name: "two parameters",
			fn:   appFailureUnsupportedTwoParameters,
			want: "func(int) bool",
		},
		{
			name: "non-Bool result",
			fn:   appFailureUnsupportedResult,
			want: "func(int) bool",
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			result, evidence, err := VerifySpecWithBinding(t, test.fn, binding)
			appNegativeRequireUnsupported(t, result, evidence, err)
			if !strings.Contains(strings.ToLower(err.Error()), test.want) {
				t.Fatalf("unsupported-shape error = %q, want substring %q", err, test.want)
			}
			if appNegativeReachedMissingLean(err) {
				t.Fatalf("unsupported shape reached pinned Lean lookup: %v", err)
			}
		})
	}
	restartCapF1RequireNoFallback(t, fallbackMarkers)
}
