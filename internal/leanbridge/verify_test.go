// Synthetic fixture — orchestration mechanics only; not production verification
package leanbridge

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/selfcontained/restartcap"
)

func TestVerifySpecSyntheticClaimContract(t *testing.T) {
	tests := []struct {
		name   string
		result VerificationResult
		want   string
	}{
		{name: "unsupported", result: Unsupported, want: "Unsupported"},
		{name: "structural only", result: StructuralOnly, want: "Structural only"},
		{name: "differential", result: Differential, want: "Differential"},
		{name: "model level", result: ModelLevel, want: "Model-level"},
		{name: "Lean implementation level", result: LeanImplementationLevel, want: "Lean implementation-level"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if string(test.result) != test.want {
				t.Fatalf("VerificationResult = %q, want %q", test.result, test.want)
			}
		})
	}
}

// verifySpecPreserveBackend restores the mutable backend hook. These tests are
// deliberately sequential and use only synthetic backend results, never proof.
func verifySpecPreserveBackend(t *testing.T) {
	t.Helper()
	oldBackend := verifySpecBackend
	t.Cleanup(func() { verifySpecBackend = oldBackend })
}

func requireVerifySpecUnsupported(t *testing.T, result VerificationResult, err error, causes ...error) {
	t.Helper()
	if result != Unsupported {
		t.Fatalf("result = %q, want Unsupported", result)
	}
	if !errors.Is(err, ErrUnsupported) {
		t.Fatalf("error = %v, want ErrUnsupported", err)
	}
	for _, cause := range causes {
		if !errors.Is(err, cause) {
			t.Fatalf("error = %v, want cause %v", err, cause)
		}
	}
}

func TestVerifySpecSyntheticFixedIDDispatchAndResultGate(t *testing.T) {
	tests := []struct {
		name   string
		result VerificationResult
	}{
		{name: "Lean implementation level", result: LeanImplementationLevel},
		{name: "structural only", result: StructuralOnly},
		{name: "differential", result: Differential},
		{name: "model level", result: ModelLevel},
		{name: "unsupported", result: Unsupported},
		{name: "invalid", result: VerificationResult("not-a-verification-result")},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			verifySpecPreserveBackend(t)
			backendCalls := 0
			verifySpecBackend = specVerificationBackendFunc(func(ctx context.Context, request specVerificationRequest) (VerificationResult, error) {
				backendCalls++
				if ctx == nil {
					t.Error("backend context is nil; VerifySpec must use t.Context()")
				}
				if request.goTT == nil || request.goTT.binding == nil || request.goTT.session == nil {
					t.Error("backend did not receive the private GoTT binding/session request")
					return Unsupported, errors.New("missing GoTT request")
				}
				if request.Function != request.goTT.binding.Function {
					t.Error("backend function differs from the fixed binding")
				}
				if len(request.ManifestBytes) != 0 || request.Item.ID != "" {
					t.Error("production request unexpectedly contains legacy manifest/spec bytes")
				}
				return test.result, nil
			})

			result, err := VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
			if backendCalls != 1 {
				t.Fatalf("backend calls = %d, want 1", backendCalls)
			}
			if test.result == LeanImplementationLevel {
				if result != LeanImplementationLevel || err != nil {
					t.Fatalf("result/error = %q/%v, want LeanImplementationLevel/nil", result, err)
				}
				return
			}
			requireVerifySpecUnsupported(t, result, err)
			if test.result == VerificationResult("not-a-verification-result") && !strings.Contains(err.Error(), "only Lean implementation-level") {
				t.Fatalf("error = %v, want the public result gate", err)
			}
		})
	}
}

func TestVerifySpecSyntheticUnknownIDFailsBeforeBinding(t *testing.T) {
	verifySpecPreserveBackend(t)
	backendCalls := 0
	verifySpecBackend = specVerificationBackendFunc(func(context.Context, specVerificationRequest) (VerificationResult, error) {
		backendCalls++
		return LeanImplementationLevel, nil
	})
	// A nil function makes any accidental attempt to resolve/bind visible: the
	// unknown ID must be rejected before resolution or backend dispatch.
	result, err := VerifySpec(t, nil, "GOTT-UNKNOWN-SPEC")
	requireVerifySpecUnsupported(t, result, err)
	if !strings.Contains(err.Error(), "does not recognize spec ID") {
		t.Fatalf("error = %v, want unknown-spec rejection", err)
	}
	if backendCalls != 0 {
		t.Fatalf("backend calls = %d, want 0", backendCalls)
	}
}

func TestVerifySpecSyntheticBackendErrorFailsClosed(t *testing.T) {
	verifySpecPreserveBackend(t)
	backendErr := errors.New("injected synthetic backend failure")
	verifySpecBackend = specVerificationBackendFunc(func(context.Context, specVerificationRequest) (VerificationResult, error) {
		return LeanImplementationLevel, backendErr
	})
	result, err := VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
	requireVerifySpecUnsupported(t, result, err, backendErr)
}

func TestVerifySpecSyntheticSessionAndParentCleanup(t *testing.T) {
	verifySpecPreserveBackend(t)
	var (
		session    *restartCapManifestSession
		sessionDir string
		parentDir  string
		closeCalls int
	)
	verifySpecBackend = specVerificationBackendFunc(func(_ context.Context, request specVerificationRequest) (VerificationResult, error) {
		// This is a synthetic orchestration backend. Wrap the real E1 session's
		// removal function only to observe the explicit Close call.
		session = request.goTT.session
		sessionDir = session.dir
		parentDir = filepath.Dir(session.dir)
		session.mu.Lock()
		oldRemoveAll := session.removeAll
		session.removeAll = func(path string) error {
			closeCalls++
			return oldRemoveAll(path)
		}
		session.mu.Unlock()
		return LeanImplementationLevel, nil
	})
	result, err := VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
	if result != LeanImplementationLevel || err != nil {
		t.Fatalf("result/error = %q/%v, want synthetic Lean success", result, err)
	}
	if closeCalls != 1 {
		t.Fatalf("session Close removal calls = %d, want 1", closeCalls)
	}
	if session == nil || !session.closed {
		t.Fatal("E1 session was not explicitly closed before VerifySpec returned")
	}
	for _, path := range []string{sessionDir, parentDir} {
		if _, statErr := os.Stat(path); !os.IsNotExist(statErr) {
			t.Fatalf("temporary path %q remains after VerifySpec: %v", path, statErr)
		}
	}
	if _, err := session.Bytes(); err == nil {
		t.Fatal("closed E1 session remained readable")
	}
}

func TestVerifySpecSyntheticCleanupFailureOverridesSuccess(t *testing.T) {
	verifySpecPreserveBackend(t)
	cleanupErr := errors.New("injected synthetic session cleanup failure")
	verifySpecBackend = specVerificationBackendFunc(func(_ context.Context, request specVerificationRequest) (VerificationResult, error) {
		session := request.goTT.session
		session.mu.Lock()
		session.removeAll = func(string) error { return cleanupErr }
		session.mu.Unlock()
		return LeanImplementationLevel, nil
	})
	result, err := VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
	requireVerifySpecUnsupported(t, result, err, cleanupErr)
	if !strings.Contains(err.Error(), "close ephemeral RestartCap session") {
		t.Fatalf("error = %v, want cleanup stage", err)
	}
}

func TestVerifySpecSyntheticNilTestingT(t *testing.T) {
	result, err := VerifySpec(nil, nil, "")
	requireVerifySpecUnsupported(t, result, err)
}

func TestVerifySpecSyntheticDefaultResolutionFailure(t *testing.T) {
	result, err := VerifySpec(t, nil, GOTTRestartCapReachedSpecID)
	requireVerifySpecUnsupported(t, result, err, ErrFunctionResolution)
}
