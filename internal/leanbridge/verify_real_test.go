//go:build leanbridge

package leanbridge

import (
	"errors"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/micropi/restartcap"
)

// TestVerifySpecRealPinnedEnvironmentFailsClosed is an acceptance test for the
// real pinned path. It never skips: the existing guard turns missing prerequisites
// into failures, and a successful proof result is not expected while schema 1
// domains are unavailable.
func TestVerifySpecRealPinnedEnvironmentFailsClosed(t *testing.T) {
	requireRealManifestGenerationTestSupport(t)

	const specID = "AR-BASELINE-STABLE"
	result, err := VerifySpec(t, restartcap.RestartCapReached, specID)
	if err == nil {
		t.Fatalf("VerifySpec returned %q without an error; real verification must fail closed while domains/backend are unavailable", result)
	}
	if result != Unsupported {
		t.Fatalf("VerifySpec result = %q, want Unsupported", result)
	}
	if !errors.Is(err, ErrUnsupported) {
		t.Fatalf("VerifySpec error = %v, want ErrUnsupported", err)
	}
	for _, want := range []string{
		"load verification-gated manifest",
		specID,
		"missing semantic domain metadata",
	} {
		if !strings.Contains(err.Error(), want) {
			t.Fatalf("VerifySpec error = %q, want it to identify %q through the verification-gated missing-domain path", err, want)
		}
	}
	t.Logf("real pinned VerifySpec failed closed at the required missing-domain path: %v", err)
}
