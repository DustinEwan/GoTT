//go:build leanbridge && linux

package backoff

import (
	"strconv"
	"testing"

	"github.com/DustinEwan/GoTT/leanbridge"
)

func TestBackoffReadySpec(t *testing.T) {
	if strconv.IntSize != 64 {
		t.Fatalf("BackoffReady verification requires a signed 64-bit Go int; strconv.IntSize = %d", strconv.IntSize)
	}

	// SpecFile carries the exact embedded source text, and SpecSHA256 pins the
	// SHA-256 of those same bytes. No path, registry, or caller proof is used.
	result, err := leanbridge.VerifySpec(t, BackoffReady, leanbridge.SpecBinding{
		ID:         BackoffReadySpecID,
		SpecFile:   string(backoffReadySpec),
		SpecSHA256: backoffReadySpecSHA256,
	})
	if err != nil {
		t.Fatalf("VerifySpec(BackoffReady) returned %q with error: %v", result, err)
	}
	if result != leanbridge.LeanImplementationLevel {
		t.Fatalf("VerifySpec(BackoffReady) result = %q, want exactly %q", result, leanbridge.LeanImplementationLevel)
	}
	t.Logf("BackoffReady verification result: %s", result)
}
