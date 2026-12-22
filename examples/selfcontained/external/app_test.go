//go:build leanbridge && linux

package external_test

import (
	_ "embed"
	"strconv"
	"testing"

	external "example.com/gott-external"
	"github.com/DustinEwan/GoTT/leanbridge"
)

//go:embed gottspec/external.lean
var externalLeanSpec string

func TestVerifySpecExternalThresholdReached(t *testing.T) {
	if strconv.IntSize != 64 {
		t.Fatalf("external verification requires a signed 64-bit Go int; strconv.IntSize = %d", strconv.IntSize)
	}

	result, err := leanbridge.VerifySpec(t, external.ExternalThresholdReached, leanbridge.SpecBinding{
		ID:         "GOTT-EXTERNAL-THRESHOLD-REACHED-001",
		SpecFile:   externalLeanSpec,
		SpecSHA256: "8d38bc8bc163bfc2b675fcfe8afa8fd21c21bcf4ec96e2c99b2f6a0620c06879",
	})
	if err != nil {
		t.Fatalf("VerifySpec(ExternalThresholdReached) returned %q with error: %v", result, err)
	}
	if result != leanbridge.LeanImplementationLevel {
		t.Fatalf("VerifySpec(ExternalThresholdReached) result = %q, want %q", result, leanbridge.LeanImplementationLevel)
	}
	t.Logf("external consumer-module verification result: %s", result)
}
