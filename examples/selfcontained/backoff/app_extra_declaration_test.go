//go:build linux

package backoff

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"reflect"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/leanbridge"
)

func TestPublicVerificationRejectsAdditionalNativeDecideDeclaration(t *testing.T) {
	spec := string(backoffReadySpec) + "\ntheorem GoTT.Backoff.UnrelatedAuditDeclaration : 1 = 1 := by native_decide\n"
	digest := sha256.Sum256([]byte(spec))
	result, evidence, err := leanbridge.VerifySpecWithEvidence(t, BackoffReady, leanbridge.SpecBinding{
		ID:         BackoffReadySpecID,
		SpecFile:   spec,
		SpecSHA256: hex.EncodeToString(digest[:]),
	})
	if result != leanbridge.Unsupported {
		t.Fatalf("VerifySpecWithEvidence result = %q, want Unsupported", result)
	}
	if err == nil || !errors.Is(err, leanbridge.ErrUnsupported) {
		t.Fatalf("VerifySpecWithEvidence error = %v, want ErrUnsupported", err)
	}
	if !reflect.DeepEqual(evidence, leanbridge.VerificationEvidence{}) {
		t.Fatalf("VerifySpecWithEvidence returned evidence with rejection: %+v", evidence)
	}
	if !strings.Contains(err.Error(), "reviewed") || !strings.Contains(err.Error(), "proof") {
		t.Fatalf("error = %v, want semantic reviewed-proof rejection rather than a tool failure", err)
	}
}
