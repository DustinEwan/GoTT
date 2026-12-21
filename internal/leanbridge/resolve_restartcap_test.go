// Synthetic fixture — mechanics only; not production verification
//
// This file exercises resolver mechanics only. Any synthetic domain, declaration,
// manifest, or entrypoint is not authoritative microPi metadata.
package leanbridge

import (
	"testing"

	"github.com/DustinEwan/GoTT/examples/micropi/restartcap"
)

// TestResolveFunctionRestartCapFixture is a supplementary engineering check
// of the intended pure entrypoint, not a Lean proof or production verification.
func TestResolveFunctionRestartCapFixture(t *testing.T) {
	resolved, err := ResolveFunction(restartcap.RestartCapReached)
	if err != nil {
		t.Fatalf("ResolveFunction(restartcap.RestartCapReached) error = %v", err)
	}
	if resolved.IR.Name != "RestartCapReached" || resolved.IR.PackagePath != "github.com/DustinEwan/GoTT/examples/micropi/restartcap" {
		t.Fatalf("resolved restart-cap identity = %q/%q", resolved.IR.PackagePath, resolved.IR.Name)
	}
}
