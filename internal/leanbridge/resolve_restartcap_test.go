// Synthetic fixture — mechanics only; not production verification
//
// This file exercises resolver mechanics only. No synthetic domain,
// declaration, manifest, or entrypoint supplies authoritative proof metadata.
package leanbridge

import (
	"testing"

	"github.com/DustinEwan/GoTT/examples/selfcontained/restartcap"
)

// TestResolveFunctionRestartCapFixture is a supplementary engineering check
// of the intended pure entrypoint, not a Lean proof or production verification.
func TestResolveFunctionRestartCapFixture(t *testing.T) {
	resolved, err := ResolveFunction(restartcap.RestartCapReached)
	if err != nil {
		t.Fatalf("ResolveFunction(restartcap.RestartCapReached) error = %v", err)
	}
	const wantPackage = "github.com/DustinEwan/GoTT/examples/selfcontained/restartcap"
	if resolved.IR.Name != "RestartCapReached" || resolved.IR.PackagePath != wantPackage {
		t.Fatalf("resolved restart-cap identity = %q/%q", resolved.IR.PackagePath, resolved.IR.Name)
	}
}
