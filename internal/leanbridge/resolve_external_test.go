// Synthetic fixture — mechanics only; not production verification
//
// This file exercises resolver mechanics only. Any synthetic domain, declaration,
// manifest, or entrypoint is not authoritative microPi metadata.
package leanbridge_test

import (
	"testing"

	leanbridge "github.com/DustinEwan/GoTT/internal/leanbridge"
)

// Synthetic fixture — external test-package resolution uses the complete
// runtime symbol and does not depend on a persistent registry.
func resolveExternalUnique(value int) int { return value + 9 }

func TestResolveFunctionSyntheticFixtureExternalTestPackage(t *testing.T) {
	resolved, err := leanbridge.ResolveFunction(resolveExternalUnique)
	if err != nil {
		t.Fatalf("ResolveFunction(external test helper) error = %v", err)
	}
	if resolved.IR.Name != "resolveExternalUnique" || resolved.IR.PackagePath == "" {
		t.Fatalf("resolved external identity = %q/%q", resolved.IR.PackagePath, resolved.IR.Name)
	}
}
