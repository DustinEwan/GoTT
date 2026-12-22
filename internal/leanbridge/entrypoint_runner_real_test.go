//go:build leanbridge && linux

package leanbridge

import (
	"context"
	"os"
	"testing"

	"github.com/DustinEwan/GoTT/examples/selfcontained/restartcap"
)

// TestRestartCapEntrypointBackendRunnerReal explicitly selects the real pinned
// Lean backend. It uses the genuine RestartCapReached resolution, B1 binding,
// and E1 manifest session; missing prerequisites are fatal, never skips.
func TestRestartCapEntrypointBackendRunnerReal(t *testing.T) {
	if !manifestProcessSupported || !manifestHandleExecutionSupported || !manifestFileNoFollowSupported {
		t.Fatal("real entrypoint backend requires identity-bound process, executable-handle, and no-follow support")
	}
	if os.Geteuid() == 0 {
		t.Fatal("real entrypoint backend test cannot run as root: the same-UID trust boundary is not acceptable")
	}

	// Resolve the actual Go function first, then let B1 perform its own fixed
	// binding/resolution checks and generate the actual E1 session.
	if _, err := ResolveFunction(restartcap.RestartCapReached); err != nil {
		t.Fatalf("ResolveFunction(RestartCapReached): %v", err)
	}
	binding, err := bindRestartCapEntrypoint(restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
	if err != nil {
		t.Fatalf("bind RestartCapReached: %v", err)
	}
	session, err := newRestartCapManifestSession(binding, t.TempDir())
	if err != nil {
		t.Fatalf("generate E1 RestartCap session: %v", err)
	}
	defer func() {
		if err := session.Close(); err != nil {
			t.Errorf("close E1 session: %v", err)
		}
	}()

	evidence, err := runRestartCapEntrypointBackend(context.Background(), binding, session)
	if err != nil {
		t.Fatalf("direct pinned Lean entrypoint backend: %v", err)
	}
	if len(evidence.Axioms) != len(restartCapEntrypointClosure) {
		t.Fatalf("real audit returned %d reports, want %d", len(evidence.Axioms), len(restartCapEntrypointClosure))
	}
	if _, ok := evidence.Axioms[restartCapSpecificationMatchesDeclaration]; !ok {
		t.Fatal("real audit has no report for RestartCapReachedMatchesSpecification")
	}
	t.Logf("real RestartCapReached axiom report:\n%s", evidence.AuditStdout)
	t.Logf("internal evidence only: runner=%s toolchain=%s standard axioms=%v; no VerifySpec result or public verification-level claim", evidence.TCB.Runner, evidence.TCB.LeanToolchain, evidence.TCB.ObservedStandardAxioms)
}
