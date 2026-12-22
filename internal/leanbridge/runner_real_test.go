//go:build leanbridge && linux

// Synthetic fixture — mechanics only; not production verification
package leanbridge

import (
	"context"
	"os"
	"runtime"
	"strings"
	"testing"
	"time"
)

// TestSyntheticPinnedLeanRealToolchainTwoPhase exercises the actual pinned Lean
// CLI without an external generator, source-directory environment variable,
// Git/Lake executables, or a real verification claim. Once explicitly selected,
// every missing prerequisite is a fatal test error rather than a skip.
func TestSyntheticPinnedLeanRealToolchainTwoPhase(t *testing.T) {
	if runtime.GOOS != "linux" || !manifestProcessSupported || !manifestHandleExecutionSupported || !manifestFileNoFollowSupported {
		t.Fatalf("standalone pinned Lean test requires Linux identity-bound process, executable-handle, and no-follow support (GOOS=%s)", runtime.GOOS)
	}
	if os.Geteuid() == 0 {
		t.Fatal("standalone pinned Lean test cannot run as root: the same-UID trust boundary is not acceptable for this acceptance test")
	}
	if _, err := manifestEffectiveElanHome(); err != nil {
		t.Fatalf("standalone pinned Lean ELAN_HOME prerequisite: %v", err)
	}
	env, err := manifestToolEnvironment()
	if err != nil {
		t.Fatalf("standalone pinned Lean environment prerequisite: %v", err)
	}
	leanPath, identity, err := manifestExecutableIdentityFromEnvironment("lean", env)
	if err != nil {
		t.Fatalf("standalone pinned Lean executable prerequisite: %v", err)
	}
	tools := &manifestLockedTools{lean: leanPath, leanIdentity: identity, env: env}
	source := []byte("theorem Spec.Theorem : True := by trivial\n")
	result, err := runPinnedLean(context.Background(), tools, t.TempDir(), source, []string{"Spec.Theorem"}, 30*time.Second)
	if err != nil {
		t.Fatalf("actual pinned Lean two-phase mechanics failed: %v", err)
	}
	if len(result.Stderr) != 0 {
		t.Fatalf("actual pinned Lean audit emitted stderr: %q", result.Stderr)
	}
	want := "'Spec.Theorem' does not depend on any axioms\n"
	if string(result.Stdout) != want {
		t.Fatalf("actual pinned Lean audit stdout = %q, want %q", result.Stdout, want)
	}
	if axioms := result.Axioms["Spec.Theorem"]; len(axioms) != 0 {
		t.Fatalf("actual pinned Lean theorem unexpectedly depends on axioms: %s", strings.Join(axioms, ", "))
	}
	t.Log("synthetic mechanics only: separately compiled stdin source and audited its import; no production VerifySpec result or TCB claim")
}
