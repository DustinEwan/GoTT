//go:build leanbridge && linux

package leanbridge

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"os"
	"path/filepath"
	"testing"
	"time"

	"github.com/DustinEwan/GoTT/internal/leanbundle"
)

func TestSecureBundleRunnerRealLeanMultiModuleWorkspace(t *testing.T) {
	if os.Geteuid() == 0 {
		t.Fatal("real Lean bundle runner tests must run as a non-root user")
	}
	runner, tcb, err := newSecureBundleRunner(bundleRunnerOptions{Timeout: 30 * time.Second})
	if err != nil {
		t.Fatalf("newSecureBundleRunner: %v", err)
	}
	if runner == nil || tcb == nil {
		t.Fatalf("newSecureBundleRunner returned nil runner or TCB")
	}
	leanBytes, err := os.ReadFile(tcb.LeanExecutable)
	if err != nil {
		t.Fatalf("read discovered Lean executable: %v", err)
	}
	sum := sha256.Sum256(leanBytes)
	if tcb.LeanExecutableSHA256 != hex.EncodeToString(sum[:]) {
		t.Fatalf("TCB executable digest = %q, want %q", tcb.LeanExecutableSHA256, hex.EncodeToString(sum[:]))
	}
	if tcb.LeanToolchain != leanbundle.PinnedLeanToolchain {
		t.Fatalf("TCB toolchain = %q, want %q", tcb.LeanToolchain, leanbundle.PinnedLeanToolchain)
	}
	toolchain := runner.Toolchain()
	if toolchain.LeanPath != tcb.LeanExecutable || toolchain.ELANHome != tcb.ELANHome || toolchain.LeanSHA256 != sum {
		t.Fatalf("runner.Toolchain() = %+v does not match TCB %+v", toolchain, tcb)
	}
	if err := runner.VerifyVersion(context.Background()); err != nil {
		t.Fatalf("VerifyVersion: %v", err)
	}

	tempParent := t.TempDir()
	if resolved, err := filepath.EvalSymlinks(tempParent); err == nil {
		tempParent = resolved
	}
	workspace, err := leanbundle.NewWorkspace(leanbundle.Options{
		TempParent: tempParent,
		Toolchain:  toolchain,
		Runner:     runner,
		Timeout:    30 * time.Second,
	})
	if err != nil {
		t.Fatalf("NewWorkspace: %v", err)
	}
	defer func() { _ = workspace.Close() }()

	bundle, err := leanbundle.NewBundle([]leanbundle.Module{
		leanbundle.NewModule("SecureFixture.Base", []byte(
			"namespace SecureFixture.Base\n\ndef value : Nat := 2\n\nend SecureFixture.Base\n",
		)),
		leanbundle.NewModule("SecureFixture.Use", []byte(
			"import SecureFixture.Base\n\nnamespace SecureFixture.Use\n\ndef answer : Nat := SecureFixture.Base.value + 1\n\nend SecureFixture.Use\n",
		)),
	})
	if err != nil {
		t.Fatalf("NewBundle: %v", err)
	}
	ctx := context.Background()
	if err := workspace.CompileApp(ctx, bundle); err != nil {
		t.Fatalf("CompileApp multi-module workspace: %v", err)
	}
	report, err := workspace.AuditAxioms(ctx, []string{"SecureFixture.Use.answer"})
	if err != nil {
		t.Fatalf("AuditAxioms: %v", err)
	}
	axioms, ok := report.Axioms["SecureFixture.Use.answer"]
	if !ok || len(axioms) != 0 {
		t.Fatalf("audit report = %#v, want SecureFixture.Use.answer with no axioms", report.Axioms)
	}
	if err := workspace.Close(); err != nil {
		t.Fatalf("workspace Close: %v", err)
	}
}
