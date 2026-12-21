//go:build leanbridge

package leanbridge

import (
	"bytes"
	"context"
	"crypto/sha256"
	"os"
	"runtime"
	"testing"
	"time"

	"github.com/DustinEwan/GoTT/examples/micropi/restartcap"
	"github.com/DustinEwan/GoTT/internal/ir"
)

// TestRealMicroPiManifestGenerationStructuralOnly is an explicit Lean-enabled
// integration test. Ordinary GoTT tests use synthetic fixtures; selecting the
// leanbridge build tag and this exact test name requires the full pinned microPi
// revision, a clean checkout, and the pinned Lean toolchain.
//
// This is a mandatory, fail-closed acceptance test. GOTT_MICROPI_DIR is checked
// first; unsupported platforms, root execution, missing tools, and every other
// prerequisite fail with t.Fatal rather than skipping. The skip helpers in the
// ordinary test files are exclusively for synthetic fixtures.
//
// The test performs real GoTT source/SSA extraction before reporting any
// structural result. It keeps two independent claim scopes separate. Source/SSA
// extraction plus deterministic manifest generation, with no proof requested,
// is Structural only. A separate verification-readiness request is Unsupported
// because pinned schema 1 lacks semantic domains. A failed verification request
// is never relabeled Structural only; Unsupported retains precedence for that
// request. No proof is invented or represented by this test.
func TestRealMicroPiManifestGenerationStructuralOnly(t *testing.T) {
	requireRealManifestGenerationTestSupport(t)
	root := os.Getenv("GOTT_MICROPI_DIR")

	resolved, err := ResolveFunction(restartcap.RestartCapReached)
	if err != nil {
		t.Fatalf("ResolveFunction(restartcap.RestartCapReached): %v", err)
	}
	if resolved == nil || resolved.Package == nil || resolved.Function == nil || resolved.IR == nil {
		t.Fatalf("ResolveFunction(restartcap.RestartCapReached) returned incomplete source/SSA/IR result: %#v", resolved)
	}
	if resolved.IR.Source.Path == "" || resolved.IR.Source.SHA256 == ([sha256.Size]byte{}) {
		t.Fatal("resolved restart-cap IR has no source path or SHA-256")
	}
	if resolved.IR.Entry == nil || len(resolved.IR.Blocks) == 0 || len(resolved.Function.Blocks) == 0 || resolved.Function.Blocks[0] == nil {
		t.Fatal("resolved restart-cap function has an empty source or SSA body")
	}
	if err := ir.ValidateFunction(resolved.IR); err != nil {
		t.Fatalf("resolved restart-cap IR is not structurally supported: %v", err)
	}
	irInstructions := 0
	for _, block := range resolved.IR.Blocks {
		if block == nil {
			t.Fatal("resolved restart-cap IR contains a nil block")
		}
		irInstructions += len(block.Instructions)
	}
	ssaInstructions := 0
	for _, block := range resolved.Function.Blocks {
		if block == nil {
			t.Fatal("resolved restart-cap SSA contains a nil block")
		}
		ssaInstructions += len(block.Instrs)
	}
	if irInstructions == 0 || ssaInstructions == 0 {
		t.Fatalf("resolved restart-cap body is empty: IR instructions=%d SSA instructions=%d", irInstructions, ssaInstructions)
	}
	sourcePath := resolved.IR.Source.Path
	sourceSHA256 := resolved.IR.Source.SHA256

	opts := ManifestOptions{MicroPiDir: root, TempDir: t.TempDir(), Timeout: 15 * time.Minute}
	first, err := GenerateManifest(context.Background(), opts)
	if err != nil {
		t.Fatalf("first GenerateManifest with pinned microPi: %v", err)
	}
	t.Cleanup(func() { _ = first.Close() })
	firstDir := first.dir
	firstData, err := first.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	if len(firstData) == 0 {
		t.Fatal("real manifest is empty")
	}
	manifest, err := first.StructuralManifest()
	if err != nil {
		t.Fatal(err)
	}
	if len(manifest.Items) == 0 {
		t.Fatal("real manifest contains no items")
	}
	verificationErr := manifest.ValidateForVerification()
	missingDomains := 0
	for _, item := range manifest.Items {
		if item.Domain != "" || item.DomainHash != "" {
			t.Fatalf("real schema 1 domain extension %s is unsupported without independent authoritative metadata", item.ID)
		}
		missingDomains++
	}
	if verificationErr == nil {
		t.Fatal("real domain-less manifest passed ValidateForVerification")
	}
	second, err := GenerateManifest(context.Background(), opts)
	if err != nil {
		t.Fatalf("second GenerateManifest with pinned microPi: %v", err)
	}
	t.Cleanup(func() { _ = second.Close() })
	secondDir := second.dir
	secondData, err := second.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	if firstDir == secondDir {
		t.Fatal("independent generations unexpectedly shared a temporary directory")
	}
	if !bytes.Equal(firstData, secondData) {
		t.Fatal("real manifests generated in independent temporary directories differ")
	}

	for _, session := range []*ManifestSession{first, second} {
		dir := session.dir
		if err := session.Close(); err != nil {
			t.Fatalf("Close real manifest session: %v", err)
		}
		if _, err := os.Stat(dir); !os.IsNotExist(err) {
			t.Fatalf("real manifest temporary directory remains: %v", err)
		}
	}

	manifestSHA256 := sha256.Sum256(firstData)
	// These labels belong to separate requests. The first is explicitly an
	// extraction+generation scope with no proof requested; the second is the
	// verification-readiness request and remains Unsupported.
	t.Log("Structural only")
	t.Logf("source path: %s", sourcePath)
	t.Logf("source SHA256: %x", sourceSHA256)
	t.Logf("manifest SHA256: %x", manifestSHA256)
	t.Log("TCB limitation: structural source/SSA extraction and deterministic manifest generation only; no proof was requested or checked, and no source-fidelity/TCB or implementation-level verification claim is made.")
	t.Log("Unsupported")
	t.Logf("verification-readiness request rejected because real schema 1 lacks semantic domains (%d items): %v", missingDomains, verificationErr)
}

// requireRealManifestGenerationTestSupport is deliberately fail-closed for the
// explicitly selected real integration test. It must never call t.Skip: a
// missing prerequisite invalidates this acceptance test. Synthetic unit tests
// retain their separate skip helpers in the platform-specific test files.
func requireRealManifestGenerationTestSupport(t *testing.T) {
	t.Helper()
	if os.Getenv("GOTT_MICROPI_DIR") == "" {
		t.Fatal("GOTT_MICROPI_DIR must name the pinned microPi checkout for the leanbridge integration test")
	}
	if runtime.GOOS != "linux" || !manifestProcessSupported || !manifestHandleExecutionSupported || !manifestFileNoFollowSupported {
		t.Fatalf("real manifest generation requires Linux identity-bound process, executable-handle, and no-follow file support (GOOS=%s process=%t handle=%t no-follow=%t)", runtime.GOOS, manifestProcessSupported, manifestHandleExecutionSupported, manifestFileNoFollowSupported)
	}
	if os.Geteuid() == 0 {
		t.Fatal("real manifest generation cannot run as root: permission-based snapshot write probes are ineffective")
	}
	if _, err := manifestEffectiveElanHome(); err != nil {
		t.Fatalf("real manifest generation ELAN_HOME prerequisite: %v", err)
	}
	lakeEnv, err := manifestLakeEnv()
	if err != nil {
		t.Fatalf("real manifest generation Lake environment prerequisite: %v", err)
	}
	if _, err := manifestLookPath("git", manifestGitEnv()); err != nil {
		t.Fatalf("real manifest generation requires Git: %v", err)
	}
	for _, tool := range []string{"lake", "lean"} {
		if _, err := manifestLookPath(tool, lakeEnv); err != nil {
			t.Fatalf("real manifest generation requires %s: %v", tool, err)
		}
	}
}
