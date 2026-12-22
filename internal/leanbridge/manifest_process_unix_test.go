//go:build linux

// Package leanbridge provides standalone GoTT verification primitives.
package leanbridge

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"
)

// requireManifestGenerationTestSupport is exclusively for synthetic unit
// tests. It skips those tests when the platform or root permission model cannot
// provide the required primitives. The explicitly selected real integration
// test uses requireRealManifestGenerationTestSupport and fails instead of
// skipping when its prerequisites are unavailable.
func requireManifestGenerationTestSupport(t *testing.T) {
	t.Helper()
	if !manifestProcessSupported || !manifestHandleExecutionSupported {
		t.Skip("manifest generation requires Linux identity-bound process and handle support")
	}
	if os.Geteuid() == 0 {
		t.Skip("permission-based write probes are not effective for root; generation must fail closed instead")
	}
}

// TestManifestBoundCommandExecutesOriginalHandleAfterPathReplacement is a
// deterministic replacement-after-check regression. The pathname is replaced
// only after the original handle has been hashed, compared, and bound.
func TestManifestBoundCommandExecutesOriginalHandleAfterPathReplacement(t *testing.T) {
	dir := t.TempDir()
	lean := filepath.Join(dir, "lean")
	replacement := filepath.Join(dir, "lean.replacement")
	originalScript := []byte("#!/bin/sh\nprintf 'original-handle\\n'\n")
	replacementScript := []byte("#!/bin/sh\nprintf 'replacement-path\\n'\n")
	if err := os.WriteFile(lean, originalScript, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(replacement, replacementScript, 0o755); err != nil {
		t.Fatal(err)
	}
	identity, err := manifestExecutableIdentityFor(lean)
	if err != nil {
		t.Fatal(err)
	}
	oldHook := manifestExecutablePostCheckTestHook
	manifestExecutablePostCheckTestHook = func(path string) {
		if path != lean {
			return
		}

		if err := os.Rename(replacement, lean); err != nil {
			t.Errorf("replace executable pathname after identity check: %v", err)
		}
	}
	t.Cleanup(func() { manifestExecutablePostCheckTestHook = oldHook })

	stdout, stderr, err := runManifestCommandWithIdentity(context.Background(), lean, &identity, dir, []string{"PATH=" + dir})
	if err != nil {
		t.Fatalf("bound command failed after pathname replacement: %v (stderr %s)", err, stderr)
	}
	if string(stdout) != "original-handle\n" {
		t.Fatalf("bound command stdout = %q, want original handle output %q (stderr %s)", stdout, "original-handle\\n", stderr)
	}
	if strings.Contains(string(stdout), "replacement-path") {
		t.Fatalf("replacement pathname executable ran: %q", stdout)
	}
}

// TestManifestTimeoutKillsDescendantProcessGroup is a real process-tree
// regression test for the retained identity-bound command runner.
func TestManifestTimeoutKillsDescendantProcessGroup(t *testing.T) {
	if !manifestProcessSupported || !manifestHandleExecutionSupported || !manifestFileNoFollowSupported {
		t.Skip("process-tree timeout test requires Linux identity-bound primitives")
	}
	dir := t.TempDir()
	pidPath := filepath.Join(dir, "descendant.pid")
	executable := filepath.Join(dir, "tool")
	script := `#!/bin/sh
set -eu
sleep 5 &
child=$!
printf '%s\n' "$child" > "$PID_FILE"
wait "$child"
`
	if err := os.WriteFile(executable, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	identity, err := manifestExecutableIdentityFor(executable)
	if err != nil {
		t.Fatal(err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), time.Second)
	defer cancel()
	started := time.Now()
	_, _, err = runManifestCommandWithIdentity(ctx, executable, &identity, dir, []string{"PATH=" + dir + ":/usr/bin:/bin", "PID_FILE=" + pidPath})
	if err == nil || !strings.Contains(err.Error(), "deadline exceeded") {
		t.Fatalf("got error %v, want deadline exceeded", err)
	}
	if elapsed := time.Since(started); elapsed > 2*time.Second {
		t.Fatalf("timeout cleanup took %s; descendants may hold pipes open", elapsed)
	}
	pidData, readErr := os.ReadFile(pidPath)
	if readErr != nil {
		t.Fatalf("descendant did not start: %v", readErr)
	}
	pid, parseErr := strconv.Atoi(strings.TrimSpace(string(pidData)))
	if parseErr != nil || pid <= 0 {
		t.Fatalf("invalid descendant pid %q: %v", pidData, parseErr)
	}
	deadline := time.Now().Add(2 * time.Second)
	for {
		alive := false
		if killErr := syscall.Kill(pid, 0); killErr == nil {
			// A killed orphan can briefly remain as a zombie until init reaps it.
			if stat, statErr := os.ReadFile(fmt.Sprintf("/proc/%d/stat", pid)); statErr == nil {
				alive = !strings.Contains(string(stat), ") Z ")
			} else {
				alive = true
			}
		} else if killErr != syscall.ESRCH {
			alive = true
		}
		if !alive {
			break
		}
		if time.Now().After(deadline) {
			t.Fatalf("descendant process %d survived process-group timeout cleanup", pid)
		}
		time.Sleep(10 * time.Millisecond)
	}
}
