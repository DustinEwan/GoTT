//go:build darwin || dragonfly || freebsd || linux || netbsd || openbsd

// Synthetic fixture — mechanics only; not production verification
package leanbridge

import (
	"os"
	"path/filepath"
	"strings"
	"syscall"
	"testing"
	"time"
)

func TestReadManifestRegularFileRejectsFIFOWithoutWriter(t *testing.T) {
	path := filepath.Join(t.TempDir(), "manifest.fifo")
	if err := syscall.Mkfifo(path, 0o600); err != nil {
		t.Fatal(err)
	}
	done := make(chan error, 1)
	go func() {
		_, err := readManifestRegularFile(path)
		done <- err
	}()
	select {
	case err := <-done:
		if err == nil {
			t.Fatal("readManifestRegularFile accepted a FIFO")
		}
	case <-time.After(time.Second):
		t.Fatal("readManifestRegularFile blocked opening a FIFO without a writer")
	}
}

// TestManifestSnapshotWriteProbeRejectsFIFOReplacements deterministically
// replaces a regular file with a FIFO after its initial Lstat. A FIFO must not
// block the nonblocking probe.
func TestManifestSnapshotWriteProbeRejectsFIFOReplacements(t *testing.T) {
	for _, kind := range []string{"fifo", "fifo-with-reader"} {
		t.Run(kind, func(t *testing.T) {
			dir := t.TempDir()
			path := filepath.Join(dir, "locked-file")
			if err := os.WriteFile(path, []byte("original"), 0o644); err != nil {
				t.Fatal(err)
			}
			if err := os.Chmod(path, 0o444); err != nil {
				t.Fatal(err)
			}
			info, err := os.Lstat(path)
			if err != nil {
				t.Fatal(err)
			}
			lock := &manifestSnapshotLock{entries: []manifestSnapshotLockEntry{{
				path:     path,
				original: info.Mode(),
				locked:   info.Mode(),
			}}}

			oldHook := manifestSnapshotVerifyTestHook
			var hookErr error
			var reader *os.File
			manifestSnapshotVerifyTestHook = func(gotPath string) {
				if gotPath != path {
					return
				}
				if err := os.Remove(path); err != nil {
					hookErr = err
					return
				}
				hookErr = syscall.Mkfifo(path, 0o600)
				if kind == "fifo-with-reader" && hookErr == nil {
					reader, hookErr = os.OpenFile(path, os.O_RDONLY|syscall.O_NONBLOCK, 0)
				}
			}
			t.Cleanup(func() {
				manifestSnapshotVerifyTestHook = oldHook
				if reader != nil {
					_ = reader.Close()
				}
			})

			done := make(chan error, 1)
			go func() { done <- lock.verify() }()
			select {
			case verifyErr := <-done:
				if hookErr != nil {
					t.Fatalf("install replacement: %v", hookErr)
				}
				if verifyErr == nil {
					t.Fatal("verify accepted a replaced non-regular path")
				}
				if !strings.Contains(verifyErr.Error(), "changed type") {
					t.Fatalf("verify error = %q, want replacement-type detection", verifyErr)
				}
			case <-time.After(2 * time.Second):
				t.Fatal("write probe blocked after replacement with a FIFO")
			}
		})
	}
}
