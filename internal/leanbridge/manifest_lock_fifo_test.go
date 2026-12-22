//go:build darwin || dragonfly || freebsd || linux || netbsd || openbsd

// Package leanbridge provides standalone GoTT verification primitives.
package leanbridge

import (
	"path/filepath"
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
