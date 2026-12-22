//go:build aix || darwin || dragonfly || freebsd || linux || netbsd || openbsd || solaris

// Package leanbridge provides standalone GoTT verification primitives.
package leanbridge

import (
	"os"
	"path/filepath"
	"testing"
)

func TestReadManifestRegularFileHandleSurvivesPathReplacement(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "manifest.csexp")
	target := filepath.Join(dir, "replacement.csexp")
	if err := os.WriteFile(path, []byte("original-handle-data"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(target, []byte("replacement-path-data"), 0o600); err != nil {
		t.Fatal(err)
	}
	oldHook := manifestReadRegularFileTestHook
	manifestReadRegularFileTestHook = func() {
		if err := os.Remove(path); err != nil {
			t.Fatal(err)
		}
		if err := os.Symlink(target, path); err != nil {
			t.Fatal(err)
		}
	}
	t.Cleanup(func() { manifestReadRegularFileTestHook = oldHook })

	data, err := readManifestRegularFile(path)
	if err != nil {
		t.Fatalf("read through original handle: %v", err)
	}
	if string(data) != "original-handle-data" {
		t.Fatalf("read data %q came from replacement path, want original handle data", data)
	}
	manifestReadRegularFileTestHook = nil
	if _, err := readManifestRegularFile(path); err == nil {
		t.Fatal("no-follow open accepted a symlink at the manifest path")
	}
}
