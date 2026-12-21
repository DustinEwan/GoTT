//go:build linux

// Synthetic fixture — mechanics only; not production verification
package leanbridge

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestSyntheticPinnedLeanWorkspaceCleanupNormal(t *testing.T) {
	parent := t.TempDir()
	workspace := filepath.Join(parent, "workspace")
	if err := os.Mkdir(workspace, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.Mkdir(filepath.Join(workspace, "nested"), 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(workspace, "nested", "artifact"), []byte("original"), 0o600); err != nil {
		t.Fatal(err)
	}
	outside := filepath.Join(parent, "outside")
	if err := os.WriteFile(outside, []byte("must survive"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(outside, filepath.Join(workspace, "outside-link")); err != nil {
		t.Fatal(err)
	}
	handle, err := openManifestFileNoFollow(workspace)
	if err != nil {
		t.Fatal(err)
	}
	defer handle.Close()
	if err := cleanupPinnedLeanWorkspace(workspace, handle); err != nil {
		t.Fatalf("normal handle-relative cleanup failed: %v", err)
	}
	if _, err := os.Lstat(workspace); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("workspace still exists after normal cleanup: %v", err)
	}
	contents, err := os.ReadFile(outside)
	if err != nil || string(contents) != "must survive" {
		t.Fatalf("symlink target was affected: contents=%q err=%v", contents, err)
	}
}

func TestSyntheticPinnedLeanWorkspaceCleanupPreservesReplacement(t *testing.T) {
	parent := t.TempDir()
	workspace := filepath.Join(parent, "workspace")
	if err := os.Mkdir(workspace, 0o700); err != nil {
		t.Fatal(err)
	}
	originalMarker := filepath.Join(workspace, "original_marker")
	if err := os.WriteFile(originalMarker, []byte("original"), 0o600); err != nil {
		t.Fatal(err)
	}
	handle, err := openManifestFileNoFollow(workspace)
	if err != nil {
		t.Fatal(err)
	}
	defer handle.Close()
	moved := workspace + ".moved"
	replacementMarker := filepath.Join(workspace, "replacement", "marker")
	var barrierErr error
	err = cleanupPinnedLeanWorkspaceWithBarrier(workspace, handle, func() {
		// Replace the pathname only after cleanup has opened the original
		// directory handle. Recursive deletion must still target the moved
		// original, never the new directory at the old pathname.
		if barrierErr = os.Rename(workspace, moved); barrierErr != nil {
			return
		}
		if barrierErr = os.Mkdir(workspace, 0o700); barrierErr != nil {
			return
		}
		if barrierErr = os.Mkdir(filepath.Join(workspace, "replacement"), 0o700); barrierErr != nil {
			return
		}
		barrierErr = os.WriteFile(replacementMarker, []byte("replacement"), 0o600)
	})
	if barrierErr != nil {
		t.Fatal(barrierErr)
	}
	if err == nil {
		t.Fatal("replacement workspace cleanup was accepted")
	}
	contents, readErr := os.ReadFile(replacementMarker)
	if readErr != nil || string(contents) != "replacement" {
		t.Fatalf("cleanup deleted replacement: contents=%q err=%v", contents, readErr)
	}
	if _, readErr := os.Lstat(filepath.Join(moved, "original_marker")); !errors.Is(readErr, os.ErrNotExist) {
		t.Fatalf("original workspace was not removed through its handle: %v", readErr)
	}
}

func TestSyntheticPinnedLeanWorkspaceOpenFailurePreservesReplacement(t *testing.T) {
	tools, _ := newT5FakeLeanTools(t, "exit 0\n")
	originalOpen := openPinnedLeanWorkspace
	var workspace string
	openPinnedLeanWorkspace = func(path string) (*os.File, error) {
		workspace = path
		if err := os.Rename(path, path+".original"); err != nil {
			t.Fatalf("rename original workspace: %v", err)
		}
		if err := os.Mkdir(path, 0o700); err != nil {
			t.Fatalf("recreate workspace: %v", err)
		}
		if err := os.Mkdir(filepath.Join(path, "replacement"), 0o700); err != nil {
			t.Fatalf("create replacement directory: %v", err)
		}
		if err := os.WriteFile(filepath.Join(path, "replacement", "marker"), []byte("replacement"), 0o600); err != nil {
			t.Fatalf("write replacement marker: %v", err)
		}
		return nil, errors.New("injected workspace open failure")
	}
	defer func() { openPinnedLeanWorkspace = originalOpen }()
	_, err := runPinnedLean(context.Background(), tools, t.TempDir(), nil, []string{"Spec.Theorem"}, time.Second)
	if err == nil {
		t.Fatal("injected workspace open failure was accepted")
	}
	if workspace == "" {
		t.Fatal("workspace open hook was not called")
	}
	if !strings.Contains(err.Error(), "no directory handle") {
		t.Fatalf("open failure did not report safe cleanup abstention: %v", err)
	}
	contents, readErr := os.ReadFile(filepath.Join(workspace, "replacement", "marker"))
	if readErr != nil || string(contents) != "replacement" {
		t.Fatalf("open-failure cleanup deleted replacement: contents=%q err=%v", contents, readErr)
	}
	if _, readErr := os.Lstat(workspace + ".original"); readErr != nil {
		t.Fatalf("original workspace was unexpectedly removed: %v", readErr)
	}
}
