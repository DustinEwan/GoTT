//go:build aix || darwin || dragonfly || freebsd || linux || netbsd || openbsd || solaris

// Synthetic fixture — mechanics only; not production verification
package leanbridge

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestGenerateManifestRejectsTransientSnapshotModifyRestore(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	countPath := filepath.Join(t.TempDir(), "generator-count")
	t.Setenv("GOTT_TEST_COUNT", countPath)
	generator := `#!/bin/sh
set -eu
count=0
if [ -f "$GOTT_TEST_COUNT" ]; then count=$(cat "$GOTT_TEST_COUNT"); fi
count=$((count + 1))
printf '%s\n' "$count" > "$GOTT_TEST_COUNT"
cp "$GOTT_TEST_MANIFEST" "$1"
`
	if err := os.WriteFile(fake.generator, []byte(generator), 0o755); err != nil {
		t.Fatal(err)
	}

	oldHook := manifestSnapshotTestHook
	manifestSnapshotTestHook = func(lock *manifestSnapshotLock) error {
		var path string
		for _, entry := range lock.entries {
			if filepath.Base(entry.path) == "lean-toolchain" && filepath.Base(filepath.Dir(entry.path)) == "formal" {
				path = entry.path
				break
			}
		}
		if path == "" {
			return fmt.Errorf("locked snapshot toolchain was not found")
		}
		original, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		// Model a generator that temporarily defeats mode-based locking,
		// modifies pinned source, and restores its contents. The mode is
		// deliberately left writable so the post-command lock verification
		// can detect the transient attack even though Git content is clean.
		if err := os.Chmod(path, 0o644); err != nil {
			return err
		}
		if err := os.WriteFile(path, []byte("transient modification\n"), 0o644); err != nil {
			return err
		}
		if err := os.WriteFile(path, original, 0o644); err != nil {
			return err
		}
		restored, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		if string(restored) != string(original) {
			return fmt.Errorf("test hook failed to restore toolchain contents")
		}
		return nil
	}
	t.Cleanup(func() { manifestSnapshotTestHook = oldHook })

	session, err := GenerateManifest(context.Background(), fake.options())
	if session != nil {
		_ = session.Close()
		t.Fatal("generation returned a session after transient snapshot modification")
	}
	if err == nil || !strings.Contains(err.Error(), "snapshot write protection changed during manifest generation") {
		t.Fatalf("got error %v, want locked-snapshot modification rejection", err)
	}
	count, readErr := os.ReadFile(countPath)
	if readErr != nil {
		t.Fatal(readErr)
	}
	if strings.TrimSpace(string(count)) != "1" {
		t.Fatalf("generator ran %s times, want failure before second generation", strings.TrimSpace(string(count)))
	}
	originalToolchain, readErr := os.ReadFile(filepath.Join(fake.root, "formal", "lean-toolchain"))
	if readErr != nil {
		t.Fatal(readErr)
	}
	if string(originalToolchain) != PinnedLeanToolchain+"\n" {
		t.Fatalf("original source toolchain was modified: %q", originalToolchain)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

func TestGenerateManifestRejectsBuildTimeModifyRestore(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	t.Setenv("GOTT_TEST_BUILD_MODIFY", "1")
	session, err := GenerateManifest(context.Background(), fake.options())
	if session != nil {
		_ = session.Close()
		t.Fatal("generation returned a session after build-time source modification")
	}
	if err == nil || !strings.Contains(err.Error(), "after build") {
		t.Fatalf("got error %v, want build-time snapshot sealing rejection", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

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

// TestManifestSnapshotWriteProbeRejectsReplacementTypes deterministically
// replaces a regular file with a symlink after its initial Lstat. A symlink
// must not be followed to probe its target.
func TestManifestSnapshotWriteProbeRejectsReplacementTypes(t *testing.T) {
	for _, kind := range []string{"symlink"} {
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
			manifestSnapshotVerifyTestHook = func(gotPath string) {
				if gotPath != path {
					return
				}
				if err := os.Remove(path); err != nil {
					hookErr = err
					return
				}
				switch kind {
				case "symlink":
					target := filepath.Join(dir, "writable-target")
					if err := os.WriteFile(target, []byte("target"), 0o644); err != nil {
						hookErr = err
						return
					}
					hookErr = os.Symlink(target, path)
				}
			}
			t.Cleanup(func() {
				manifestSnapshotVerifyTestHook = oldHook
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
				t.Fatal("write probe blocked after symlink replacement")
			}
		})
	}
}
