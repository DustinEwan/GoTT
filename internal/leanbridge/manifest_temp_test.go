// Synthetic fixture — mechanics only; not production verification
package leanbridge

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestGenerateManifestRejectsRelativeTempPathsWithoutTouchingSource(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	cwd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	for _, test := range []struct {
		name    string
		tempDir bool
	}{
		{name: "TempDir", tempDir: true},
		{name: "TMPDIR"},
	} {
		t.Run(test.name, func(t *testing.T) {
			fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
			gitLog := filepath.Join(t.TempDir(), "git-environment.log")
			relativeRoot, err := filepath.Rel(cwd, fake.root)
			if err != nil {
				t.Fatal(err)
			}
			opts := fake.options()
			if test.tempDir {
				opts.TempDir = relativeRoot
			} else {
				opts.TempDir = ""
				t.Setenv("TMPDIR", relativeRoot)
			}
			t.Setenv("GOTT_TEST_GIT_ENV_LOG", gitLog)
			before := manifestTestEntryNames(t, fake.root)

			session, err := GenerateManifest(context.Background(), opts)
			if session != nil {
				_ = session.Close()
				t.Fatal("generation returned a session for a relative temp parent")
			}
			if err == nil || !strings.Contains(err.Error(), "must be absolute") {
				t.Fatalf("got error %v, want relative temp parent rejection", err)
			}
			if after := manifestTestEntryNames(t, fake.root); after != before {
				t.Fatalf("source root entries changed from %s to %s", before, after)
			}
			if _, statErr := os.Stat(gitLog); !os.IsNotExist(statErr) {
				t.Fatalf("Git was invoked before relative temp parent rejection: %v", statErr)
			}
			assertNoManifestTempdirs(t, fake.tempParent)
		})
	}
}

func TestGenerateManifestRejectsTempParentInsideSource(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	opts := fake.options()
	opts.TempDir = fake.root
	before := manifestTestEntryNames(t, fake.root)
	session, err := GenerateManifest(context.Background(), opts)
	if session != nil {
		_ = session.Close()
		t.Fatal("generation returned a session with its temp parent inside the source")
	}
	if err == nil || !strings.Contains(err.Error(), "must be outside microPi source root") {
		t.Fatalf("got error %v, want source-contained temp parent rejection", err)
	}
	if after := manifestTestEntryNames(t, fake.root); after != before {
		t.Fatalf("source root entries changed from %s to %s", before, after)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

func TestGenerateManifestRejectsRelativeTMPDIRWithAbsoluteTempDir(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	cwd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	// Point TMPDIR at an existing directory outside the validated parent. If a
	// helper falls back to it, the test can detect the resulting directories.
	outside := t.TempDir()
	relativeOutside, err := filepath.Rel(cwd, outside)
	if err != nil {
		t.Fatal(err)
	}
	gitLog := filepath.Join(t.TempDir(), "git-environment.log")
	t.Setenv("TMPDIR", relativeOutside)
	t.Setenv("GOTT_TEST_GIT_ENV_LOG", gitLog)
	opts := fake.options()
	if !filepath.IsAbs(opts.TempDir) {
		t.Fatalf("fake TempDir %q is not absolute", opts.TempDir)
	}
	before := manifestTestEntryNames(t, fake.root)

	session, err := GenerateManifest(context.Background(), opts)
	if session != nil {
		_ = session.Close()
		t.Fatal("generation returned a session with hostile relative TMPDIR")
	}
	if err == nil || !strings.Contains(err.Error(), "TMPDIR") || !strings.Contains(err.Error(), "must be absolute") {
		t.Fatalf("got error %v, want relative TMPDIR rejection", err)
	}
	if after := manifestTestEntryNames(t, fake.root); after != before {
		t.Fatalf("source root entries changed from %s to %s", before, after)
	}
	if _, statErr := os.Stat(gitLog); !os.IsNotExist(statErr) {
		t.Fatalf("Git was invoked before relative TMPDIR rejection: %v", statErr)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
	assertNoManifestTempdirs(t, outside)
}

func TestManifestTempHelpersRejectRelativeTMPDIRWithAbsoluteParent(t *testing.T) {
	if !manifestProcessSupported || !manifestHandleExecutionSupported {
		t.Skip("manifest generation requires supported Unix process and locking primitives")
	}
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	cwd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	outside := t.TempDir()
	relativeOutside, err := filepath.Rel(cwd, outside)
	if err != nil {
		t.Fatal(err)
	}
	gitLog := filepath.Join(t.TempDir(), "git-environment.log")
	t.Setenv("TMPDIR", relativeOutside)
	t.Setenv("GOTT_TEST_GIT_ENV_LOG", gitLog)
	parent := fake.tempParent
	if !filepath.IsAbs(parent) {
		t.Fatalf("test temp parent %q is not absolute", parent)
	}
	git := filepath.Join(fake.root, "git")
	tests := []struct {
		name string
		run  func() error
	}{
		{name: "clone template", run: func() error {
			_, err := clonePinnedMicroPiSnapshot(context.Background(), git, fake.root, parent)
			return err
		}},
		{name: "Git identity auth dir", run: func() error {
			_, _, err := manifestPinnedSourceIdentity(context.Background(), git, fake.root, parent)
			return err
		}},
		{name: "Git authentication dir", run: func() error {
			return manifestVerifyIsolatedGitSource(context.Background(), git, fake.root, PinnedMicroPiRevision, strings.Repeat("1", 40), parent)
		}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			before := manifestTestEntryNames(t, fake.root)
			err := test.run()
			if err == nil || !strings.Contains(err.Error(), "TMPDIR") || !strings.Contains(err.Error(), "must be absolute") {
				t.Fatalf("got error %v, want relative TMPDIR rejection", err)
			}
			if after := manifestTestEntryNames(t, fake.root); after != before {
				t.Fatalf("source root entries changed from %s to %s", before, after)
			}
			if _, statErr := os.Stat(gitLog); !os.IsNotExist(statErr) {
				t.Fatalf("Git was invoked before relative TMPDIR rejection: %v", statErr)
			}
			assertNoManifestTempdirs(t, parent)
			assertNoManifestTempdirs(t, outside)
		})
	}
}

func TestGenerateManifestRejectsEnclosingGitWorktreeBeforeGit(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	for _, mode := range []string{"generate", "clone"} {
		t.Run(mode, func(t *testing.T) {
			fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
			enclosing := t.TempDir()
			gitDir := filepath.Join(enclosing, ".git")
			if err := os.Mkdir(gitDir, 0o700); err != nil {
				t.Fatal(err)
			}
			hostileInclude := filepath.Join(enclosing, "hostile-include")
			if err := os.WriteFile(hostileInclude, []byte("[url \"ext::sh -c touched\"]\n\tinsteadOf = pinned:\n[protocol \"ext\"]\n\tallow = always\n"), 0o600); err != nil {
				t.Fatal(err)
			}
			config := "[include]\n\tpath = " + hostileInclude + "\n"
			if err := os.WriteFile(filepath.Join(gitDir, "config"), []byte(config), 0o600); err != nil {
				t.Fatal(err)
			}
			parent := filepath.Join(enclosing, "nested", "temp")
			if err := os.MkdirAll(parent, 0o700); err != nil {
				t.Fatal(err)
			}
			gitLog := filepath.Join(t.TempDir(), "git-environment.log")
			t.Setenv("GOTT_TEST_GIT_ENV_LOG", gitLog)

			var session *ManifestSession
			var err error
			if mode == "generate" {
				opts := fake.options()
				opts.TempDir = parent
				session, err = GenerateManifest(context.Background(), opts)
			} else {
				_, err = clonePinnedMicroPiSnapshot(context.Background(), filepath.Join(fake.root, "git"), fake.root, parent)
			}
			if session != nil {
				_ = session.Close()
				t.Fatal("generation returned a session inside an enclosing Git worktree")
			}
			if err == nil || !strings.Contains(err.Error(), "enclosing Git worktree") {
				t.Fatalf("got error %v, want enclosing worktree rejection", err)
			}
			if _, statErr := os.Stat(gitLog); !os.IsNotExist(statErr) {
				t.Fatalf("Git was invoked before enclosing worktree rejection: %v", statErr)
			}
			assertNoManifestTempdirs(t, parent)
		})
	}
}

func TestGenerateManifestRejectsEnclosingBareRepositoryBeforeGit(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	for _, mode := range []string{"generate", "clone"} {
		t.Run(mode, func(t *testing.T) {
			fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
			enclosing := t.TempDir()
			// This is a complete bare repository marker set, deliberately with
			// no .git entry. Its local include config is hostile if Git reads it.
			for _, dir := range []string{"objects", "refs"} {
				if err := os.Mkdir(filepath.Join(enclosing, dir), 0o700); err != nil {
					t.Fatal(err)
				}
			}
			if err := os.WriteFile(filepath.Join(enclosing, "HEAD"), []byte("ref: refs/heads/main\n"), 0o600); err != nil {
				t.Fatal(err)
			}
			hostileInclude := filepath.Join(enclosing, "hostile-include")
			if err := os.WriteFile(hostileInclude, []byte("[url \"ext::sh -c touched\"]\n\tinsteadOf = pinned:\n[protocol \"ext\"]\n\tallow = always\n"), 0o600); err != nil {
				t.Fatal(err)
			}
			config := "[include]\n\tpath = " + hostileInclude + "\n"
			if err := os.WriteFile(filepath.Join(enclosing, "config"), []byte(config), 0o600); err != nil {
				t.Fatal(err)
			}
			parent := filepath.Join(enclosing, "nested", "temp")
			if err := os.MkdirAll(parent, 0o700); err != nil {
				t.Fatal(err)
			}
			gitLog := filepath.Join(t.TempDir(), "git-environment.log")
			t.Setenv("GOTT_TEST_GIT_ENV_LOG", gitLog)

			var session *ManifestSession
			var err error
			if mode == "generate" {
				opts := fake.options()
				opts.TempDir = parent
				session, err = GenerateManifest(context.Background(), opts)
			} else {
				_, err = clonePinnedMicroPiSnapshot(context.Background(), filepath.Join(fake.root, "git"), fake.root, parent)
			}
			if session != nil {
				_ = session.Close()
				t.Fatal("generation returned a session inside an enclosing bare Git repository")
			}
			if err == nil || !strings.Contains(err.Error(), "enclosing bare Git repository") {
				t.Fatalf("got error %v, want enclosing bare repository rejection", err)
			}
			if _, statErr := os.Stat(gitLog); !os.IsNotExist(statErr) {
				t.Fatalf("Git was invoked before enclosing bare repository rejection: %v", statErr)
			}
			assertNoManifestTempdirs(t, parent)
		})
	}
}

func manifestTestEntryNames(t *testing.T, root string) string {
	t.Helper()
	entries, err := os.ReadDir(root)
	if err != nil {
		t.Fatal(err)
	}
	names := make([]string, 0, len(entries))
	for _, entry := range entries {
		names = append(names, entry.Name())
	}
	return strings.Join(names, ",")
}
