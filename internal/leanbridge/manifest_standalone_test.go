// Synthetic fixture — mechanics only; not production verification
package leanbridge

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestManifestLeanVersionRequiresExactToken(t *testing.T) {
	valid := []string{
		"Lean (version 4.37.0)",
		"Lean (version 4.37.0)\n",
		"Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit abc, Release)",
		"Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit abc, Release)\n",
		"Lean (version 4.37.0, ~)",
	}
	for _, output := range valid {
		if !manifestLeanVersionMatches(output) {
			t.Errorf("exact pinned version %q was rejected", output)
		}
	}
	invalid := []string{
		"Lean (version 4.37.0.1, x86_64-unknown-linux-gnu)",
		"Lean (version 4.37.0.0)",
		"Lean (version 4.37.0-rc1)",
		"Lean (version 4.37.0 Suffix)",
		"Lean (version 4.37.0) trailing",
		"prefix Lean (version 4.37.0)",
		" Lean (version 4.37.0)",
		"Lean (version 4.37.0) ",
		"Lean (version 4.37.0)\r\n",
		"Lean (version 4.37.0)\n\n",
		"Lean (version 4.37.0)\nextra output",
		"Lean (version 4.37.0)\nLean (version 4.37.1)",
		"Lean (version 4.37.0)\nLean (version 4.37.0)\n",
		"Lean (version 4.37.0, x86_64-unknown-linux-gnu)\nLean (version 4.37.0)",
		"Lean (version 4.37.0, forged Lean (version 4.37.1))",
		"Lean (version 4.37.0, x86\x7f)",
		"Lean (version 4.37.0, x86\u0085)",
		"Lean (version 4.37.0, x86\u2028)",
		"Lean (version 4.37.0, x86\u2029)",
		"Lean (version 4.37.0, café)",
	}
	for _, output := range invalid {
		if manifestLeanVersionMatches(output) {
			t.Errorf("non-exact or malformed version %q was accepted", output)
		}
	}
	for b := 0; b < 0x20; b++ {
		output := "Lean (version 4.37.0, x86" + string(rune(b)) + ")"
		if manifestLeanVersionMatches(output) {
			t.Errorf("version containing C0 control byte %#02x was accepted", b)
		}
	}
}

func TestManifestCommandRejectsMissingIdentityWithoutStartingProcess(t *testing.T) {
	if !manifestProcessSupported || !manifestHandleExecutionSupported {
		t.Skip("identity-bound process execution requires supported Unix primitives")
	}
	dir := t.TempDir()
	marker := filepath.Join(dir, "process-started")
	executable := filepath.Join(dir, "tool")
	script := "#!/bin/sh\nprintf started > \"" + marker + "\"\n"
	if err := os.WriteFile(executable, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	_, _, err := runManifestCommandWithIdentity(context.Background(), executable, nil, dir, nil)
	if err == nil || !strings.Contains(err.Error(), "no inspected executable identity") {
		t.Fatalf("got error %v, want missing identity rejection", err)
	}
	if _, statErr := os.Stat(marker); !os.IsNotExist(statErr) {
		t.Fatalf("command started without an inspected identity: %v", statErr)
	}
}

func TestManifestSafeElanHomeRejectsBasicUnsafePaths(t *testing.T) {
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	safe := filepath.Join(dir, "safe")
	if err := os.Mkdir(safe, 0o700); err != nil {
		t.Fatal(err)
	}
	if _, err := manifestCheckedElanHome(safe); err != nil {
		t.Fatalf("safe ELAN_HOME %q rejected: %v", safe, err)
	}
	got, err := manifestSafeElanHome(safe)
	if err != nil {
		t.Fatalf("manifestSafeElanHome rejected safe ELAN_HOME %q: %v", safe, err)
	}
	if got != safe {
		t.Fatalf("safe ELAN_HOME %q became %q", safe, got)
	}
	regularFile := filepath.Join(dir, "regular-file")
	if err := os.WriteFile(regularFile, []byte("not a directory"), 0o600); err != nil {
		t.Fatal(err)
	}
	for _, value := range []string{
		os.DevNull,
		"relative-elan",
		filepath.Join(dir, "missing"),
		regularFile,
		dir + string(os.PathSeparator) + "." + string(os.PathSeparator) + "safe",
	} {
		got, err := manifestSafeElanHome(value)
		if err == nil {
			t.Errorf("unsafe ELAN_HOME %q returned success %q without a validation error", value, got)
		}
		t.Setenv("ELAN_HOME", value)
		env, envErr := manifestToolEnvironment()
		if envErr == nil || !strings.Contains(envErr.Error(), "ELAN_HOME") {
			t.Errorf("manifestToolEnvironment accepted unsafe ELAN_HOME %q: %v", value, envErr)
		}
		if got, ok := manifestEnvironmentValue(env, "ELAN_HOME"); ok && got != "" {
			t.Errorf("unsafe ELAN_HOME %q reached the environment as %q", value, got)
		}
	}
}

func TestManifestSafeElanHomeRejectsSymlinkPaths(t *testing.T) {
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	target := filepath.Join(dir, "target")
	if err := os.Mkdir(target, 0o700); err != nil {
		t.Fatal(err)
	}
	if err := os.Mkdir(filepath.Join(target, "elan"), 0o700); err != nil {
		t.Fatal(err)
	}
	link := filepath.Join(dir, "link")
	if err := os.Symlink(target, link); err != nil {
		t.Skipf("symlink fixture unavailable: %v", err)
	}
	for _, value := range []string{link, filepath.Join(link, "elan")} {
		got, err := manifestSafeElanHome(value)
		if err == nil {
			t.Errorf("symlink ELAN_HOME %q returned %q without a validation error", value, got)
		}
	}
}

func TestManifestCanonicalTempParentRejectsRelativeTMPDIR(t *testing.T) {
	cwd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	outside := t.TempDir()
	relativeOutside, err := filepath.Rel(cwd, outside)
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("TMPDIR", relativeOutside)
	parent := t.TempDir()
	if !filepath.IsAbs(parent) {
		t.Fatalf("test temp parent %q is not absolute", parent)
	}
	_, err = manifestCanonicalTempParent(parent)
	if err == nil || !strings.Contains(err.Error(), "TMPDIR") || !strings.Contains(err.Error(), "must be absolute") {
		t.Fatalf("got error %v, want relative TMPDIR rejection", err)
	}
	if _, statErr := os.Stat(outside); statErr != nil {
		t.Fatalf("outside fixture changed during rejection: %v", statErr)
	}
}

func TestManifestBoundCommandRejectsContentReplacement(t *testing.T) {
	if !manifestProcessSupported || !manifestHandleExecutionSupported || !manifestFileNoFollowSupported {
		t.Skip("manifest commands require supported no-follow and identity-bound process primitives")
	}
	dir := t.TempDir()
	lean := filepath.Join(dir, "lean")
	if err := os.WriteFile(lean, []byte("#!/bin/sh\nexit 0\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	identity, err := manifestExecutableIdentityFor(lean)
	if err != nil {
		t.Fatal(err)
	}
	oldHook := manifestExecutableTestHook
	manifestExecutableTestHook = func(path string) {
		if path != lean {
			return
		}
		// Truncate the existing regular file while preserving its inode.
		if err := os.WriteFile(lean, []byte("#!/bin/sh\nexit 1\n"), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	t.Cleanup(func() { manifestExecutableTestHook = oldHook })
	_, _, err = runManifestCommandWithIdentity(context.Background(), lean, &identity, dir, []string{"PATH=" + dir})
	if err == nil || !strings.Contains(err.Error(), "content hash changed") {
		t.Fatalf("got error %v, want bound content-hash rejection", err)
	}
}

func TestManifestCloseRetriesPartialRemoval(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "artifact"), []byte("data"), 0o600); err != nil {
		t.Fatal(err)
	}
	attempts := 0
	session := &restartCapManifestSession{
		dir: dir,
		removeAll: func(path string) error {
			attempts++
			if attempts == 1 {
				return fmt.Errorf("injected partial removal")
			}
			return os.RemoveAll(path)
		},
	}
	if err := session.Close(); err == nil {
		t.Fatal("first Close hid an injected removal failure")
	}
	if _, err := session.Bytes(); err == nil {
		t.Fatal("Bytes succeeded after a failed Close")
	}
	if err := session.Close(); err != nil {
		t.Fatalf("retrying Close: %v", err)
	}
	if attempts != 2 {
		t.Fatalf("removal attempts = %d, want 2", attempts)
	}
	if _, err := os.Stat(dir); !os.IsNotExist(err) {
		t.Fatalf("session directory remains after successful retry: %v", err)
	}
	if err := session.Close(); err != nil {
		t.Fatalf("idempotent Close after retry: %v", err)
	}
}

func TestCanonicalManifestRepoRootAcceptsSymlink(t *testing.T) {
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	alias := filepath.Join(t.TempDir(), "canonical-root-alias")
	if err := os.Symlink(dir, alias); err != nil {
		t.Skipf("symlink fixture unavailable: %v", err)
	}
	got, err := canonicalManifestRepoRoot(alias)
	if err != nil {
		t.Fatalf("canonical root rejected a valid alias: %v", err)
	}
	if got != dir {
		t.Fatalf("canonical root = %q, want %q", got, dir)
	}
}
