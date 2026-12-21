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

func TestGenerateManifestSanitizesGitEnvironment(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	logPath := filepath.Join(fake.root, "git-environment.log")
	t.Setenv("GOTT_TEST_GIT_ENV_LOG", logPath)
	for name, value := range map[string]string{
		"GIT_DIR":                          filepath.Join(fake.root, "attacker-git-dir"),
		"GIT_WORK_TREE":                    filepath.Join(fake.root, "attacker-work-tree"),
		"GIT_INDEX_FILE":                   filepath.Join(fake.root, "attacker-index"),
		"GIT_OBJECT_DIRECTORY":             filepath.Join(fake.root, "attacker-objects"),
		"GIT_ALTERNATE_OBJECT_DIRECTORIES": filepath.Join(fake.root, "attacker-alternates"),
		"GIT_CONFIG_PARAMETERS":            "core.worktree=attacker",
		"GIT_CONFIG_GLOBAL":                filepath.Join(fake.root, "attacker-global-config"),
		"GIT_CONFIG_SYSTEM":                filepath.Join(fake.root, "attacker-system-config"),
		"GIT_CONFIG_NOSYSTEM":              "0",
		"GIT_ATTR_SOURCE":                  "attacker-attributes",
		"GIT_ATTR_NOSYSTEM":                "0",
		"GIT_NO_REPLACE_OBJECTS":           "0",
		"GIT_OPTIONAL_LOCKS":               "1",
		"GIT_TERMINAL_PROMPT":              "1",
		"GIT_SSH_COMMAND":                  "attacker-command",
		"HOME":                             filepath.Join(fake.root, "attacker-home"),
		"XDG_CONFIG_HOME":                  filepath.Join(fake.root, "attacker-xdg"),
	} {
		t.Setenv(name, value)
	}
	session, err := GenerateManifest(context.Background(), fake.options())
	if err != nil {
		t.Fatalf("GenerateManifest with hostile Git environment: %v", err)
	}
	defer session.Close()
	logData, err := os.ReadFile(logPath)
	if err != nil {
		t.Fatal(err)
	}
	required := map[string]string{
		"GIT_CONFIG_GLOBAL": os.DevNull, "GIT_CONFIG_SYSTEM": os.DevNull,
		"GIT_CONFIG_NOSYSTEM": "1", "GIT_ATTR_NOSYSTEM": "1",
		"GIT_NO_REPLACE_OBJECTS": "1", "GIT_OPTIONAL_LOCKS": "0",
		"GIT_TERMINAL_PROMPT": "0",
	}
	seen := make(map[string]bool)
	for _, line := range strings.Split(string(logData), "\n") {
		if line == "" || line == "--- invocation ---" {
			continue
		}
		name, value, ok := strings.Cut(line, "=")
		if !ok {
			continue
		}
		upper := strings.ToUpper(name)
		if upper == "HOME" || upper == "XDG_CONFIG_HOME" {
			if value == "" || value == os.DevNull || !filepath.IsAbs(value) || strings.Contains(value, "attacker-") {
				t.Fatalf("tool home is not a real isolated writable path: %q", line)
			}
			info, statErr := os.Stat(value)
			if statErr != nil || !info.IsDir() {
				t.Fatalf("tool home %q is not a real directory: %v", value, statErr)
			}
			seen[upper] = true
			continue
		}
		if upper == "GIT_ATTR_SOURCE" {
			if value != manifestEmptyTreeID && value != PinnedMicroPiRevision {
				t.Fatalf("unsafe attribute source reached Git: %q", line)
			}
			seen[upper] = true
			continue
		}
		if expected, ok := required[upper]; ok {
			if value != expected {
				t.Fatalf("unsafe isolated setting reached Git: %q, want %s=%s", line, upper, expected)
			}
			seen[upper] = true
			continue
		}
		if upper == "GIT_DIR" || upper == "GIT_INDEX_FILE" {
			if !strings.Contains(value, "gott-manifest-git-auth-") {
				t.Fatalf("non-isolated Git metadata path reached Git: %q", line)
			}
			continue
		}
		if upper == "GIT_WORK_TREE" {
			if value != fake.root && !strings.HasSuffix(value, string(os.PathSeparator)+"micropi-snapshot") {
				t.Fatalf("non-authenticated worktree reached Git: %q", line)
			}
			continue
		}
		if upper == "GIT" || strings.HasPrefix(upper, "GIT_") {
			t.Fatalf("Git-related environment variable reached Git: %q", line)
		}
	}
	for name := range required {
		if !seen[name] {
			t.Errorf("required isolated setting %s was not observed", name)
		}
	}
	for _, name := range []string{"HOME", "XDG_CONFIG_HOME", "GIT_ATTR_SOURCE"} {
		if !seen[name] {
			t.Errorf("required tool/attribute setting %s was not observed", name)
		}
	}
	if err := session.Close(); err != nil {
		t.Fatal(err)
	}
}

func TestGenerateManifestAcceptsCanonicalSymlinkRoot(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	alias := filepath.Join(t.TempDir(), "micropi-alias")
	if err := os.Symlink(fake.root, alias); err != nil {
		t.Fatalf("create repository symlink: %v", err)
	}
	opts := fake.options()
	opts.MicroPiDir = alias
	session, err := GenerateManifest(context.Background(), opts)
	if err != nil {
		t.Fatalf("GenerateManifest through canonical repository symlink: %v", err)
	}
	if err := session.Close(); err != nil {
		t.Fatal(err)
	}
}

func TestGenerateManifestRechecksSnapshotIdentity(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	// Simulate a build changing the snapshot after its initial authentication.
	t.Setenv("GOTT_TEST_CHANGE_REVISION", "1")
	session, err := GenerateManifest(context.Background(), fake.options())
	if session != nil {
		t.Fatal("generation returned a session after snapshot identity changed")
	}
	if err == nil || !strings.Contains(err.Error(), "recheck immutable snapshot identity") {
		t.Fatalf("got error %v, want snapshot identity recheck failure", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

func TestManifestCloseRetriesPartialRemoval(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "artifact"), []byte("data"), 0o600); err != nil {
		t.Fatal(err)
	}
	attempts := 0
	session := &ManifestSession{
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
