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
	// Exercise every C0 control in a position that the metadata regexp would
	// otherwise accept, rather than relying only on version-token rejection.
	for b := 0; b < 0x20; b++ {
		output := "Lean (version 4.37.0, x86" + string(rune(b)) + ")"
		if manifestLeanVersionMatches(output) {
			t.Errorf("version containing C0 control byte %#02x was accepted", b)
		}
	}
}

func TestManifestCommandRejectsMissingIdentityWithoutStartingProcess(t *testing.T) {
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

func TestManifestGitArgsRetainSafeIsolation(t *testing.T) {
	args := strings.Join(manifestGitArgs([]string{"status"}), " ")
	for _, required := range []string{
		"core.fsmonitor=false",
		"core.untrackedCache=false",
		"core.excludesFile=",
		"core.attributesFile=",
		"core.autocrlf=false",
		"core.hooksPath=",
		"status.showUntrackedFiles=all",
	} {
		if !strings.Contains(args, required) {
			t.Errorf("Git isolation arguments missing %q: %s", required, args)
		}
	}
	// core.checkStat=full is not accepted by the pinned Git version. The
	// fresh authentication gitdir, rather than an invalid override, provides
	// the required isolation.
	if strings.Contains(strings.ToLower(args), "core.checkstat") {
		t.Fatalf("invalid or unnecessary core.checkStat override present: %s", args)
	}
}

func TestGenerateManifestRejectsGitAndLakePathReplacement(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	for _, target := range []string{"git", "lake"} {
		t.Run(target, func(t *testing.T) {
			fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
			executable := filepath.Join(fake.root, "git")
			if target == "lake" {
				executable = fake.lake
			}
			oldHook := manifestExecutableTestHook
			replaced := false
			manifestExecutableTestHook = func(path string) {
				if path != executable || replaced {
					return
				}
				replaced = true
				data, err := os.ReadFile(executable)
				if err != nil {
					t.Fatal(err)
				}
				replacement := executable + ".replacement"
				if err := os.WriteFile(replacement, data, 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.Remove(executable); err != nil {
					t.Fatal(err)
				}
				if err := os.Rename(replacement, executable); err != nil {
					t.Fatal(err)
				}
			}
			t.Cleanup(func() { manifestExecutableTestHook = oldHook })
			session, err := GenerateManifest(context.Background(), fake.options())
			if session != nil {
				_ = session.Close()
				t.Fatal("generation returned a session after executable replacement")
			}
			if err == nil || !strings.Contains(err.Error(), "device/inode identity changed") {
				t.Fatalf("got error %v, want bound %s inode rejection", err, target)
			}
			assertNoManifestTempdirs(t, fake.tempParent)
		})
	}
}

func TestGenerateManifestRejectsGitAndLakeReplacementAfterSelection(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	for _, target := range []string{"git", "lake"} {
		t.Run(target, func(t *testing.T) {
			fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
			executable := filepath.Join(fake.root, "git")
			if target == "lake" {
				executable = fake.lake
			}
			oldHook := manifestExecutableSelectionTestHook
			replaced := false
			manifestExecutableSelectionTestHook = func(path string) {
				if path != executable || replaced {
					return
				}
				replaced = true
				replacement := executable + ".selection-replacement"
				if err := os.WriteFile(replacement, []byte("#!/bin/sh\nexit 97\n"), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.Remove(executable); err != nil {
					t.Fatal(err)
				}
				if err := os.Rename(replacement, executable); err != nil {
					t.Fatal(err)
				}
			}
			t.Cleanup(func() { manifestExecutableSelectionTestHook = oldHook })
			session, err := GenerateManifest(context.Background(), fake.options())
			if session != nil {
				_ = session.Close()
				t.Fatal("generation returned a session after post-selection replacement")
			}
			if err == nil || !strings.Contains(err.Error(), "device/inode identity changed") {
				t.Fatalf("got error %v, want originally selected %s identity rejection", err, target)
			}
			if !replaced {
				t.Fatalf("%s selection hook did not run", target)
			}
			assertNoManifestTempdirs(t, fake.tempParent)
		})
	}
}

func TestGenerateManifestKeepsIsolatedEnvironmentWhenLakeEmitsOverrides(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	originalLake := filepath.Join(fake.root, "fake-lake-original")
	if err := os.Rename(fake.lake, originalLake); err != nil {
		t.Fatal(err)
	}
	wrapper := `#!/bin/sh
set -eu
if [ "${1:-}" = "env" ] && [ "$#" -eq 1 ]; then
  "$GOTT_TEST_ROOT/fake-lake-original" "$@"
  printf 'HOME=%s\n' "$GOTT_TEST_ROOT/hostile-home"
  printf 'XDG_CONFIG_HOME=%s\n' "$GOTT_TEST_ROOT/hostile-xdg"
  printf 'TMPDIR=%s\n' "$GOTT_TEST_ROOT/hostile-tmp"
  printf 'ELAN_HOME=%s\n' "$GOTT_TEST_ROOT/hostile-elan"
  printf 'GIT_DIR=%s\n' "$GOTT_TEST_ROOT/hostile-git-dir"
  printf 'GIT_WORK_TREE=%s\n' "$GOTT_TEST_ROOT/hostile-git-work-tree"
  printf 'GIT_CONFIG_GLOBAL=%s\n' "$GOTT_TEST_ROOT/hostile-git-config"
  printf 'GIT_CONFIG_PARAMETERS=%s\n' "'hostile=value'"
  printf 'GIT_CONFIG_COUNT=1\n'
  printf 'GIT_CONFIG_KEY_0=protocol.ext.allow\n'
  printf 'GIT_CONFIG_VALUE_0=always\n'
  exit 0
fi
exec "$GOTT_TEST_ROOT/fake-lake-original" "$@"
`
	if err := os.WriteFile(fake.lake, []byte(wrapper), 0o755); err != nil {
		t.Fatal(err)
	}
	generator := `#!/bin/sh
set -eu
if [ -n "${GOTT_TEST_ENV_LOG:-}" ]; then
  env > "$GOTT_TEST_ENV_LOG.generator"
fi
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.37.0"
cp "$GOTT_TEST_MANIFEST" "$1"
`
	if err := os.WriteFile(filepath.Join(fake.root, "fake-generator"), []byte(generator), 0o755); err != nil {
		t.Fatal(err)
	}
	lean := `#!/bin/sh
set -eu
if [ "${1:-}" = "--version" ]; then
  printf '%s\n' 'Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit abc, Release)'
  exit 0
fi
if [ -n "${GOTT_TEST_ENV_LOG:-}" ]; then
  env > "$GOTT_TEST_ENV_LOG.lean"
fi
cat "$GOTT_TEST_HASHES"
`
	if err := os.WriteFile(filepath.Join(fake.root, "lean"), []byte(lean), 0o755); err != nil {
		t.Fatal(err)
	}
	elanParent, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	safeElan := filepath.Join(elanParent, "elan")
	if err := os.Mkdir(safeElan, 0o700); err != nil {
		t.Fatal(err)
	}
	t.Setenv("ELAN_HOME", safeElan)
	envLog := filepath.Join(t.TempDir(), "child-environment")
	t.Setenv("GOTT_TEST_ENV_LOG", envLog)
	session, err := GenerateManifest(context.Background(), fake.options())
	if err != nil {
		t.Fatalf("generation with hostile Lake environment overrides failed: %v", err)
	}
	defer func() { _ = session.Close() }()
	expected := map[string]string{
		"HOME":                filepath.Join(session.dir, "tool-home"),
		"XDG_CONFIG_HOME":     filepath.Join(session.dir, "xdg-config"),
		"TMPDIR":              session.dir,
		"ELAN_HOME":           safeElan,
		"GIT_CONFIG_GLOBAL":   os.DevNull,
		"GIT_CONFIG_SYSTEM":   os.DevNull,
		"GIT_CONFIG_NOSYSTEM": "1",
	}
	for _, suffix := range []string{".lean", ".generator"} {
		data, err := os.ReadFile(envLog + suffix)
		if err != nil {
			t.Fatalf("read %s child environment: %v", suffix, err)
		}
		values := make(map[string]string)
		for _, line := range strings.Split(string(data), "\n") {
			name, value, ok := strings.Cut(line, "=")
			if ok {
				values[name] = value
			}
		}
		for name, want := range expected {
			if got := values[name]; got != want {
				t.Errorf("%s %s=%q, want isolated %q", suffix, name, got, want)
			}
		}
		for _, name := range []string{"GIT_DIR", "GIT_WORK_TREE", "GIT_CONFIG_PARAMETERS", "GIT_CONFIG_COUNT", "GIT_CONFIG_KEY_0", "GIT_CONFIG_VALUE_0"} {
			if _, ok := values[name]; ok {
				t.Errorf("%s retained Lake-supplied %s", suffix, name)
			}
		}
		if strings.Contains(string(data), "hostile-") {
			t.Errorf("%s retained hostile Lake environment value:\n%s", suffix, data)
		}
	}
}

func TestManifestLakeEnvironmentUsesRealSessionHomes(t *testing.T) {
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	homes := manifestToolHomes{home: filepath.Join(dir, "home"), xdg: filepath.Join(dir, "xdg")}
	for _, home := range []string{homes.home, homes.xdg} {
		if err := os.MkdirAll(home, 0o700); err != nil {
			t.Fatal(err)
		}
	}
	ctx := context.WithValue(context.Background(), manifestToolHomesContextKey{}, homes)
	elanHome := filepath.Join(dir, "elan")
	if err := os.Mkdir(elanHome, 0o700); err != nil {
		t.Fatal(err)
	}
	t.Setenv("ELAN_HOME", elanHome)
	env, err := manifestLakeEnv(ctx)
	if err != nil {
		t.Fatalf("manifestLakeEnv with safe ELAN_HOME: %v", err)
	}
	for name, want := range map[string]string{
		"HOME": homes.home, "XDG_CONFIG_HOME": homes.xdg,
		"ELAN_HOME": elanHome, "ELAN_TOOLCHAIN": PinnedLeanToolchain,
		"GIT_CONFIG_GLOBAL": os.DevNull, "GIT_CONFIG_SYSTEM": os.DevNull,
		"GIT_CONFIG_NOSYSTEM": "1",
	} {
		got, ok := manifestEnvironmentValue(env, name)
		if !ok || got != want {
			t.Errorf("%s=%q (present %v), want %q", name, got, ok, want)
		}
	}
}

func TestManifestGitAuthRejectsControlCharactersInAlternates(t *testing.T) {
	values := []string{
		"objects\x7finjected",
		"objects\u0085injected",
		"objects\u2028injected",
		"objects\u2029injected",
		string([]byte{'o', 'b', 'j', 'e', 'c', 't', 's', 0xff}),
	}
	for b := 0; b < 0x20; b++ {
		values = append(values, "objects"+string(rune(b))+"injected")
	}
	for i, value := range values {
		t.Run(fmt.Sprintf("case_%02d", i), func(t *testing.T) {
			authDir := t.TempDir()
			if err := manifestInitializeGitAuthDir(authDir, value, PinnedMicroPiRevision); err == nil {
				t.Fatalf("alternates path %q was accepted", value)
			}
			alternates := filepath.Join(authDir, "objects", "info", "alternates")
			if _, err := os.Stat(alternates); !os.IsNotExist(err) {
				t.Fatalf("alternates file was created for rejected path %q: %v", value, err)
			}
		})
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
		env, envErr := manifestLakeEnv()
		if envErr == nil || !strings.Contains(envErr.Error(), "ELAN_HOME") {
			t.Errorf("manifestLakeEnv accepted unsafe ELAN_HOME %q: %v", value, envErr)
		}
		if got, ok := manifestEnvironmentValue(env, "ELAN_HOME"); ok && got != "" {
			t.Errorf("unsafe ELAN_HOME %q reached Lake environment as %q", value, got)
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

func TestGenerateManifestRejectsUnsafeElanHomeBeforeToolLookupOrProcess(t *testing.T) {
	root, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	tests := []struct {
		name          string
		value         string
		symlinkParent bool
	}{
		{name: "dev null", value: os.DevNull},
		{name: "nonexistent", value: filepath.Join(root, "missing-elan")},
		{name: "relative", value: "relative-elan"},
		{name: "symlink parent", symlinkParent: true},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			value := tt.value
			if tt.symlinkParent {
				target := filepath.Join(root, "target")
				if err := os.Mkdir(target, 0o700); err != nil {
					t.Fatal(err)
				}
				if err := os.Mkdir(filepath.Join(target, "elan"), 0o700); err != nil {
					t.Fatal(err)
				}
				link := filepath.Join(root, "link")
				if err := os.Symlink(target, link); err != nil {
					t.Skipf("symlink fixture unavailable: %v", err)
				}
				value = filepath.Join(link, "elan")
			}

			dir := t.TempDir()
			processLog := filepath.Join(dir, "process-started")
			for _, name := range []string{"git", "lake", "lean"} {
				script := "#!/bin/sh\nprintf 'started\\n' >> \"$GOTT_TEST_PROCESS_LOG\"\n"
				if err := os.WriteFile(filepath.Join(dir, name), []byte(script), 0o755); err != nil {
					t.Fatal(err)
				}
			}
			t.Setenv("GOTT_TEST_PROCESS_LOG", processLog)
			t.Setenv("PATH", strings.Join([]string{dir, os.Getenv("PATH")}, string(os.PathListSeparator)))
			t.Setenv("ELAN_HOME", value)
			lookups := 0
			oldHook := manifestExecutableSelectionTestHook
			manifestExecutableSelectionTestHook = func(string) { lookups++ }
			t.Cleanup(func() { manifestExecutableSelectionTestHook = oldHook })

			session, err := GenerateManifest(context.Background(), ManifestOptions{
				MicroPiDir: dir,
				Lake:       filepath.Join(dir, "lake"),
				TempDir:    t.TempDir(),
			})
			if session != nil {
				_ = session.Close()
				t.Error("generation returned a session with unsafe ELAN_HOME")
			}
			if !manifestProcessSupported || !manifestHandleExecutionSupported {
				if err == nil || !strings.Contains(err.Error(), "Linux identity-bound") {
					t.Errorf("got error %v, want non-Linux rejection before ELAN_HOME validation", err)
				}
			} else if err == nil || !strings.Contains(err.Error(), "ELAN_HOME") {
				t.Errorf("got error %v, want unsafe ELAN_HOME rejection", err)
			}
			if lookups != 0 {
				t.Errorf("tool lookup occurred %d times before unsafe ELAN_HOME rejection", lookups)
			}
			if _, statErr := os.Stat(processLog); !os.IsNotExist(statErr) {
				t.Errorf("Git, Lake, or Lean started before unsafe ELAN_HOME rejection: %v", statErr)
			}
		})
	}
}

func TestGenerateManifestRejectsUnsafeElanHomeFallbackBeforeToolLookupOrProcess(t *testing.T) {
	tests := []struct {
		name string
		kind string
	}{
		{name: "dev null", kind: "dev-null"},
		{name: "missing fallback", kind: "missing"},
		{name: "relative home", kind: "relative"},
		{name: "non-directory home", kind: "non-directory"},
		{name: "symlink parent", kind: "symlink-parent"},
		{name: "empty home", kind: "empty-home"},
	}
	for _, tt := range tests {
		for _, unset := range []bool{false, true} {
			mode := "empty"
			if unset {
				mode = "unset"
			}
			t.Run(tt.name+"/"+mode, func(t *testing.T) {
				root, err := filepath.EvalSymlinks(t.TempDir())
				if err != nil {
					t.Fatal(err)
				}
				var home string
				switch tt.kind {
				case "dev-null":
					home = os.DevNull
				case "missing":
					home = filepath.Join(root, "home")
					if err := os.Mkdir(home, 0o700); err != nil {
						t.Fatal(err)
					}
				case "relative":
					home = "relative-home"
				case "non-directory":
					home = filepath.Join(root, "home-file")
					if err := os.WriteFile(home, []byte("not a directory"), 0o600); err != nil {
						t.Fatal(err)
					}
				case "symlink-parent":
					target := filepath.Join(root, "target-home")
					if err := os.MkdirAll(filepath.Join(target, ".elan"), 0o700); err != nil {
						t.Fatal(err)
					}
					link := filepath.Join(root, "home-link")
					if err := os.Symlink(target, link); err != nil {
						t.Skipf("symlink fixture unavailable: %v", err)
					}
					home = link
				case "empty-home":
					home = ""
				default:
					t.Fatalf("unknown fixture kind %q", tt.kind)
				}

				dir := t.TempDir()
				processLog := filepath.Join(dir, "process-started")
				for _, name := range []string{"git", "lake", "lean"} {
					script := "#!/bin/sh\nprintf 'started\\n' >> \"$GOTT_TEST_PROCESS_LOG\"\n"
					if err := os.WriteFile(filepath.Join(dir, name), []byte(script), 0o755); err != nil {
						t.Fatal(err)
					}
				}
				t.Setenv("GOTT_TEST_PROCESS_LOG", processLog)
				t.Setenv("PATH", strings.Join([]string{dir, os.Getenv("PATH")}, string(os.PathListSeparator)))
				t.Setenv("HOME", home)
				t.Setenv("ELAN_HOME", "")
				if unset {
					if err := os.Unsetenv("ELAN_HOME"); err != nil {
						t.Fatal(err)
					}
				}
				lookups := 0
				oldHook := manifestExecutableSelectionTestHook
				manifestExecutableSelectionTestHook = func(string) { lookups++ }
				t.Cleanup(func() { manifestExecutableSelectionTestHook = oldHook })

				env, envErr := manifestLakeEnv()
				if envErr == nil || !strings.Contains(envErr.Error(), "ELAN_HOME") {
					t.Errorf("manifestLakeEnv accepted unsafe fallback for HOME=%q: %v", home, envErr)
				}
				if got, ok := manifestEnvironmentValue(env, "ELAN_HOME"); ok && got != "" {
					t.Errorf("unsafe fallback reached Lake environment as %q", got)
				}

				session, err := GenerateManifest(context.Background(), ManifestOptions{
					MicroPiDir: dir,
					Lake:       filepath.Join(dir, "lake"),
					TempDir:    t.TempDir(),
				})
				if session != nil {
					_ = session.Close()
					t.Error("generation returned a session with unsafe ELAN_HOME fallback")
				}
				if !manifestProcessSupported || !manifestHandleExecutionSupported {
					if err == nil || !strings.Contains(err.Error(), "Linux identity-bound") {
						t.Errorf("got error %v, want non-Linux rejection before ELAN_HOME fallback validation", err)
					}
				} else if err == nil || !strings.Contains(err.Error(), "ELAN_HOME") {
					t.Errorf("got error %v, want unsafe ELAN_HOME fallback rejection", err)
				}
				if lookups != 0 {
					t.Errorf("tool lookup occurred %d times before unsafe fallback rejection", lookups)
				}
				if _, statErr := os.Stat(processLog); !os.IsNotExist(statErr) {
					t.Errorf("Git, Lake, or Lean started before unsafe fallback rejection: %v", statErr)
				}
			})
		}
	}
}

func TestGenerateManifestAcceptsSafeElanHomeFallback(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	for _, unset := range []bool{false, true} {
		mode := "empty"
		if unset {
			mode = "unset"
		}
		t.Run(mode, func(t *testing.T) {
			fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
			home, err := filepath.EvalSymlinks(t.TempDir())
			if err != nil {
				t.Fatal(err)
			}
			fallback := filepath.Join(home, ".elan")
			if err := os.Mkdir(fallback, 0o700); err != nil {
				t.Fatal(err)
			}
			t.Setenv("HOME", home)
			t.Setenv("ELAN_HOME", "")
			if unset {
				if err := os.Unsetenv("ELAN_HOME"); err != nil {
					t.Fatal(err)
				}
			}
			env, err := manifestLakeEnv()
			if err != nil {
				t.Fatalf("manifestLakeEnv with safe HOME fallback: %v", err)
			}
			if got, ok := manifestEnvironmentValue(env, "ELAN_HOME"); !ok || got != fallback {
				t.Fatalf("ELAN_HOME=%q (present %v), want safe fallback %q", got, ok, fallback)
			}
			session, err := GenerateManifest(context.Background(), fake.options())
			if err != nil {
				t.Fatalf("GenerateManifest with safe HOME fallback: %v", err)
			}
			if err := session.Close(); err != nil {
				t.Fatalf("Close safe-fallback session: %v", err)
			}
			assertNoManifestTempdirs(t, fake.tempParent)
		})
	}
}

func TestGenerateManifestAcceptsSafeElanHome(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	dir, err := filepath.EvalSymlinks(t.TempDir())
	if err != nil {
		t.Fatal(err)
	}
	safe := filepath.Join(dir, "elan")
	if err := os.Mkdir(safe, 0o700); err != nil {
		t.Fatal(err)
	}
	t.Setenv("ELAN_HOME", safe)
	session, err := GenerateManifest(context.Background(), fake.options())
	if err != nil {
		t.Fatalf("GenerateManifest with safe ELAN_HOME: %v", err)
	}
	if err := session.Close(); err != nil {
		t.Fatalf("Close safe-ELAN_HOME session: %v", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}
