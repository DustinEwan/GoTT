//go:build linux

package leanbridge

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/DustinEwan/GoTT/internal/leanbundle"
)

type secureBundleFixture struct {
	t          *testing.T
	base       string
	binDir     string
	elanHome   string
	captureDir string
	leanPath   string
	ops        entrypointRunnerOperations
}

func newSecureBundleFixture(t *testing.T, buildScript func(captureDir string) string) *secureBundleFixture {
	t.Helper()
	raw := t.TempDir()
	base, err := filepath.EvalSymlinks(raw)
	if err != nil {
		t.Fatalf("resolve temp dir: %v", err)
	}
	f := &secureBundleFixture{t: t, base: base}
	f.binDir = filepath.Join(base, "bin")
	f.elanHome = filepath.Join(base, "elan-home")
	f.captureDir = filepath.Join(base, "capture")
	for _, dir := range []string{f.binDir, f.elanHome, f.captureDir} {
		if err := os.Mkdir(dir, 0o700); err != nil {
			t.Fatalf("mkdir %s: %v", dir, err)
		}
		if err := os.Chmod(dir, 0o700); err != nil {
			t.Fatalf("chmod %s: %v", dir, err)
		}
	}
	f.leanPath = filepath.Join(f.binDir, "lean")
	script := buildScript(f.captureDir)
	if err := os.WriteFile(f.leanPath, []byte(script), 0o700); err != nil {
		t.Fatalf("write fake lean: %v", err)
	}
	operations := entrypointRunnerOperationsForProduction()
	pathValue := f.binDir + ":/usr/bin:/bin"
	operations.environ = func() []string {
		return []string{
			"PATH=" + pathValue,
			"ELAN_HOME=" + f.elanHome,
			"ELAN_TOOLCHAIN=caller-unpinned",
			"HOME=/caller/forbidden-home",
			"GOTT_SOURCE_DIR=/caller/forbidden-source",
			"CALLER_SECRET=must-not-leak",
		}
	}
	f.ops = operations
	return f
}

func (f *secureBundleFixture) rewriteLeanScript(t *testing.T, script string) {
	t.Helper()
	if err := os.WriteFile(f.leanPath, []byte(script), 0o700); err != nil {
		t.Fatalf("rewrite fake lean: %v", err)
	}
}

func (f *secureBundleFixture) newRunner(timeout time.Duration) *secureBundleRunner {
	t := f.t
	t.Helper()
	runner, tcb, err := newSecureBundleRunner(bundleRunnerOptions{Timeout: timeout, operations: &f.ops})
	if err != nil {
		t.Fatalf("newSecureBundleRunner: %v", err)
	}
	if runner == nil || tcb == nil {
		t.Fatalf("newSecureBundleRunner returned nil runner or TCB")
	}
	return runner
}

func (f *secureBundleFixture) newWorkspaceRoot(name string, mode os.FileMode) string {
	t := f.t
	t.Helper()
	root := filepath.Join(f.base, name)
	if err := os.Mkdir(root, mode); err != nil {
		t.Fatalf("mkdir workspace root: %v", err)
	}
	if err := os.Chmod(root, mode); err != nil {
		t.Fatalf("chmod workspace root: %v", err)
	}
	return root
}

func (f *secureBundleFixture) environment(root string) []string {
	return []string{
		"ELAN_HOME=" + f.elanHome,
		"ELAN_TOOLCHAIN=" + leanbundle.PinnedLeanToolchain,
		"LEAN_PATH=" + root,
		"PWD=" + root,
	}
}

func (f *secureBundleFixture) versionCommand(root string) leanbundle.Command {
	return leanbundle.Command{
		Path:          f.leanPath,
		Args:          []string{"--version"},
		Env:           f.environment(root),
		Dir:           root,
		WorkspaceRoot: root,
	}
}

func (f *secureBundleFixture) compileCommand(root, sourceName, oleanName string) leanbundle.Command {
	return leanbundle.Command{
		Path: f.leanPath,
		Args: []string{
			"-R", root,
			"-o", filepath.Join(root, oleanName),
			filepath.Join(root, sourceName),
		},
		Env:           f.environment(root),
		Dir:           root,
		WorkspaceRoot: root,
	}
}

func secureBundleShellQuote(value string) string {
	return "'" + strings.ReplaceAll(value, "'", `'\''`) + "'"
}

func secureBundleFakeLeanScript(captureDir string) string {
	return fmt.Sprintf(`#!/bin/sh
capture=%s
if [ "$#" -eq 1 ] && [ "$1" = "--version" ]; then
  /usr/bin/env > "$capture/version.env"
  /bin/pwd -P > "$capture/version.pwd"
  if [ -d /proc/self/fd/4 ]; then
    /usr/bin/readlink /proc/self/fd/4 > "$capture/version.fd4"
  fi
  printf '%%s' 'Lean (version 4.37.0, x86_64-unknown-linux-gnu)'
  exit 0
fi
if [ "$#" -eq 1 ] && [ "$1" = "--stdin" ]; then
  /usr/bin/env > "$capture/audit.env"
  /bin/pwd -P > "$capture/audit.pwd"
  : > "$capture/audit.stdin"
  while IFS= read -r line || [ -n "$line" ]; do
    printf '%%s\n' "$line" >> "$capture/audit.stdin"
    case "$line" in
      "#print axioms "*)
        name=${line#"#print axioms "}
        printf "'%%s' does not depend on any axioms\n" "$name"
        ;;
    esac
  done
  exit 0
fi
if [ "$#" -eq 5 ] && [ "$1" = "-R" ] && [ "$3" = "-o" ]; then
  /usr/bin/env > "$capture/compile.env"
  /bin/pwd -P > "$capture/compile.pwd"
  if [ -d /proc/self/fd/4 ]; then
    /usr/bin/readlink /proc/self/fd/4 > "$capture/compile.fd4"
  fi
  printf '%%s\n' "$@" > "$capture/compile.args"
  /bin/cat "$5" > "$4" || exit 88
  exit 0
fi
exit 97
`, secureBundleShellQuote(captureDir))
}

func readSecureBundleCapture(t *testing.T, path string) string {
	t.Helper()
	data, err := os.ReadFile(path)
	if err != nil {
		t.Fatalf("read capture %s: %v", path, err)
	}
	return strings.TrimSuffix(string(data), "\n")
}

func readSecureBundleEnvCapture(t *testing.T, path string) map[string]string {
	t.Helper()
	text := readSecureBundleCapture(t, path)
	values := make(map[string]string)
	for _, line := range strings.Split(text, "\n") {
		if line == "" {
			continue
		}
		name, value, ok := strings.Cut(line, "=")
		if !ok {
			t.Fatalf("captured environment line %q has no '='", line)
		}
		values[name] = value
	}
	return values
}

func assertSecureBundleChildEnvironment(t *testing.T, f *secureBundleFixture, captured map[string]string) {
	t.Helper()
	want := map[string]string{
		"ELAN_HOME":      f.elanHome,
		"ELAN_TOOLCHAIN": leanbundle.PinnedLeanToolchain,
		"LEAN_PATH":      "/proc/self/fd/4",
		"PWD":            "/proc/self/fd/4",
	}
	if len(captured) != len(want) {
		t.Fatalf("child environment = %v, want exactly %v", captured, want)
	}
	for name, value := range want {
		if captured[name] != value {
			t.Errorf("child %s = %q, want %q", name, captured[name], value)
		}
	}
	for _, forbidden := range []string{"PATH", "HOME", "CALLER_SECRET", "GOTT_SOURCE_DIR"} {
		if _, ok := captured[forbidden]; ok {
			t.Errorf("child environment inherited forbidden variable %s", forbidden)
		}
	}
}

func TestSecureBundleRunnerDiscoveryAndTCB(t *testing.T) {
	f := newSecureBundleFixture(t, secureBundleFakeLeanScript)
	scriptBytes, err := os.ReadFile(f.leanPath)
	if err != nil {
		t.Fatalf("read fake lean: %v", err)
	}
	sum := sha256.Sum256(scriptBytes)
	wantDigest := hex.EncodeToString(sum[:])

	runner, tcb, err := newSecureBundleRunner(bundleRunnerOptions{Timeout: 5 * time.Second, operations: &f.ops})
	if err != nil {
		t.Fatalf("newSecureBundleRunner: %v", err)
	}
	if runner == nil || tcb == nil {
		t.Fatalf("newSecureBundleRunner returned nil runner or TCB")
	}
	if tcb.Runner != secureBundleRunnerName {
		t.Errorf("TCB runner = %q, want %q", tcb.Runner, secureBundleRunnerName)
	}
	if tcb.LeanToolchain != leanbundle.PinnedLeanToolchain {
		t.Errorf("TCB toolchain = %q, want %q", tcb.LeanToolchain, leanbundle.PinnedLeanToolchain)
	}
	if tcb.LeanExecutable != f.leanPath {
		t.Errorf("TCB executable = %q, want %q", tcb.LeanExecutable, f.leanPath)
	}
	if tcb.LeanExecutableSHA256 != wantDigest {
		t.Errorf("TCB executable digest = %q, want %q", tcb.LeanExecutableSHA256, wantDigest)
	}
	if tcb.ELANHome != f.elanHome {
		t.Errorf("TCB ELAN_HOME = %q, want %q", tcb.ELANHome, f.elanHome)
	}
	if !strings.Contains(tcb.WorkspaceBinding, "/proc/self/fd/4") {
		t.Errorf("TCB workspace binding = %q, want fd 4 descriptor binding", tcb.WorkspaceBinding)
	}
	toolchain := runner.Toolchain()
	if toolchain.LeanPath != f.leanPath || toolchain.ELANHome != f.elanHome || toolchain.LeanSHA256 != sum {
		t.Errorf("runner.Toolchain() = %+v, want LeanPath=%q ELANHome=%q digest=%x", toolchain, f.leanPath, f.elanHome, sum)
	}
	if got := runner.TCB(); got != *tcb {
		t.Errorf("runner.TCB() = %+v, want %+v", got, *tcb)
	}

	if _, _, err := newSecureBundleRunner(bundleRunnerOptions{Timeout: -time.Second, operations: &f.ops}); err == nil || !errors.Is(err, ErrUnsupported) {
		t.Fatalf("negative timeout error = %v, want ErrUnsupported", err)
	}
	incomplete := entrypointRunnerOperations{}
	if _, _, err := newSecureBundleRunner(bundleRunnerOptions{operations: &incomplete}); err == nil || !errors.Is(err, ErrUnsupported) {
		t.Fatalf("incomplete operations error = %v, want ErrUnsupported", err)
	}
}

func TestSecureBundleRunnerRunRemapsWorkspaceAndIsolatesEnvironment(t *testing.T) {
	f := newSecureBundleFixture(t, secureBundleFakeLeanScript)
	runner := f.newRunner(5 * time.Second)
	root := f.newWorkspaceRoot("workspace", 0o700)
	ctx := context.Background()

	version := f.versionCommand(root)
	result, err := runner.Run(ctx, version)
	if err != nil {
		t.Fatalf("Run version: %v", err)
	}
	wantVersion := "Lean (version 4.37.0, x86_64-unknown-linux-gnu)"
	if string(result.Stdout) != wantVersion {
		t.Errorf("version stdout = %q, want %q", result.Stdout, wantVersion)
	}
	if len(result.Stderr) != 0 {
		t.Errorf("version stderr = %q, want empty", result.Stderr)
	}
	assertSecureBundleChildEnvironment(t, f, readSecureBundleEnvCapture(t, filepath.Join(f.captureDir, "version.env")))
	if got := readSecureBundleCapture(t, filepath.Join(f.captureDir, "version.pwd")); got != root {
		t.Errorf("version child cwd = %q, want %q", got, root)
	}
	if got := readSecureBundleCapture(t, filepath.Join(f.captureDir, "version.fd4")); got != root {
		t.Errorf("version child fd 4 = %q, want %q", got, root)
	}

	const source = "theorem sample : True := trivial\n"
	if err := os.WriteFile(filepath.Join(root, "Sample.lean"), []byte(source), 0o600); err != nil {
		t.Fatalf("write sample source: %v", err)
	}
	compile := f.compileCommand(root, "Sample.lean", "Sample.olean")
	result, err = runner.Run(ctx, compile)
	if err != nil {
		t.Fatalf("Run compile: %v", err)
	}
	if len(result.Stdout) != 0 || len(result.Stderr) != 0 {
		t.Errorf("compile output stdout=%q stderr=%q, want empty", result.Stdout, result.Stderr)
	}
	assertSecureBundleChildEnvironment(t, f, readSecureBundleEnvCapture(t, filepath.Join(f.captureDir, "compile.env")))
	if got := readSecureBundleCapture(t, filepath.Join(f.captureDir, "compile.pwd")); got != root {
		t.Errorf("compile child cwd = %q, want %q", got, root)
	}
	if got := readSecureBundleCapture(t, filepath.Join(f.captureDir, "compile.fd4")); got != root {
		t.Errorf("compile child fd 4 = %q, want %q", got, root)
	}
	wantArgs := []string{
		"-R", "/proc/self/fd/4",
		"-o", "/proc/self/fd/4/Sample.olean",
		"/proc/self/fd/4/Sample.lean",
	}
	if got := strings.Split(readSecureBundleCapture(t, filepath.Join(f.captureDir, "compile.args")), "\n"); strings.Join(got, "\x00") != strings.Join(wantArgs, "\x00") {
		t.Errorf("compile child args = %q, want %q", got, wantArgs)
	}
	oleanBytes, err := os.ReadFile(filepath.Join(root, "Sample.olean"))
	if err != nil {
		t.Fatalf("read fake olean: %v", err)
	}
	if string(oleanBytes) != source {
		t.Errorf("fake olean = %q, want source bytes", oleanBytes)
	}

	auditInput := "import Sample\n#print axioms Sample.sample\n"
	audit := leanbundle.Command{
		Path:          f.leanPath,
		Args:          []string{"--stdin"},
		Stdin:         []byte(auditInput),
		Env:           f.environment(root),
		Dir:           root,
		WorkspaceRoot: root,
	}
	result, err = runner.Run(ctx, audit)
	if err != nil {
		t.Fatalf("Run audit: %v", err)
	}
	wantAudit := "'Sample.sample' does not depend on any axioms\n"
	if string(result.Stdout) != wantAudit {
		t.Errorf("audit stdout = %q, want %q", result.Stdout, wantAudit)
	}
	if len(result.Stderr) != 0 {
		t.Errorf("audit stderr = %q, want empty", result.Stderr)
	}
	assertSecureBundleChildEnvironment(t, f, readSecureBundleEnvCapture(t, filepath.Join(f.captureDir, "audit.env")))
	if got := readSecureBundleCapture(t, filepath.Join(f.captureDir, "audit.pwd")); got != root {
		t.Errorf("audit child cwd = %q, want %q", got, root)
	}
	if got := readSecureBundleCapture(t, filepath.Join(f.captureDir, "audit.stdin")); got != strings.TrimSuffix(auditInput, "\n") {
		t.Errorf("audit captured stdin = %q, want %q", got, strings.TrimSuffix(auditInput, "\n"))
	}
}

func TestSecureBundleRunnerWorkspaceIntegration(t *testing.T) {
	f := newSecureBundleFixture(t, secureBundleFakeLeanScript)
	runner := f.newRunner(5 * time.Second)
	workspace, err := leanbundle.NewWorkspace(leanbundle.Options{
		TempParent: f.base,
		Toolchain:  runner.Toolchain(),
		Runner:     runner,
		Timeout:    5 * time.Second,
	})
	if err != nil {
		t.Fatalf("NewWorkspace: %v", err)
	}
	defer func() { _ = workspace.Close() }()

	bundle, err := leanbundle.NewBundle([]leanbundle.Module{
		leanbundle.NewModule("Fixture.Base", []byte("def value : Nat := 2\n")),
		leanbundle.NewModule("Fixture.Use", []byte("import Fixture.Base\n\ndef answer : Nat := Fixture.Base.value + 1\n")),
	})
	if err != nil {
		t.Fatalf("NewBundle: %v", err)
	}
	ctx := context.Background()
	if err := workspace.CompileApp(ctx, bundle); err != nil {
		t.Fatalf("CompileApp: %v", err)
	}
	report, err := workspace.AuditAxioms(ctx, []string{"Fixture.Use.answer"})
	if err != nil {
		t.Fatalf("AuditAxioms: %v", err)
	}
	if axioms, ok := report.Axioms["Fixture.Use.answer"]; !ok || len(axioms) != 0 {
		t.Errorf("audit report = %#v, want Fixture.Use.answer with no axioms", report.Axioms)
	}
	if err := workspace.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
}

func TestSecureBundleRunnerRejectsInvalidCommands(t *testing.T) {
	f := newSecureBundleFixture(t, secureBundleFakeLeanScript)
	runner := f.newRunner(5 * time.Second)
	root := f.newWorkspaceRoot("workspace", 0o700)
	if err := os.WriteFile(filepath.Join(root, "Test.lean"), []byte("theorem test : True := trivial\n"), 0o600); err != nil {
		t.Fatalf("write Test.lean: %v", err)
	}
	otherHome := f.newWorkspaceRoot("other-home", 0o700)

	version := func() leanbundle.Command { return f.versionCommand(root) }
	withEnv := func(env []string) leanbundle.Command {
		command := f.versionCommand(root)
		command.Env = env
		return command
	}
	envWithout := func(name string) []string {
		var env []string
		for _, entry := range f.environment(root) {
			if !strings.HasPrefix(entry, name+"=") {
				env = append(env, entry)
			}
		}
		return env
	}
	envReplacing := func(name, value string) []string {
		var env []string
		for _, entry := range f.environment(root) {
			if strings.HasPrefix(entry, name+"=") {
				env = append(env, name+"="+value)
			} else {
				env = append(env, entry)
			}
		}
		return env
	}

	compile := func() leanbundle.Command { return f.compileCommand(root, "Test.lean", "Test.olean") }
	cases := []struct {
		name    string
		command func() leanbundle.Command
	}{
		{"path mismatch", func() leanbundle.Command {
			command := version()
			command.Path = "/bin/true"
			return command
		}},
		{"path relative", func() leanbundle.Command {
			command := version()
			command.Path = "lean"
			return command
		}},
		{"workspace root relative", func() leanbundle.Command {
			command := version()
			command.WorkspaceRoot = "workspace"
			command.Dir = "workspace"
			return command
		}},
		{"workspace root not clean", func() leanbundle.Command {
			command := version()
			command.WorkspaceRoot = root + "/."
			command.Dir = root
			return command
		}},
		{"workspace root filesystem root", func() leanbundle.Command {
			command := version()
			command.WorkspaceRoot = "/"
			command.Dir = "/"
			command.Env = f.environment("/")
			return command
		}},
		{"dir relative", func() leanbundle.Command {
			command := version()
			command.Dir = "sub"
			return command
		}},
		{"dir outside workspace", func() leanbundle.Command {
			command := version()
			command.Dir = f.base
			return command
		}},
		{"args empty", func() leanbundle.Command {
			command := version()
			command.Args = nil
			return command
		}},
		{"args unknown shape", func() leanbundle.Command {
			command := version()
			command.Args = []string{"--version", "--extra"}
			return command
		}},
		{"compile output outside workspace", func() leanbundle.Command {
			command := compile()
			command.Args[3] = filepath.Join(f.base, "outside.olean")
			return command
		}},
		{"compile source outside workspace", func() leanbundle.Command {
			command := compile()
			command.Args[4] = filepath.Join(f.base, "outside.lean")
			return command
		}},
		{"compile source is workspace root", func() leanbundle.Command {
			command := compile()
			command.Args[4] = root
			return command
		}},
		{"compile wrong flag", func() leanbundle.Command {
			command := compile()
			command.Args[2] = "-x"
			return command
		}},
		{"version with stdin", func() leanbundle.Command {
			command := version()
			command.Stdin = []byte("unexpected")
			return command
		}},
		{"compile with stdin", func() leanbundle.Command {
			command := compile()
			command.Stdin = []byte("unexpected")
			return command
		}},
		{"env inherits PATH", func() leanbundle.Command {
			return withEnv(append(f.environment(root), "PATH=/usr/bin:/bin"))
		}},
		{"env inherits HOME", func() leanbundle.Command {
			return withEnv(append(f.environment(root), "HOME=/tmp"))
		}},
		{"env unknown variable", func() leanbundle.Command {
			return withEnv(append(f.environment(root), "CALLER_SECRET=leak"))
		}},
		{"env missing toolchain", func() leanbundle.Command {
			return withEnv(envWithout("ELAN_TOOLCHAIN"))
		}},
		{"env wrong toolchain", func() leanbundle.Command {
			return withEnv(envReplacing("ELAN_TOOLCHAIN", "leanprover/lean4:v4.37.1"))
		}},
		{"env duplicate ELAN_HOME", func() leanbundle.Command {
			return withEnv(append(f.environment(root), "ELAN_HOME="+f.elanHome))
		}},
		{"env different ELAN_HOME", func() leanbundle.Command {
			return withEnv(envReplacing("ELAN_HOME", otherHome))
		}},
		{"env relative ELAN_HOME", func() leanbundle.Command {
			return withEnv(envReplacing("ELAN_HOME", "relative/elan"))
		}},
		{"env missing ELAN_HOME", func() leanbundle.Command {
			return withEnv(envReplacing("ELAN_HOME", filepath.Join(f.base, "missing-home")))
		}},
		{"env LEAN_PATH outside", func() leanbundle.Command {
			return withEnv(envReplacing("LEAN_PATH", f.base))
		}},
		{"env LEAN_PATH list", func() leanbundle.Command {
			return withEnv(envReplacing("LEAN_PATH", root+":"+root))
		}},
		{"env PWD outside", func() leanbundle.Command {
			return withEnv(envReplacing("PWD", f.base))
		}},
		{"env PWD relative", func() leanbundle.Command {
			return withEnv(envReplacing("PWD", "."))
		}},
		{"env missing PWD", func() leanbundle.Command {
			return withEnv(envWithout("PWD"))
		}},
		{"env malformed entry", func() leanbundle.Command {
			return withEnv(append(f.environment(root), "BROKEN"))
		}},
		{"env invalid name", func() leanbundle.Command {
			return withEnv(append(f.environment(root), "BAD-NAME=value"))
		}},
		{"env newline injection", func() leanbundle.Command {
			return withEnv(envReplacing("ELAN_TOOLCHAIN", leanbundle.PinnedLeanToolchain+"\nX=1"))
		}},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			result, err := runner.Run(context.Background(), tc.command())
			if err == nil {
				t.Fatalf("Run succeeded, want error")
			}
			if !errors.Is(err, ErrUnsupported) {
				t.Fatalf("Run error = %v, want ErrUnsupported", err)
			}
			if result.Stdout != nil || result.Stderr != nil {
				t.Errorf("Run returned output on error: %+v", result)
			}
		})
	}
	if _, err := runner.Run(nil, version()); err == nil || !errors.Is(err, ErrUnsupported) {
		t.Fatalf("nil context error = %v, want ErrUnsupported", err)
	}
	entries, err := os.ReadDir(f.captureDir)
	if err != nil {
		t.Fatalf("read capture dir: %v", err)
	}
	if len(entries) != 0 {
		t.Fatalf("invalid commands executed fake lean and created captures: %v", entries)
	}
}

func TestSecureBundleRunnerRejectsUnsafeWorkspace(t *testing.T) {
	f := newSecureBundleFixture(t, secureBundleFakeLeanScript)
	runner := f.newRunner(5 * time.Second)
	ctx := context.Background()

	t.Run("mode not 0700", func(t *testing.T) {
		root := f.newWorkspaceRoot("loose", 0o755)
		if _, err := runner.Run(ctx, f.versionCommand(root)); err == nil || !errors.Is(err, ErrUnsupported) || !strings.Contains(err.Error(), "0700") {
			t.Fatalf("Run on mode-0755 root error = %v, want ErrUnsupported mentioning 0700", err)
		}
	})
	t.Run("symlink root", func(t *testing.T) {
		realRoot := f.newWorkspaceRoot("real-root", 0o700)
		link := filepath.Join(f.base, "link-root")
		if err := os.Symlink(realRoot, link); err != nil {
			t.Fatalf("symlink: %v", err)
		}
		command := f.versionCommand(link)
		if _, err := runner.Run(ctx, command); err == nil || !errors.Is(err, ErrUnsupported) {
			t.Fatalf("Run on symlink root error = %v, want ErrUnsupported", err)
		}
	})
	t.Run("symlink parent", func(t *testing.T) {
		realRoot := f.newWorkspaceRoot("real-parent-root", 0o700)
		linkedParent := filepath.Join(f.base, "linked-parent")
		if err := os.Symlink(f.base, linkedParent); err != nil {
			t.Fatalf("symlink parent: %v", err)
		}
		root := filepath.Join(linkedParent, filepath.Base(realRoot))
		command := f.versionCommand(root)
		if _, err := runner.Run(ctx, command); err == nil || !errors.Is(err, ErrUnsupported) {
			t.Fatalf("Run under symlink parent error = %v, want ErrUnsupported", err)
		}
	})
	t.Run("missing root", func(t *testing.T) {
		root := filepath.Join(f.base, "missing-root")
		command := f.versionCommand(root)
		if _, err := runner.Run(ctx, command); err == nil || !errors.Is(err, ErrUnsupported) {
			t.Fatalf("Run on missing root error = %v, want ErrUnsupported", err)
		}
	})
	t.Run("file root", func(t *testing.T) {
		root := filepath.Join(f.base, "file-root")
		if err := os.WriteFile(root, []byte("not a directory"), 0o700); err != nil {
			t.Fatalf("write file root: %v", err)
		}
		command := f.versionCommand(root)
		if _, err := runner.Run(ctx, command); err == nil || !errors.Is(err, ErrUnsupported) {
			t.Fatalf("Run on file root error = %v, want ErrUnsupported", err)
		}
	})
}

func TestSecureBundleRunnerDetectsWorkspaceIdentityChange(t *testing.T) {
	f := newSecureBundleFixture(t, func(string) string { return "#!/bin/sh\nexit 97\n" })
	root := f.newWorkspaceRoot("workspace", 0o700)
	moved := root + ".moved"
	script := fmt.Sprintf(`#!/bin/sh
if [ "$#" -eq 1 ] && [ "$1" = "--version" ]; then
  /bin/mv %s %s || exit 21
  /bin/mkdir %s || exit 22
  printf '%%s' 'Lean (version 4.37.0, x86_64-unknown-linux-gnu)'
  exit 0
fi
exit 97
`, secureBundleShellQuote(root), secureBundleShellQuote(moved), secureBundleShellQuote(root))
	f.rewriteLeanScript(t, script)
	runner := f.newRunner(5 * time.Second)
	result, err := runner.Run(context.Background(), f.versionCommand(root))
	if err == nil {
		t.Fatalf("Run succeeded despite workspace pathname replacement")
	}
	if !errors.Is(err, ErrUnsupported) {
		t.Fatalf("Run error = %v, want ErrUnsupported", err)
	}
	if !strings.Contains(err.Error(), "workspace") {
		t.Errorf("Run error = %v, want workspace identity failure", err)
	}
	if result.Stdout != nil || result.Stderr != nil {
		t.Errorf("Run returned output on identity failure: %+v", result)
	}
}

func TestSecureBundleRunnerTimeoutAndCancellation(t *testing.T) {
	f := newSecureBundleFixture(t, func(string) string {
		return `#!/bin/sh
if [ "$#" -eq 1 ] && [ "$1" = "--version" ]; then
  /bin/sleep 5
  printf '%s' 'Lean (version 4.37.0, x86_64-unknown-linux-gnu)'
  exit 0
fi
exit 97
`
	})
	runner := f.newRunner(150 * time.Millisecond)
	start := time.Now()
	err := runner.VerifyVersion(context.Background())
	if err == nil {
		t.Fatalf("VerifyVersion succeeded despite timeout")
	}
	if !errors.Is(err, context.DeadlineExceeded) {
		t.Fatalf("VerifyVersion timeout error = %v, want context.DeadlineExceeded", err)
	}
	if elapsed := time.Since(start); elapsed > 3*time.Second {
		t.Fatalf("VerifyVersion took %v after timeout, want timely cancellation", elapsed)
	}

	root := f.newWorkspaceRoot("workspace", 0o700)
	canceled, cancel := context.WithCancel(context.Background())
	cancel()
	if _, err := runner.Run(canceled, f.versionCommand(root)); err == nil || !errors.Is(err, context.Canceled) {
		t.Fatalf("Run with canceled context error = %v, want context.Canceled", err)
	}
}

func TestSecureBundleRunnerVerifyVersion(t *testing.T) {
	t.Run("success", func(t *testing.T) {
		f := newSecureBundleFixture(t, secureBundleFakeLeanScript)
		runner := f.newRunner(5 * time.Second)
		if err := runner.VerifyVersion(context.Background()); err != nil {
			t.Fatalf("VerifyVersion: %v", err)
		}
		captured := readSecureBundleEnvCapture(t, filepath.Join(f.captureDir, "version.env"))
		if captured["ELAN_HOME"] != f.elanHome || captured["ELAN_TOOLCHAIN"] != leanbundle.PinnedLeanToolchain {
			t.Errorf("VerifyVersion child environment = %v, want ELAN_HOME=%q ELAN_TOOLCHAIN=%q", captured, f.elanHome, leanbundle.PinnedLeanToolchain)
		}
		// /bin/sh sets PWD itself, but no other caller variable may appear.
		for name := range captured {
			if name != "ELAN_HOME" && name != "ELAN_TOOLCHAIN" && name != "PWD" {
				t.Errorf("VerifyVersion child environment unexpectedly contains %s=%q", name, captured[name])
			}
		}
		for _, forbidden := range []string{"PATH", "HOME", "CALLER_SECRET", "GOTT_SOURCE_DIR"} {
			if _, ok := captured[forbidden]; ok {
				t.Errorf("VerifyVersion child environment inherited %s", forbidden)
			}
		}
	})
	t.Run("wrong version", func(t *testing.T) {
		f := newSecureBundleFixture(t, func(string) string {
			return "#!/bin/sh\nprintf '%s' 'Lean (version 4.37.1, x86_64-unknown-linux-gnu)'\nexit 0\n"
		})
		runner := f.newRunner(5 * time.Second)
		err := runner.VerifyVersion(context.Background())
		if err == nil || !errors.Is(err, ErrUnsupported) || !strings.Contains(err.Error(), "version") {
			t.Fatalf("VerifyVersion wrong version error = %v, want ErrUnsupported mentioning version", err)
		}
	})
	t.Run("executable tampered", func(t *testing.T) {
		f := newSecureBundleFixture(t, secureBundleFakeLeanScript)
		runner := f.newRunner(5 * time.Second)
		f.rewriteLeanScript(t, "#!/bin/sh\nprintf '%s' 'Lean (version 4.37.0, x86_64-unknown-linux-gnu)'\n")
		err := runner.VerifyVersion(context.Background())
		if err == nil || !errors.Is(err, ErrUnsupported) {
			t.Fatalf("VerifyVersion tampered executable error = %v, want ErrUnsupported", err)
		}
	})
	t.Run("nil context", func(t *testing.T) {
		f := newSecureBundleFixture(t, secureBundleFakeLeanScript)
		runner := f.newRunner(5 * time.Second)
		if err := runner.VerifyVersion(nil); err == nil || !errors.Is(err, ErrUnsupported) {
			t.Fatalf("VerifyVersion nil context error = %v, want ErrUnsupported", err)
		}
	})
}
