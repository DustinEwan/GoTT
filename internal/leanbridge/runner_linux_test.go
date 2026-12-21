//go:build linux

// Synthetic fixture — mechanics only; not production verification
package leanbridge

import (
	"context"
	"errors"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"syscall"
	"testing"
	"time"
)

const t5FakeLeanVersion = "Lean (version 4.37.0, x86_64-unknown-linux-gnu)\n"

func newT5FakeLeanTools(t *testing.T, proofCommands string) (*manifestLockedTools, string) {
	t.Helper()
	return newT5FakeLeanToolsMode(t, []string{"Spec.Theorem"}, "", proofCommands)
}

func newT5FakeLeanToolsMode(t *testing.T, closure []string, compileCommands, auditCommands string) (*manifestLockedTools, string) {
	t.Helper()
	if err := validateLeanProofClosure(closure); err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	path := filepath.Join(dir, "fake-lean")
	audit := "import " + pinnedLeanCompiledModule + "\n"
	for index, name := range closure {
		if index != 0 {
			audit += "\n"
		}
		audit += "#print axioms " + name
	}
	script := "#!/bin/sh\n" +
		"if [ \"$#\" -eq 1 ] && [ \"$1\" = \"--version\" ]; then\n" +
		"  printf '%s' '" + t5FakeLeanVersion + "'\n" +
		"  exit 0\n" +
		"fi\n" +
		"if [ \"$1\" = \"--stdin\" ] && [ \"$2\" = \"-R\" ]; then\n" +
		"  cat >/dev/null\n" +
		"  output=\n" +
		"  while [ \"$#\" -gt 0 ]; do\n" +
		"    if [ \"$1\" = \"-o\" ]; then output=$2; shift 2; else shift; fi\n" +
		"  done\n" +
		"  [ -n \"$output\" ] || exit 90\n" +
		"  case \"$output\" in /proc/self/fd/4/*.olean) ;; *) exit 91;; esac\n" +
		"  ( set -C; printf '%s\\n' 'synthetic compiled artifact' > \"$output\" ) || exit 92\n" +
		compileCommands + "\n" +
		"  exit 0\n" +
		"fi\n" +
		"if [ \"$#\" -eq 1 ] && [ \"$1\" = \"--stdin\" ]; then\n" +
		"  audit=$(cat)\n" +
		"  expected='" + t5ShellQuote(audit) + "'\n" +
		"  [ \"$audit\" = \"$expected\" ] || exit 93\n" +
		auditCommands + "\n" +
		"  exit 0\n" +
		"fi\n" +
		"exit 94\n"
	if err := os.WriteFile(path, []byte(script), 0o700); err != nil {
		t.Fatal(err)
	}
	identity, err := manifestExecutableIdentityFor(path)
	if err != nil {
		t.Fatal(err)
	}
	return &manifestLockedTools{
		lean: path, leanIdentity: identity, sourceDir: dir,
		env: []string{"ELAN_TOOLCHAIN=" + PinnedLeanToolchain, "PATH=/usr/bin:/bin"},
	}, dir
}

func t5ShellQuote(value string) string {
	return strings.ReplaceAll(value, "'", "'\\''")
}

func TestSyntheticPinnedLeanRunnerMechanics(t *testing.T) {
	tools, _ := newT5FakeLeanTools(t, "  printf '%s\\n' \"'Spec.Theorem' does not depend on any axioms\"\n")
	source := []byte("-- caller-source-marker-must-never-enter-audit\ntheorem Spec.Theorem : True := by trivial\n")
	result, err := runPinnedLean(context.Background(), tools, t.TempDir(), source, []string{"Spec.Theorem"}, time.Second)
	if err != nil {
		t.Fatalf("valid synthetic runner: %v", err)
	}
	if len(result.Axioms["Spec.Theorem"]) != 0 {
		t.Fatalf("unexpected axioms: %#v", result.Axioms)
	}
	if strings.Contains(string(result.Stdout), "caller-source-marker") {
		t.Fatalf("caller source appeared in audit output: %q", result.Stdout)
	}
}

func TestSyntheticPinnedLeanRunnerAliveOnEmptyInput(t *testing.T) {
	tools, _ := newT5FakeLeanTools(t, "  printf '%s\\n' \"'Spec.Theorem' does not depend on any axioms\"\n")
	if _, err := runPinnedLean(context.Background(), tools, t.TempDir(), nil, []string{"Spec.Theorem"}, time.Second); err != nil {
		t.Fatalf("empty synthetic source: %v", err)
	}
}

func TestSyntheticPinnedLeanRunnerRejectsBadToolsAndProofs(t *testing.T) {
	t.Run("missing tool", func(t *testing.T) {
		tools, _ := newT5FakeLeanTools(t, "exit 0\n")
		if err := os.Remove(tools.lean); err != nil {
			t.Fatal(err)
		}
		if _, err := runPinnedLean(context.Background(), tools, t.TempDir(), nil, []string{"Spec.Theorem"}, time.Second); err == nil {
			t.Fatal("missing tool was accepted")
		}
	})
	t.Run("wrong version", func(t *testing.T) {
		tools, _ := newT5FakeLeanTools(t, "exit 0\n")
		script := "#!/bin/sh\nif [ \"$1\" = \"--version\" ]; then printf '%s' 'Lean (version 4.37.1, x86_64-unknown-linux-gnu)\\n'; exit 0; fi\nexit 0\n"
		if err := os.WriteFile(tools.lean, []byte(script), 0o700); err != nil {
			t.Fatal(err)
		}
		identity, err := manifestExecutableIdentityFor(tools.lean)
		if err != nil {
			t.Fatal(err)
		}
		tools.leanIdentity = identity
		if _, err := runPinnedLean(context.Background(), tools, t.TempDir(), nil, []string{"Spec.Theorem"}, time.Second); err == nil || !strings.Contains(err.Error(), "version") {
			t.Fatalf("wrong version error = %v", err)
		}
	})
	t.Run("replaced tool", func(t *testing.T) {
		tools, _ := newT5FakeLeanTools(t, "exit 0\n")
		if err := os.WriteFile(tools.lean, []byte("#!/bin/sh\nexit 0\n"), 0o700); err != nil {
			t.Fatal(err)
		}
		if _, err := runPinnedLean(context.Background(), tools, t.TempDir(), nil, []string{"Spec.Theorem"}, time.Second); err == nil {
			t.Fatal("replaced executable was accepted")
		}
	})
	t.Run("wrong environment", func(t *testing.T) {
		tools, _ := newT5FakeLeanTools(t, "exit 0\n")
		tools.env[0] = "ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1"
		if _, err := runPinnedLean(context.Background(), tools, t.TempDir(), nil, []string{"Spec.Theorem"}, time.Second); err == nil || !strings.Contains(err.Error(), "ELAN_TOOLCHAIN") {
			t.Fatalf("wrong environment error = %v", err)
		}
	})
	t.Run("proof failure", func(t *testing.T) {
		tools, _ := newT5FakeLeanTools(t, "  exit 9\n")
		if _, err := runPinnedLean(context.Background(), tools, t.TempDir(), nil, []string{"Spec.Theorem"}, time.Second); err == nil || !strings.Contains(err.Error(), "import audit command failed") {
			t.Fatalf("proof failure error = %v", err)
		}
	})
	t.Run("malformed report", func(t *testing.T) {
		tools, _ := newT5FakeLeanTools(t, "  printf '%s\\n' 'error: synthetic failure'\n")
		if _, err := runPinnedLean(context.Background(), tools, t.TempDir(), nil, []string{"Spec.Theorem"}, time.Second); err == nil || !strings.Contains(err.Error(), "closure report") {
			t.Fatalf("malformed report error = %v", err)
		}
	})
	for _, source := range []string{
		"#print axioms Spec.Theorem\n",
		"  #print axioms Spec.Theorem\n",
		"\t#print axioms Spec.Theorem extra\n",
	} {
		t.Run("caller report "+strings.ReplaceAll(source, "\n", "_"), func(t *testing.T) {
			tools, _ := newT5FakeLeanTools(t, "exit 0\n")
			// Removing the executable proves source rejection happens before any
			// version, compile, or audit process can be started.
			if err := os.Remove(tools.lean); err != nil {
				t.Fatal(err)
			}
			if _, err := runPinnedLean(context.Background(), tools, t.TempDir(), []byte(source), []string{"Spec.Theorem"}, time.Second); err == nil || !strings.Contains(err.Error(), "caller-supplied") {
				t.Fatalf("caller report error = %v", err)
			}
		})
	}
}

func TestSyntheticPinnedLeanRunnerAllowsLockedReadOnlySourceDir(t *testing.T) {
	tools, dir := newT5FakeLeanTools(t, "  printf '%s\\n' \"'Spec.Theorem' does not depend on any axioms\"\n")
	if err := os.Chmod(dir, 0o500); err != nil {
		t.Fatal(err)
	}
	defer func() { _ = os.Chmod(dir, 0o700) }()
	if _, err := runPinnedLean(context.Background(), tools, t.TempDir(), nil, []string{"Spec.Theorem"}, time.Second); err != nil {
		t.Fatalf("read-only locked sourceDir was rejected: %v", err)
	}
}

func TestSyntheticPinnedLeanRunnerTwoPhaseFailsClosed(t *testing.T) {
	report := "  printf '%s\\n' \"'Spec.Theorem' does not depend on any axioms\"\n"
	tests := []struct {
		name    string
		compile string
		audit   string
		want    string
	}{
		{name: "compile stdout", compile: "  printf 'forged report\\n'\n", audit: report, want: "compile emitted stdout"},
		{name: "compile stderr", compile: "  printf 'forged error\\n' >&2\n", audit: report, want: "compile emitted stderr"},
		{name: "compile exit", compile: "  exit 9\n", audit: report, want: "separate compile command failed"},
		{name: "missing artifact", compile: "  rm -f \"$output\"\n", audit: report, want: "want only compiled artifact"},
		{name: "empty artifact", compile: "  : > \"$output\"\n", audit: report, want: "nonempty regular file"},
		{name: "extra artifact", compile: "  printf 'forged' > \"$LEAN_PATH/Extra.olean\"\n", audit: report, want: "want only compiled artifact"},
		{name: "workspace pathname replacement", compile: "  workspace=$(readlink /proc/self/fd/4)\n  mv \"$workspace\" \"$workspace.moved\"\n  mkdir \"$workspace\"\n", audit: report, want: "workspace pathname identity changed"},
		{name: "audit stderr", audit: "  printf 'forged error\\n' >&2\n" + report, want: "audit emitted stderr"},
		{name: "forged extra declaration", audit: "  printf '%s\\n' \"'Spec.Theorem' does not depend on any axioms\" \"'Forged.Theorem' does not depend on any axioms\"\n", want: "exactly"},
		{name: "artifact replacement", audit: "  rm -f \"$LEAN_PATH/" + pinnedLeanCompiledModule + ".olean\"\n  ( set -C; printf 'forged artifact' > \"$LEAN_PATH/" + pinnedLeanCompiledModule + ".olean\" )\n" + report, want: "identity changed"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			tools, _ := newT5FakeLeanToolsMode(t, []string{"Spec.Theorem"}, test.compile, test.audit)
			_, err := runPinnedLean(context.Background(), tools, t.TempDir(), nil, []string{"Spec.Theorem"}, time.Second)
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("two-phase error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestSyntheticPinnedLeanRunnerUnsupportedHandleInputBeforeExecution(t *testing.T) {
	tools, _ := newT5FakeLeanTools(t, "exit 0\n")
	if err := os.Remove(tools.lean); err != nil {
		t.Fatal(err)
	}
	runner := pinnedLeanRunner{
		tools: tools, timeout: time.Second,
		handleSupportOverride: func() bool { return false },
	}
	_, err := runner.Run(context.Background(), t.TempDir(), nil, []string{"Spec.Theorem"})
	if !errors.Is(err, ErrUnsupported) {
		t.Fatalf("unsupported handle input error = %v, want ErrUnsupported", err)
	}
}

func TestSyntheticPinnedLeanRunnerTimeout(t *testing.T) {
	tools, _ := newT5FakeLeanTools(t, "  sleep 30\n")
	start := time.Now()
	_, err := runPinnedLean(context.Background(), tools, t.TempDir(), nil, []string{"Spec.Theorem"}, 100*time.Millisecond)
	if err == nil {
		t.Fatal("timeout was accepted")
	}
	if time.Since(start) > 5*time.Second {
		t.Fatalf("timeout took too long: %v", time.Since(start))
	}
}

func TestSyntheticPinnedLeanRunnerTimeoutKillsDescendants(t *testing.T) {
	tools, dir := newT5FakeLeanTools(t, "  ( sleep 30 ) &\n  echo $! > \"$T5_CHILD_PID\"\n  sleep 30\n")
	pidPath := dir + "/child.pid"
	tools.env = append(tools.env, "T5_CHILD_PID="+pidPath)
	_, err := runPinnedLean(context.Background(), tools, t.TempDir(), nil, []string{"Spec.Theorem"}, 500*time.Millisecond)
	if err == nil {
		t.Fatal("descendant timeout was accepted")
	}
	if !errors.Is(err, context.DeadlineExceeded) && !strings.Contains(err.Error(), "deadline") {
		t.Fatalf("timeout error = %v", err)
	}
	pidBytes, readErr := os.ReadFile(pidPath)
	if readErr != nil {
		t.Fatalf("child pid was not recorded: %v", readErr)
	}
	pid, parseErr := strconv.Atoi(strings.TrimSpace(string(pidBytes)))
	if parseErr != nil || pid <= 0 {
		t.Fatalf("invalid child pid %q: %v", pidBytes, parseErr)
	}
	deadline := time.Now().Add(3 * time.Second)
	for {
		gone := false
		if err := syscall.Kill(pid, 0); errors.Is(err, syscall.ESRCH) {
			gone = true
		} else if stat, statErr := os.ReadFile("/proc/" + strconv.Itoa(pid) + "/stat"); statErr != nil {
			gone = true
		} else if fields := strings.Fields(string(stat)); len(fields) > 2 && fields[2] == "Z" {
			gone = true
		}
		if gone {
			break
		}
		if time.Now().After(deadline) {
			t.Fatalf("descendant %d survived process-group timeout", pid)
		}
		time.Sleep(10 * time.Millisecond)
	}
}
