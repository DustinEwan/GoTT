//go:build leanbridge && linux

package leanruntime

import (
	"bytes"
	"context"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
	"time"
)

const runtimeLeanChecks = `import GoTTRuntime

-- Signed 64-bit conversion, addition/subtraction, and comparison checks.
example : (GoTT.Runtime.GoInt64.ofInt 0).toInt = 0 := rfl
example : (GoTT.Runtime.GoInt64.ofInt 1).toInt = 1 := rfl
example : (GoTT.Runtime.GoInt64.ofInt (-1)).toInt = -1 := rfl
example : (GoTT.Runtime.GoInt64.ofInt 9223372036854775807).toInt = 9223372036854775807 := rfl
example : (GoTT.Runtime.GoInt64.ofInt 9223372036854775808).toInt = -9223372036854775808 := rfl
example : (GoTT.Runtime.GoInt64.ofInt (-9223372036854775808)).toInt = -9223372036854775808 := rfl
example : (GoTT.Runtime.GoInt64.ofInt (-9223372036854775809)).toInt = 9223372036854775807 := rfl
example : (GoTT.Runtime.GoInt64.ofInt 18446744073709551615).toInt = -1 := rfl
example : (GoTT.Runtime.GoInt64.ofInt 18446744073709551616).toInt = 0 := rfl
example : (GoTT.Runtime.GoInt64.ofInt 18446744073709551617).toInt = 1 := rfl
example : (GoTT.Runtime.GoInt64.ofInt (-18446744073709551617)).toInt = -1 := rfl
example : (GoTT.Runtime.GoInt64.add (GoTT.Runtime.GoInt64.ofInt 9223372036854775807) (GoTT.Runtime.GoInt64.ofInt 1)).toInt = -9223372036854775808 := rfl
example : (GoTT.Runtime.GoInt64.sub (GoTT.Runtime.GoInt64.ofInt (-9223372036854775808)) (GoTT.Runtime.GoInt64.ofInt 1)).toInt = 9223372036854775807 := rfl
example : GoTT.Runtime.GoInt64.eq (GoTT.Runtime.GoInt64.ofInt 5) (GoTT.Runtime.GoInt64.ofInt 5) = true := rfl
example : GoTT.Runtime.GoInt64.eq (GoTT.Runtime.GoInt64.ofInt 5) (GoTT.Runtime.GoInt64.ofInt 6) = false := rfl
example : GoTT.Runtime.GoInt64.lt (GoTT.Runtime.GoInt64.ofInt (-1)) (GoTT.Runtime.GoInt64.ofInt 0) = true := rfl
example : GoTT.Runtime.GoInt64.le (GoTT.Runtime.GoInt64.ofInt 0) (GoTT.Runtime.GoInt64.ofInt 0) = true := rfl
example : GoTT.Runtime.GoInt64.gt (GoTT.Runtime.GoInt64.ofInt (-1)) (GoTT.Runtime.GoInt64.ofInt 0) = false := rfl
example : GoTT.Runtime.GoInt64.ge (GoTT.Runtime.GoInt64.ofInt 0) (GoTT.Runtime.GoInt64.ofInt 0) = true := rfl
example : GoTT.Runtime.Outcome.bind (GoTT.Runtime.Outcome.ok (3 : Nat)) (fun n => GoTT.Runtime.Outcome.ok (n + 1)) = GoTT.Runtime.Outcome.ok 4 := rfl

-- Byte-faithful string equality and ASCII-only helpers.
example : GoTT.Runtime.GoString.eq [97, 98, 99] [97, 98, 99] = true := rfl
example : GoTT.Runtime.GoString.eq [97, 98, 99] [97, 98] = false := rfl
example : GoTT.Runtime.GoString.trimSpace [32, 9, 10, 97, 98, 99, 32, 13, 10] = [97, 98, 99] := rfl
example : GoTT.Runtime.GoString.trimSpace [97, 98, 99] = [97, 98, 99] := rfl
example : GoTT.Runtime.GoString.trimSpace [32, 32, 32] = [] := rfl
example : GoTT.Runtime.GoString.equalFold [65, 98, 67] [97, 66, 99] = true := rfl
example : GoTT.Runtime.GoString.equalFold [97, 98, 99] [97, 98, 100] = false := rfl
example : GoTT.Runtime.GoString.equalFold [97, 98, 99] [97, 98] = false := rfl

-- Slice checks.
example : GoTT.Runtime.GoSlice.len (GoTT.Runtime.GoSlice.nil : GoTT.Runtime.GoSlice Nat) = 0 := rfl
example : GoTT.Runtime.GoSlice.get? (GoTT.Runtime.GoSlice.mk false [10, 20, 30]) 1 = some 20 := rfl
example : GoTT.Runtime.GoSlice.get? (GoTT.Runtime.GoSlice.mk false [10, 20, 30]) 3 = none := rfl
example : GoTT.Runtime.GoSlice.get? (GoTT.Runtime.GoSlice.mk false [10, 20, 30]) (-1) = none := rfl
example : GoTT.Runtime.GoSlice.append (GoTT.Runtime.GoSlice.nil : GoTT.Runtime.GoSlice Nat) [] = GoTT.Runtime.GoSlice.nil := rfl
example : GoTT.Runtime.GoSlice.append (GoTT.Runtime.GoSlice.nil : GoTT.Runtime.GoSlice Nat) [1, 2] = GoTT.Runtime.GoSlice.mk false [1, 2] := rfl
example : GoTT.Runtime.GoSlice.append (GoTT.Runtime.GoSlice.mk false [1]) [2, 3] = GoTT.Runtime.GoSlice.mk false [1, 2, 3] := rfl
example : GoTT.Runtime.GoSlice.clone (GoTT.Runtime.GoSlice.mk (α := Nat) true []) = (GoTT.Runtime.GoSlice.nil : GoTT.Runtime.GoSlice Nat) := rfl

-- Map checks.
example : GoTT.Runtime.GoMap.len (GoTT.Runtime.GoMap.empty : GoTT.Runtime.GoMap Nat Nat) = 0 := rfl
example : GoTT.Runtime.GoMap.lookup (GoTT.Runtime.GoMap.empty : GoTT.Runtime.GoMap Nat Nat) 1 = none := rfl
example : GoTT.Runtime.GoMap.lookup (GoTT.Runtime.GoMap.insert (GoTT.Runtime.GoMap.empty : GoTT.Runtime.GoMap Nat Nat) 1 42) 1 = some 42 := rfl
example : GoTT.Runtime.GoMap.lookup (GoTT.Runtime.GoMap.insert (GoTT.Runtime.GoMap.insert (GoTT.Runtime.GoMap.empty : GoTT.Runtime.GoMap Nat Nat) 1 42) 1 7) 1 = some 7 := rfl
example : GoTT.Runtime.GoMap.len (GoTT.Runtime.GoMap.insert (GoTT.Runtime.GoMap.insert (GoTT.Runtime.GoMap.empty : GoTT.Runtime.GoMap Nat Nat) 1 42) 1 7) = 1 := rfl
example : GoTT.Runtime.GoMap.len (GoTT.Runtime.GoMap.insert (GoTT.Runtime.GoMap.insert (GoTT.Runtime.GoMap.empty : GoTT.Runtime.GoMap Nat Nat) 1 42) 2 7) = 2 := rfl
`

var (
	axiomFreeLine      = regexp.MustCompile(`^'([^']+)' does not depend on any axioms$`)
	axiomDependLine    = regexp.MustCompile(`^'([^']+)' depends on axioms: \[([^\]]*)\]$`)
	standardLeanAxioms = map[string]bool{
		"propext":          true,
		"Classical.choice": true,
		"Quot.sound":       true,
	}
)

func TestRuntimeCompilesWithPinnedLeanAndAuditsAxioms(t *testing.T) {
	ctx, cancel := context.WithTimeout(t.Context(), 120*time.Second)
	defer cancel()

	leanPath, err := exec.LookPath("lean")
	if err != nil {
		t.Fatalf("find lean executable on PATH: %v", err)
	}
	if info, err := os.Stat(leanPath); err != nil || info.IsDir() {
		t.Fatalf("lean executable %q is not usable: %v", leanPath, err)
	}

	dir := t.TempDir()
	env := leanEnvironment(t, dir)

	versionOut, versionErrOut := runLean(t, ctx, leanPath, dir, env, nil, "--version")
	if versionErrOut != "" {
		t.Fatalf("lean --version wrote stderr: %s", versionErrOut)
	}
	if !strings.HasPrefix(versionOut, "Lean (version 4.37.0,") {
		t.Fatalf("pinned toolchain %s reported unexpected version: %s", PinnedLeanToolchain, strings.TrimSpace(versionOut))
	}

	source := Source()
	oleanPath := filepath.Join(dir, ModuleName+".olean")
	compileOut, compileErrOut := runLean(
		t, ctx, leanPath, dir, env, source,
		"--stdin", "-R", dir, "-o", oleanPath,
	)
	if compileOut != "" || compileErrOut != "" {
		t.Fatalf("compiling %s emitted output:\nstdout: %s\nstderr: %s", FileName, compileOut, compileErrOut)
	}
	if info, err := os.Stat(oleanPath); err != nil || info.Size() == 0 {
		t.Fatalf("compiled module did not produce %s: %v", oleanPath, err)
	}

	auditLines := []string{"import " + ModuleName}
	for _, symbol := range auditedRuntimeSymbols {
		auditLines = append(auditLines, "#print axioms "+symbol)
	}
	auditPath := filepath.Join(dir, "RuntimeAudit.lean")
	if err := os.WriteFile(auditPath, []byte(strings.Join(auditLines, "\n")+"\n"), 0o600); err != nil {
		t.Fatalf("write audit module: %v", err)
	}
	auditOut, auditErrOut := runLean(t, ctx, leanPath, dir, env, nil, "-R", dir, auditPath)
	if auditErrOut != "" {
		t.Fatalf("axiom audit wrote stderr: %s", auditErrOut)
	}
	report := parseAxiomAudit(t, auditOut)
	if len(report) != len(auditedRuntimeSymbols) {
		t.Fatalf("axiom audit reported %d symbols, want %d", len(report), len(auditedRuntimeSymbols))
	}
	for _, symbol := range auditedRuntimeSymbols {
		axioms, ok := report[symbol]
		if !ok {
			t.Fatalf("axiom audit did not report %s", symbol)
		}
		for _, ax := range axioms {
			if !standardLeanAxioms[ax] {
				t.Fatalf("unexpected axiom dependency for %s: %s", symbol, ax)
			}
		}
	}
	t.Logf("audited %d runtime symbols", len(report))

	checksPath := filepath.Join(dir, "RuntimeChecks.lean")
	if err := os.WriteFile(checksPath, []byte(runtimeLeanChecks), 0o600); err != nil {
		t.Fatalf("write semantic checks module: %v", err)
	}
	checksOut, checksErrOut := runLean(t, ctx, leanPath, dir, env, nil, "-R", dir, checksPath)
	if checksOut != "" || checksErrOut != "" {
		t.Fatalf("semantic checks emitted output:\nstdout: %s\nstderr: %s", checksOut, checksErrOut)
	}
}

func leanEnvironment(t *testing.T, moduleDir string) []string {
	t.Helper()
	env := os.Environ()
	out := make([]string, 0, len(env)+3)
	hasElanHome := false
	for _, entry := range env {
		name, value, ok := strings.Cut(entry, "=")
		if !ok {
			continue
		}
		switch name {
		case "ELAN_TOOLCHAIN", "LEAN_PATH", "LEAN_SRC_PATH":
			continue
		case "ELAN_HOME":
			if value != "" {
				hasElanHome = true
			}
			out = append(out, entry)
		default:
			out = append(out, entry)
		}
	}
	if !hasElanHome {
		home, err := os.UserHomeDir()
		if err != nil {
			t.Fatalf("resolve home directory for ELAN_HOME: %v", err)
		}
		out = append(out, "ELAN_HOME="+filepath.Join(home, ".elan"))
	}
	out = append(out, "ELAN_TOOLCHAIN="+PinnedLeanToolchain)
	out = append(out, "LEAN_PATH="+moduleDir)
	return out
}

func runLean(
	t *testing.T,
	ctx context.Context,
	leanPath string,
	dir string,
	env []string,
	stdin []byte,
	args ...string,
) (string, string) {
	t.Helper()
	cmd := exec.CommandContext(ctx, leanPath, args...)
	cmd.Dir = dir
	cmd.Env = env
	if stdin != nil {
		cmd.Stdin = bytes.NewReader(stdin)
	}
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	if err := cmd.Run(); err != nil {
		t.Fatalf("lean %v failed: %v\nstdout:\n%s\nstderr:\n%s", args, err, stdout.String(), stderr.String())
	}
	return stdout.String(), stderr.String()
}

func parseAxiomAudit(t *testing.T, output string) map[string][]string {
	t.Helper()
	report := make(map[string][]string, len(auditedRuntimeSymbols))
	for _, rawLine := range strings.Split(output, "\n") {
		line := strings.TrimSpace(rawLine)
		if line == "" {
			continue
		}
		if match := axiomFreeLine.FindStringSubmatch(line); match != nil {
			name := match[1]
			if _, exists := report[name]; exists {
				t.Fatalf("duplicate axiom audit entry for %s", name)
			}
			report[name] = nil
			continue
		}
		if match := axiomDependLine.FindStringSubmatch(line); match != nil {
			name := match[1]
			if _, exists := report[name]; exists {
				t.Fatalf("duplicate axiom audit entry for %s", name)
			}
			var axioms []string
			for _, part := range strings.Split(match[2], ",") {
				trimmed := strings.TrimSpace(part)
				if trimmed != "" {
					axioms = append(axioms, trimmed)
				}
			}
			report[name] = axioms
			continue
		}
		t.Fatalf("unexpected axiom audit output line: %q", line)
	}
	return report
}
