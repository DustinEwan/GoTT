package main

// Process tests are direct behavioral evidence for the runnable adapter and
// its exit statuses, not GoTT verification.

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func buildCLI(t *testing.T) string {
	t.Helper()
	binary := filepath.Join(t.TempDir(), "todo")
	build := exec.Command("go", "build", "-o", binary, ".")
	if output, err := build.CombinedOutput(); err != nil {
		t.Fatalf("build CLI: %v\n%s", err, output)
	}
	return binary
}

func runProcess(binary string, args ...string) (string, string, error) {
	command := exec.Command(binary, args...)
	var stdout bytes.Buffer
	var stderr bytes.Buffer
	command.Stdout = &stdout
	command.Stderr = &stderr
	err := command.Run()
	return stdout.String(), stderr.String(), err
}

func mustProcess(t *testing.T, binary string, args ...string) string {
	t.Helper()
	stdout, stderr, err := runProcess(binary, args...)
	if err != nil {
		t.Fatalf("process %v: %v (stderr %q)", args, err, stderr)
	}
	if stderr != "" {
		t.Fatalf("process %v stderr = %q, want empty", args, stderr)
	}
	return stdout
}

func TestProcessCommandSequence(t *testing.T) {
	binary := buildCLI(t)
	statePath := filepath.Join(t.TempDir(), "todo.json")
	atState := func(args ...string) []string {
		return append([]string{"-state", statePath}, args...)
	}

	if output := mustProcess(t, binary, atState("add", "Process task")...); output != "" {
		t.Fatalf("add output = %q, want empty", output)
	}
	if output := mustProcess(t, binary, atState("list")...); output != "task-1\tProcess task\tfalse\n" {
		t.Fatalf("list after add = %q", output)
	}
	mustProcess(t, binary, atState("toggle", "task-1")...)
	if output := mustProcess(t, binary, atState("list")...); output != "task-1\tProcess task\ttrue\n" {
		t.Fatalf("list after toggle = %q", output)
	}
	mustProcess(t, binary, atState("reset", "task-1")...)
	if output := mustProcess(t, binary, atState("list")...); output != "task-1\tProcess task\tfalse\n" {
		t.Fatalf("list after reset = %q", output)
	}
	mustProcess(t, binary, atState("add", "Second task")...)
	mustProcess(t, binary, atState("clear")...)
	if output := mustProcess(t, binary, atState("list")...); output != "" {
		t.Fatalf("list after clear = %q, want empty", output)
	}

	data, err := os.ReadFile(statePath)
	if err != nil {
		t.Fatal(err)
	}
	var document struct {
		Tasks *[]json.RawMessage `json:"tasks"`
	}
	if err := json.Unmarshal(data, &document); err != nil {
		t.Fatalf("decode final state: %v", err)
	}
	if document.Tasks == nil || len(*document.Tasks) != 0 {
		t.Fatalf("final tasks = %s, want an empty collection", data)
	}
}

func TestProcessFailuresAreNonzero(t *testing.T) {
	binary := buildCLI(t)
	dir := t.TempDir()
	malformedPath := filepath.Join(dir, "malformed.json")
	if err := os.WriteFile(malformedPath, []byte("{"), 0o644); err != nil {
		t.Fatal(err)
	}
	missingParentPath := filepath.Join(dir, "missing-parent", "todo.json")

	tests := []struct {
		name string
		args []string
		want string
	}{
		{name: "missing arguments", want: "usage:"},
		{name: "missing state option", args: []string{"list"}, want: "-state"},
		{name: "malformed state", args: []string{"-state", malformedPath, "list"}, want: "decode state"},
		{name: "missing task", args: []string{"-state", filepath.Join(dir, "new.json"), "toggle", "task-missing"}, want: "not found"},
		{name: "state write failure", args: []string{"-state", missingParentPath, "add", "Task"}, want: "write state"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			stdout, stderr, err := runProcess(binary, test.args...)
			var exitError *exec.ExitError
			if !errors.As(err, &exitError) || exitError.ExitCode() == 0 {
				t.Fatalf("error = %v, want nonzero process exit; stdout %q, stderr %q", err, stdout, stderr)
			}
			if stdout != "" || !strings.Contains(stderr, "todo:") || !strings.Contains(stderr, test.want) {
				t.Fatalf("stdout = %q, stderr = %q; want diagnostic containing %q", stdout, stderr, test.want)
			}
		})
	}
}
