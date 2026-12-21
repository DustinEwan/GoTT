package todo

// These adapter tests provide direct behavioral evidence only; they are not
// GoTT verification of the CLI, persistence, or whole application.

import (
	"bytes"
	"encoding/json"
	"errors"
	"io"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

type testTask struct {
	ID    string `json:"id"`
	Title string `json:"title"`
	Done  bool   `json:"done"`
}

type testState struct {
	Tasks []testTask `json:"tasks"`
}

func runAtPath(t *testing.T, statePath string, args ...string) (string, string, error) {
	t.Helper()
	commandArgs := append([]string{"-state", statePath}, args...)
	var stdout bytes.Buffer
	var stderr bytes.Buffer
	err := Run(commandArgs, &stdout, &stderr)
	return stdout.String(), stderr.String(), err
}

func mustRunAtPath(t *testing.T, statePath string, args ...string) string {
	t.Helper()
	stdout, stderr, err := runAtPath(t, statePath, args...)
	if err != nil {
		t.Fatalf("Run %v: %v (stderr %q)", args, err, stderr)
	}
	if stderr != "" {
		t.Fatalf("Run %v stderr = %q, want empty", args, stderr)
	}
	return stdout
}

func readTestTasks(t *testing.T, statePath string) []testTask {
	t.Helper()
	data, err := os.ReadFile(statePath)
	if err != nil {
		t.Fatalf("read state: %v", err)
	}
	var document testState
	if err := json.Unmarshal(data, &document); err != nil {
		t.Fatalf("decode state: %v", err)
	}
	if document.Tasks == nil {
		t.Fatalf("tasks collection is null or missing in %s", data)
	}
	return document.Tasks
}

func TestAddCommandPersistsTasks(t *testing.T) {
	statePath := filepath.Join(t.TempDir(), "todo.json")

	if output := mustRunAtPath(t, statePath, "add", "Buy milk"); output != "" {
		t.Fatalf("add output = %q, want no output", output)
	}
	tasks := readTestTasks(t, statePath)
	if len(tasks) != 1 {
		t.Fatalf("task count = %d, want 1", len(tasks))
	}
	if tasks[0].ID != "task-1" || tasks[0].Title != "Buy milk" || tasks[0].Done {
		t.Fatalf("first task = %+v, want task-1/Buy milk/done=false", tasks[0])
	}

	mustRunAtPath(t, statePath, "add", "Write tests")
	tasks = readTestTasks(t, statePath)
	if len(tasks) != 2 {
		t.Fatalf("task count after reload = %d, want 2", len(tasks))
	}
	if tasks[0].ID != "task-1" || tasks[1].ID != "task-2" {
		t.Fatalf("task IDs = %q, %q; want stable task-1, task-2", tasks[0].ID, tasks[1].ID)
	}
	if tasks[0].Title != "Buy milk" || tasks[0].Done || tasks[1].Title != "Write tests" || tasks[1].Done {
		t.Fatalf("tasks after reload = %+v, want original tasks with done=false", tasks)
	}
}

func TestListCommandPrintsEveryTask(t *testing.T) {
	statePath := filepath.Join(t.TempDir(), "todo.json")
	mustRunAtPath(t, statePath, "add", "Buy milk")
	mustRunAtPath(t, statePath, "add", "Write tests")
	mustRunAtPath(t, statePath, "toggle", "task-2")

	output := mustRunAtPath(t, statePath, "list")
	want := "task-1\tBuy milk\tfalse\ntask-2\tWrite tests\ttrue\n"
	if output != want {
		t.Fatalf("list output = %q, want %q", output, want)
	}
}

func TestListCommandUsesEmptyStateForMissingFile(t *testing.T) {
	statePath := filepath.Join(t.TempDir(), "not-created.json")
	output := mustRunAtPath(t, statePath, "list")
	if output != "" {
		t.Fatalf("list output = %q, want empty", output)
	}
	if _, err := os.Stat(statePath); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("list created state file or returned unexpected stat error: %v", err)
	}
}

func TestToggleCommandPersistsNextTransitions(t *testing.T) {
	statePath := filepath.Join(t.TempDir(), "todo.json")
	mustRunAtPath(t, statePath, "add", "Buy milk")

	mustRunAtPath(t, statePath, "toggle", "task-1")
	tasks := readTestTasks(t, statePath)
	if len(tasks) != 1 || tasks[0].ID != "task-1" || tasks[0].Title != "Buy milk" || !tasks[0].Done {
		t.Fatalf("tasks after first toggle = %+v, want original task with done=true", tasks)
	}
	if output := mustRunAtPath(t, statePath, "list"); output != "task-1\tBuy milk\ttrue\n" {
		t.Fatalf("list after toggle = %q", output)
	}

	mustRunAtPath(t, statePath, "toggle", "task-1")
	tasks = readTestTasks(t, statePath)
	if len(tasks) != 1 || tasks[0].ID != "task-1" || tasks[0].Title != "Buy milk" || tasks[0].Done {
		t.Fatalf("tasks after second toggle = %+v, want original task with done=false", tasks)
	}
}

func TestResetCommandPersistsResetTransitions(t *testing.T) {
	statePath := filepath.Join(t.TempDir(), "todo.json")
	mustRunAtPath(t, statePath, "add", "Buy milk")
	mustRunAtPath(t, statePath, "toggle", "task-1")

	mustRunAtPath(t, statePath, "reset", "task-1")
	tasks := readTestTasks(t, statePath)
	if len(tasks) != 1 || tasks[0].ID != "task-1" || tasks[0].Title != "Buy milk" || tasks[0].Done {
		t.Fatalf("tasks after reset = %+v, want original task with done=false", tasks)
	}

	// Reset is also a no-op when the addressed task is already incomplete.
	mustRunAtPath(t, statePath, "reset", "task-1")
	tasks = readTestTasks(t, statePath)
	if len(tasks) != 1 || tasks[0].ID != "task-1" || tasks[0].Done {
		t.Fatalf("tasks after repeated reset = %+v, want done=false", tasks)
	}
	if output := mustRunAtPath(t, statePath, "list"); output != "task-1\tBuy milk\tfalse\n" {
		t.Fatalf("list after reset = %q", output)
	}
}

func TestClearCommandPersistsEmptyCollection(t *testing.T) {
	statePath := filepath.Join(t.TempDir(), "todo.json")
	mustRunAtPath(t, statePath, "add", "Buy milk")
	mustRunAtPath(t, statePath, "add", "Write tests")

	mustRunAtPath(t, statePath, "clear")
	if tasks := readTestTasks(t, statePath); len(tasks) != 0 {
		t.Fatalf("tasks after clear = %+v, want none", tasks)
	}
	if output := mustRunAtPath(t, statePath, "list"); output != "" {
		t.Fatalf("list after clear = %q, want empty", output)
	}
}

func TestToggleAndResetRejectMissingTaskIDs(t *testing.T) {
	statePath := filepath.Join(t.TempDir(), "todo.json")
	mustRunAtPath(t, statePath, "add", "Buy milk")
	before, err := os.ReadFile(statePath)
	if err != nil {
		t.Fatal(err)
	}

	for _, command := range []string{"toggle", "reset"} {
		t.Run(command, func(t *testing.T) {
			stdout, stderr, err := runAtPath(t, statePath, command, "task-missing")
			if err == nil || !strings.Contains(err.Error(), "not found") {
				t.Fatalf("error = %v, want missing task error", err)
			}
			if stdout != "" || !strings.Contains(stderr, "todo:") || !strings.Contains(stderr, "not found") {
				t.Fatalf("stdout = %q, stderr = %q; want clean missing-task diagnostic", stdout, stderr)
			}
			after, readErr := os.ReadFile(statePath)
			if readErr != nil {
				t.Fatal(readErr)
			}
			if !bytes.Equal(after, before) {
				t.Fatalf("state changed after failed %s:\nbefore %s\nafter %s", command, before, after)
			}
		})
	}
}

func TestAllCommandsRejectInvalidStateWithoutOverwritingIt(t *testing.T) {
	tests := []struct {
		name     string
		contents []byte
		want     string
	}{
		{name: "malformed JSON", contents: []byte("{not valid JSON"), want: "decode state"},
		{name: "invalid UTF-8", contents: []byte("{\"tasks\":[{\"id\":\"task-1\",\"title\":\"\xff\",\"done\":false}]}"), want: "invalid UTF-8"},
		{name: "case variant key", contents: []byte(`{"Tasks":[]}`), want: `unknown key "Tasks"`},
		{name: "unknown key", contents: []byte(`{"tasks":[],"extra":true}`), want: `unknown key "extra"`},
		{name: "duplicate key", contents: []byte(`{"tasks":[{"id":"task-1","id":"task-2","title":"Buy milk","done":false}]}`), want: `duplicate key "id"`},
		{name: "schema invalid", contents: []byte(`{"tasks":[{"id":"task-1","title":"Buy milk"}]}`), want: "task done flag is required"},
	}
	commands := [][]string{
		{"add", "Buy milk"},
		{"list"},
		{"toggle", "task-1"},
		{"reset", "task-1"},
		{"clear"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			statePath := filepath.Join(t.TempDir(), "todo.json")
			if err := os.WriteFile(statePath, test.contents, 0o644); err != nil {
				t.Fatal(err)
			}
			for _, args := range commands {
				t.Run(strings.Join(args, "_"), func(t *testing.T) {
					stdout, stderr, err := runAtPath(t, statePath, args...)
					if err == nil || !strings.Contains(err.Error(), test.want) {
						t.Fatalf("error = %v, want error containing %q", err, test.want)
					}
					if stdout != "" || !strings.Contains(stderr, test.want) {
						t.Fatalf("stdout = %q, stderr = %q; want diagnostic containing %q", stdout, stderr, test.want)
					}
					after, readErr := os.ReadFile(statePath)
					if readErr != nil {
						t.Fatal(readErr)
					}
					if !bytes.Equal(after, test.contents) {
						t.Fatalf("state changed after rejected input:\nbefore %q\nafter %q", test.contents, after)
					}
				})
			}
		})
	}
}

type failingWriter struct {
	err error
}

func (writer failingWriter) Write([]byte) (int, error) {
	return 0, writer.err
}

type shortWriter struct{}

func (shortWriter) Write(p []byte) (int, error) {
	return len(p) - 1, nil
}

func TestListOutputErrorsAreObservable(t *testing.T) {
	statePath := filepath.Join(t.TempDir(), "todo.json")
	mustRunAtPath(t, statePath, "add", "Buy milk")
	commandArgs := []string{"-state", statePath, "list"}

	injected := errors.New("injected output failure")
	var stderr bytes.Buffer
	if err := Run(commandArgs, failingWriter{err: injected}, &stderr); !errors.Is(err, injected) {
		t.Fatalf("error = %v, want injected output error", err)
	}
	if !strings.Contains(stderr.String(), "write output") {
		t.Fatalf("stderr = %q, want output diagnostic", stderr.String())
	}

	stderr.Reset()
	if err := Run(commandArgs, shortWriter{}, &stderr); !errors.Is(err, io.ErrShortWrite) {
		t.Fatalf("error = %v, want io.ErrShortWrite", err)
	}
}

func TestStderrDiagnosticWriteErrorsAreJoinedWithCommandError(t *testing.T) {
	statePath := filepath.Join(t.TempDir(), "todo.json")
	mustRunAtPath(t, statePath, "add", "Buy milk")
	commandArgs := []string{"-state", statePath, "list"}
	commandErr := errors.New("injected command failure")
	diagnosticErr := errors.New("injected diagnostic failure")

	tests := []struct {
		name   string
		stderr io.Writer
		want   error
	}{
		{name: "failing writer", stderr: failingWriter{err: diagnosticErr}, want: diagnosticErr},
		{name: "short writer", stderr: shortWriter{}, want: io.ErrShortWrite},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			err := Run(commandArgs, failingWriter{err: commandErr}, test.stderr)
			if !errors.Is(err, commandErr) {
				t.Fatalf("error = %v, want original command error %v", err, commandErr)
			}
			if !errors.Is(err, test.want) {
				t.Fatalf("error = %v, want diagnostic write error %v", err, test.want)
			}
			if !strings.Contains(err.Error(), "write output") || !strings.Contains(err.Error(), "write diagnostic") {
				t.Fatalf("error = %q, want both output and diagnostic context", err)
			}
		})
	}
}

func TestInvalidUsageIsRejected(t *testing.T) {
	statePath := filepath.Join(t.TempDir(), "todo.json")
	tests := []struct {
		name string
		args []string
	}{
		{name: "no arguments"},
		{name: "missing state value", args: []string{"-state"}},
		{name: "empty state", args: []string{"-state", "", "list"}},
		{name: "missing state option", args: []string{"list"}},
		{name: "missing command", args: []string{"-state", statePath}},
		{name: "unknown flag", args: []string{"-state", statePath, "-unknown"}},
		{name: "unknown command", args: []string{"-state", statePath, "unknown"}},
		{name: "add missing title", args: []string{"-state", statePath, "add"}},
		{name: "add extra argument", args: []string{"-state", statePath, "add", "one", "two"}},
		{name: "list extra argument", args: []string{"-state", statePath, "list", "extra"}},
		{name: "toggle missing ID", args: []string{"-state", statePath, "toggle"}},
		{name: "toggle extra argument", args: []string{"-state", statePath, "toggle", "task-1", "extra"}},
		{name: "reset missing ID", args: []string{"-state", statePath, "reset"}},
		{name: "reset extra argument", args: []string{"-state", statePath, "reset", "task-1", "extra"}},
		{name: "clear extra argument", args: []string{"-state", statePath, "clear", "extra"}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			var stdout bytes.Buffer
			var stderr bytes.Buffer
			err := Run(test.args, &stdout, &stderr)
			if err == nil || !strings.Contains(err.Error(), "usage:") {
				t.Fatalf("error = %v, want usage error", err)
			}
			if stdout.Len() != 0 || !strings.Contains(stderr.String(), "todo:") || !strings.Contains(stderr.String(), "usage:") {
				t.Fatalf("stdout = %q, stderr = %q; want usage diagnostic", stdout.String(), stderr.String())
			}
			if _, statErr := os.Stat(statePath); !errors.Is(statErr, os.ErrNotExist) {
				t.Fatalf("invalid invocation created state or returned unexpected stat error: %v", statErr)
			}
		})
	}
}
