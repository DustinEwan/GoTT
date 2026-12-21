package todo

// Store tests are direct behavioral checks of JSON and filesystem behavior,
// not GoTT verification.

import (
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

func TestLoadStateMissingFileReturnsEmptyState(t *testing.T) {
	statePath := filepath.Join(t.TempDir(), "missing.json")
	current, err := loadState(statePath)
	if err != nil {
		t.Fatalf("loadState: %v", err)
	}
	if current.Tasks == nil || len(current.Tasks) != 0 {
		t.Fatalf("tasks = %#v, want non-nil empty collection", current.Tasks)
	}
	if _, err := os.Stat(statePath); !errors.Is(err, os.ErrNotExist) {
		t.Fatalf("loadState created a file or returned unexpected stat error: %v", err)
	}
}

func TestSaveLoadStateRoundTrip(t *testing.T) {
	statePath := filepath.Join(t.TempDir(), "todo.json")
	want := state{Tasks: []task{
		{ID: "task-1", Title: "Buy \"milk\"\nand bread", Done: false},
		{ID: "custom-7", Title: "Already done", Done: true},
	}}
	if err := saveState(statePath, want); err != nil {
		t.Fatalf("saveState: %v", err)
	}
	got, err := loadState(statePath)
	if err != nil {
		t.Fatalf("loadState after save: %v", err)
	}
	if !reflect.DeepEqual(got, want) {
		t.Fatalf("round-trip state = %#v, want %#v", got, want)
	}
}

func TestSaveStateWritesEmptyTasksArray(t *testing.T) {
	statePath := filepath.Join(t.TempDir(), "todo.json")
	if err := saveState(statePath, state{}); err != nil {
		t.Fatalf("saveState: %v", err)
	}
	data, err := os.ReadFile(statePath)
	if err != nil {
		t.Fatal(err)
	}
	var document struct {
		Tasks json.RawMessage `json:"tasks"`
	}
	if err := json.Unmarshal(data, &document); err != nil {
		t.Fatalf("decode saved state: %v", err)
	}
	if string(document.Tasks) != "[]" {
		t.Fatalf("tasks JSON = %s, want []", document.Tasks)
	}
	current, err := loadState(statePath)
	if err != nil {
		t.Fatalf("load empty saved state: %v", err)
	}
	if current.Tasks == nil || len(current.Tasks) != 0 {
		t.Fatalf("loaded tasks = %#v, want non-nil empty collection", current.Tasks)
	}
}

func TestLoadStateRejectsInvalidDocuments(t *testing.T) {
	tests := []struct {
		name     string
		contents string
		want     string
	}{
		{name: "malformed JSON", contents: `{`, want: "decode state"},
		{name: "trailing JSON", contents: `{"tasks":[]} {}`, want: "decode state"},
		{name: "invalid UTF-8", contents: "{\"tasks\":[{\"id\":\"task-1\",\"title\":\"\xff\",\"done\":false}]}", want: "invalid UTF-8"},
		{name: "top-level wrong type", contents: `[]`, want: "expected JSON object"},
		{name: "missing tasks", contents: `{}`, want: "tasks collection is required"},
		{name: "null tasks", contents: `{"tasks":null}`, want: "tasks collection is required"},
		{name: "wrong tasks type", contents: `{"tasks":{}}`, want: "decode state"},
		{name: "null task", contents: `{"tasks":[null]}`, want: "expected JSON object"},
		{name: "missing ID", contents: `{"tasks":[{"title":"Buy milk","done":false}]}`, want: "task id is required"},
		{name: "null ID", contents: `{"tasks":[{"id":null,"title":"Buy milk","done":false}]}`, want: "task id is required"},
		{name: "empty ID", contents: `{"tasks":[{"id":"","title":"Buy milk","done":false}]}`, want: "empty ID"},
		{name: "missing title", contents: `{"tasks":[{"id":"task-1","done":false}]}`, want: "task title is required"},
		{name: "null title", contents: `{"tasks":[{"id":"task-1","title":null,"done":false}]}`, want: "task title is required"},
		{name: "missing done", contents: `{"tasks":[{"id":"task-1","title":"Buy milk"}]}`, want: "task done flag is required"},
		{name: "null done", contents: `{"tasks":[{"id":"task-1","title":"Buy milk","done":null}]}`, want: "task done flag is required"},
		{name: "wrong ID type", contents: `{"tasks":[{"id":42,"title":"Buy milk","done":false}]}`, want: "decode state"},
		{name: "wrong title type", contents: `{"tasks":[{"id":"task-1","title":42,"done":false}]}`, want: "decode state"},
		{name: "wrong done type", contents: `{"tasks":[{"id":"task-1","title":"Buy milk","done":"false"}]}`, want: "decode state"},
		{name: "tasks case variant", contents: `{"Tasks":[]}`, want: `unknown key "Tasks"`},
		{name: "ID case variant", contents: `{"tasks":[{"ID":"task-1","title":"Buy milk","done":false}]}`, want: `unknown key "ID"`},
		{name: "title case variant", contents: `{"tasks":[{"id":"task-1","Title":"Buy milk","done":false}]}`, want: `unknown key "Title"`},
		{name: "done case variant", contents: `{"tasks":[{"id":"task-1","title":"Buy milk","Done":false}]}`, want: `unknown key "Done"`},
		{name: "unknown state key", contents: `{"tasks":[],"extra":true}`, want: `unknown key "extra"`},
		{name: "unknown task key", contents: `{"tasks":[{"id":"task-1","title":"Buy milk","done":false,"extra":true}]}`, want: `unknown key "extra"`},
		{name: "duplicate tasks key", contents: `{"tasks":[],"tasks":[]}`, want: `duplicate key "tasks"`},
		{name: "duplicate ID key", contents: `{"tasks":[{"id":"task-1","id":"task-2","title":"Buy milk","done":false}]}`, want: `duplicate key "id"`},
		{name: "duplicate title key", contents: `{"tasks":[{"id":"task-1","title":"one","title":"two","done":false}]}`, want: `duplicate key "title"`},
		{name: "duplicate done key", contents: `{"tasks":[{"id":"task-1","title":"Buy milk","done":false,"done":true}]}`, want: `duplicate key "done"`},
		{name: "duplicate ID", contents: `{"tasks":[{"id":"task-1","title":"one","done":false},{"id":"task-1","title":"two","done":true}]}`, want: "duplicate task ID"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			statePath := filepath.Join(t.TempDir(), "todo.json")
			if err := os.WriteFile(statePath, []byte(test.contents), 0o644); err != nil {
				t.Fatal(err)
			}
			_, err := loadState(statePath)
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("loadState error = %v, want error containing %q", err, test.want)
			}
		})
	}
}

func TestStoreFilesystemErrorsAreReturned(t *testing.T) {
	t.Run("read", func(t *testing.T) {
		dir := t.TempDir()
		blocker := filepath.Join(dir, "regular-file")
		if err := os.WriteFile(blocker, []byte("x"), 0o644); err != nil {
			t.Fatal(err)
		}
		statePath := filepath.Join(blocker, "todo.json")
		_, err := loadState(statePath)
		if err == nil || !strings.Contains(err.Error(), "read state") {
			t.Fatalf("error = %v, want read state error", err)
		}
	})

	t.Run("write", func(t *testing.T) {
		statePath := filepath.Join(t.TempDir(), "missing-parent", "todo.json")
		err := saveState(statePath, state{Tasks: []task{{ID: "task-1", Title: "Buy milk"}}})
		if err == nil || !strings.Contains(err.Error(), "write state") {
			t.Fatalf("error = %v, want write state error", err)
		}
	})

	t.Run("write to directory", func(t *testing.T) {
		statePath := t.TempDir()
		err := saveState(statePath, state{Tasks: []task{}})
		if err == nil || !strings.Contains(err.Error(), "write state") {
			t.Fatalf("error = %v, want write state error", err)
		}
	})
}
