package todo

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"unicode/utf8"
)

type task struct {
	ID    string `json:"id"`
	Title string `json:"title"`
	Done  bool   `json:"done"`
}

// unmarshalObject decodes one JSON object with exact, case-sensitive keys. It
// rejects unknown and duplicate keys instead of applying encoding/json's
// default struct-field matching rules.
func unmarshalObject(data []byte, handlers map[string]func(json.RawMessage) error) error {
	decoder := json.NewDecoder(bytes.NewReader(data))
	token, err := decoder.Token()
	if err != nil {
		return err
	}
	if delimiter, ok := token.(json.Delim); !ok || delimiter != '{' {
		return errors.New("expected JSON object")
	}

	seen := make(map[string]struct{}, len(handlers))
	for decoder.More() {
		token, err := decoder.Token()
		if err != nil {
			return err
		}
		key, ok := token.(string)
		if !ok {
			return errors.New("expected JSON object key")
		}
		if _, exists := seen[key]; exists {
			return fmt.Errorf("duplicate key %q", key)
		}
		seen[key] = struct{}{}

		handle, known := handlers[key]
		if !known {
			return fmt.Errorf("unknown key %q", key)
		}
		var value json.RawMessage
		if err := decoder.Decode(&value); err != nil {
			return err
		}
		if err := handle(value); err != nil {
			return fmt.Errorf("%s: %w", key, err)
		}
	}
	if _, err := decoder.Token(); err != nil {
		return err
	}
	if _, err := decoder.Token(); err != io.EOF {
		if err != nil {
			return err
		}
		return errors.New("unexpected data after JSON object")
	}
	return nil
}

// UnmarshalJSON requires exactly the id, title, and done fields. Pointer fields
// distinguish missing and null values from valid zero values.
func (t *task) UnmarshalJSON(data []byte) error {
	var id, title *string
	var done *bool
	if err := unmarshalObject(data, map[string]func(json.RawMessage) error{
		"id": func(value json.RawMessage) error {
			return json.Unmarshal(value, &id)
		},
		"title": func(value json.RawMessage) error {
			return json.Unmarshal(value, &title)
		},
		"done": func(value json.RawMessage) error {
			return json.Unmarshal(value, &done)
		},
	}); err != nil {
		return err
	}
	if id == nil {
		return errors.New("task id is required")
	}
	if title == nil {
		return errors.New("task title is required")
	}
	if done == nil {
		return errors.New("task done flag is required")
	}
	*t = task{ID: *id, Title: *title, Done: *done}
	return nil
}

type state struct {
	Tasks []task `json:"tasks"`
}

// UnmarshalJSON requires a non-null tasks array and rejects every other key.
func (s *state) UnmarshalJSON(data []byte) error {
	var tasks *[]task
	found := false
	if err := unmarshalObject(data, map[string]func(json.RawMessage) error{
		"tasks": func(value json.RawMessage) error {
			found = true
			if err := json.Unmarshal(value, &tasks); err != nil {
				return err
			}
			if tasks == nil {
				return errors.New("tasks collection is required")
			}
			return nil
		},
	}); err != nil {
		return err
	}
	if !found {
		return errors.New("tasks collection is required")
	}
	if *tasks == nil {
		*tasks = make([]task, 0)
	}
	*s = state{Tasks: *tasks}
	return nil
}

func loadState(path string) (state, error) {
	data, err := os.ReadFile(path)
	if errors.Is(err, os.ErrNotExist) {
		return state{Tasks: make([]task, 0)}, nil
	}
	if err != nil {
		return state{}, fmt.Errorf("read state %q: %w", path, err)
	}

	if !utf8.Valid(data) {
		return state{}, fmt.Errorf("decode state %q: invalid UTF-8", path)
	}

	var current state
	if err := json.Unmarshal(data, &current); err != nil {
		return state{}, fmt.Errorf("decode state %q: %w", path, err)
	}
	if current.Tasks == nil {
		current.Tasks = make([]task, 0)
	}
	seen := make(map[string]struct{}, len(current.Tasks))
	for index, item := range current.Tasks {
		if item.ID == "" {
			return state{}, fmt.Errorf("decode state %q: task %d has an empty ID", path, index)
		}
		if _, exists := seen[item.ID]; exists {
			return state{}, fmt.Errorf("decode state %q: duplicate task ID %q", path, item.ID)
		}
		seen[item.ID] = struct{}{}
	}
	return current, nil
}

func saveState(path string, current state) error {
	if current.Tasks == nil {
		current.Tasks = make([]task, 0)
	}
	data, err := json.MarshalIndent(current, "", "  ")
	if err != nil {
		return fmt.Errorf("encode state %q: %w", path, err)
	}
	data = append(data, '\n')
	if err := os.WriteFile(path, data, 0o644); err != nil {
		return fmt.Errorf("write state %q: %w", path, err)
	}
	return nil
}
