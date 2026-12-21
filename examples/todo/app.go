package todo

import (
	"errors"
	"flag"
	"fmt"
	"io"
)

const usage = `usage:
  todo -state <path> add <title>
  todo -state <path> list
  todo -state <path> toggle <id>
  todo -state <path> reset <id>
  todo -state <path> clear`

// Run executes the todo command adapter. CLI parsing, persistence, and process
// I/O are application behavior, not part of the pure Next/Reset claims.
func Run(args []string, stdout, stderr io.Writer) error {
	if err := run(args, stdout); err != nil {
		if writeErr := writeOutput(stderr, fmt.Sprintf("todo: %v\n", err)); writeErr != nil {
			return errors.Join(err, fmt.Errorf("write diagnostic: %w", writeErr))
		}
		return err
	}
	return nil
}

func run(args []string, stdout io.Writer) error {
	flags := flag.NewFlagSet("todo", flag.ContinueOnError)
	flags.SetOutput(io.Discard)
	statePath := flags.String("state", "", "JSON state file")
	if err := flags.Parse(args); err != nil {
		return usageError("%v", err)
	}
	if *statePath == "" {
		return usageError("-state <path> is required")
	}

	commandArgs := flags.Args()
	if len(commandArgs) == 0 {
		return usageError("a command is required")
	}
	command := commandArgs[0]
	switch command {
	case "add":
		if len(commandArgs) != 2 {
			return usageError("add requires exactly one title")
		}
	case "list", "clear":
		if len(commandArgs) != 1 {
			return usageError("%s takes no arguments", command)
		}
	case "toggle", "reset":
		if len(commandArgs) != 2 {
			return usageError("%s requires exactly one task ID", command)
		}
	default:
		return usageError("unknown command %q", command)
	}

	current, err := loadState(*statePath)
	if err != nil {
		return err
	}

	switch command {
	case "add":
		current.Tasks = append(current.Tasks, task{
			ID:    nextTaskID(current.Tasks),
			Title: commandArgs[1],
			Done:  false,
		})
		return saveState(*statePath, current)
	case "list":
		for _, item := range current.Tasks {
			line := fmt.Sprintf("%s\t%s\t%t\n", item.ID, item.Title, item.Done)
			if err := writeOutput(stdout, line); err != nil {
				return fmt.Errorf("write output: %w", err)
			}
		}
		return nil
	case "toggle":
		index := findTask(current.Tasks, commandArgs[1])
		if index < 0 {
			return fmt.Errorf("task %q not found", commandArgs[1])
		}
		current.Tasks[index].Done = Next(current.Tasks[index].Done, true)
		return saveState(*statePath, current)
	case "reset":
		index := findTask(current.Tasks, commandArgs[1])
		if index < 0 {
			return fmt.Errorf("task %q not found", commandArgs[1])
		}
		current.Tasks[index].Done = Reset(current.Tasks[index].Done, true)
		return saveState(*statePath, current)
	case "clear":
		current.Tasks = make([]task, 0)
		return saveState(*statePath, current)
	default:
		return fmt.Errorf("unhandled command %q", command)
	}
}

func usageError(format string, args ...any) error {
	return fmt.Errorf("%s\n%s", fmt.Sprintf(format, args...), usage)
}

func nextTaskID(tasks []task) string {
	used := make(map[string]struct{}, len(tasks))
	for _, item := range tasks {
		used[item.ID] = struct{}{}
	}
	for number := 1; ; number++ {
		id := fmt.Sprintf("task-%d", number)
		if _, exists := used[id]; !exists {
			return id
		}
	}
}

func findTask(tasks []task, id string) int {
	for index := range tasks {
		if tasks[index].ID == id {
			return index
		}
	}
	return -1
}

func writeOutput(writer io.Writer, text string) error {
	written, err := io.WriteString(writer, text)
	if err != nil {
		return err
	}
	if written != len(text) {
		return io.ErrShortWrite
	}
	return nil
}
