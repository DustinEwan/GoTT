package leanbundle

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"sort"
	"strings"
	"sync"
)

const fakeLeanVersionOutput = "Lean (version 4.37.0, x86_64-unknown-linux-gnu, commit fake, Release)\n"

type fakeSnapshot struct {
	module string
	files  []string
}

type fakeRunner struct {
	mu             sync.Mutex
	commands       []Command
	snapshots      []fakeSnapshot
	versionOutput  string
	compileHandler func(cmd Command) (CommandResult, error)
	auditHandler   func(cmd Command) (CommandResult, error)
}

func (f *fakeRunner) Run(ctx context.Context, command Command) (CommandResult, error) {
	if ctx == nil {
		return CommandResult{}, fmt.Errorf("nil context")
	}
	cloned := Command{
		Path:          command.Path,
		Args:          append([]string(nil), command.Args...),
		Env:           append([]string(nil), command.Env...),
		Dir:           command.Dir,
		Stdin:         append([]byte(nil), command.Stdin...),
		WorkspaceRoot: command.WorkspaceRoot,
	}
	f.mu.Lock()
	f.commands = append(f.commands, cloned)
	compileHandler := f.compileHandler
	auditHandler := f.auditHandler
	versionOutput := f.versionOutput
	f.mu.Unlock()

	if len(command.Args) == 1 && command.Args[0] == "--version" {
		if versionOutput == "" {
			versionOutput = fakeLeanVersionOutput
		}
		return CommandResult{Stdout: []byte(versionOutput)}, nil
	}
	if len(command.Args) == 5 && command.Args[0] == "-R" && command.Args[2] == "-o" {
		files, err := listWorkspaceFiles(command.WorkspaceRoot)
		if err == nil {
			relative, relErr := filepath.Rel(command.WorkspaceRoot, command.Args[4])
			if relErr == nil {
				f.mu.Lock()
				f.snapshots = append(f.snapshots, fakeSnapshot{
					module: strings.TrimSuffix(filepath.ToSlash(relative), ".lean"),
					files:  files,
				})
				f.mu.Unlock()
			}
		}
		if compileHandler != nil {
			return compileHandler(command)
		}
		return defaultFakeCompile(command)
	}
	if len(command.Args) == 1 && command.Args[0] == "--stdin" {
		if auditHandler != nil {
			return auditHandler(command)
		}
		var out strings.Builder
		for _, line := range strings.Split(string(command.Stdin), "\n") {
			if strings.HasPrefix(line, "#print axioms ") {
				name := strings.TrimPrefix(line, "#print axioms ")
				fmt.Fprintf(&out, "'%s' does not depend on any axioms\n", name)
			}
		}
		return CommandResult{Stdout: []byte(out.String())}, nil
	}
	return CommandResult{}, fmt.Errorf("unexpected fake command args %v", command.Args)
}

func defaultFakeCompile(command Command) (CommandResult, error) {
	source, err := os.ReadFile(command.Args[4])
	if err != nil {
		return CommandResult{}, err
	}
	content := append([]byte("OLEAN:"), source...)
	if err := os.WriteFile(command.Args[3], content, 0600); err != nil {
		return CommandResult{}, err
	}
	return CommandResult{}, nil
}

func listWorkspaceFiles(root string) ([]string, error) {
	var files []string
	err := filepath.WalkDir(root, func(path string, entry os.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if path == root {
			return nil
		}
		relative, err := filepath.Rel(root, path)
		if err != nil {
			return err
		}
		if entry.IsDir() {
			files = append(files, filepath.ToSlash(relative)+"/")
		} else {
			files = append(files, filepath.ToSlash(relative))
		}
		return nil
	})
	sort.Strings(files)
	return files, err
}

func newFakeOptions(t interface {
	Helper()
	TempDir() string
	Fatalf(string, ...any)
}, runner Runner) (Options, string) {
	t.Helper()
	base := t.TempDir()
	workParent := filepath.Join(base, "workspaces")
	if err := os.Mkdir(workParent, 0700); err != nil {
		t.Fatalf("mkdir fake workspace parent: %v", err)
	}
	toolchainDir := filepath.Join(base, "toolchain")
	if err := os.Mkdir(toolchainDir, 0700); err != nil {
		t.Fatalf("mkdir fake toolchain: %v", err)
	}
	leanPath := filepath.Join(toolchainDir, "lean")
	if err := os.WriteFile(leanPath, []byte("#!/bin/sh\nexit 0\n"), 0700); err != nil {
		t.Fatalf("write fake lean: %v", err)
	}
	elanHome := filepath.Join(toolchainDir, "elan")
	if err := os.Mkdir(elanHome, 0700); err != nil {
		t.Fatalf("mkdir fake elan: %v", err)
	}
	return Options{
		TempParent: workParent,
		Toolchain: Toolchain{
			LeanPath: leanPath,
			ELANHome: elanHome,
		},
		Runner: runner,
	}, workParent
}

func assertDirEmpty(t interface {
	Helper()
	Fatalf(string, ...any)
}, dir string) {
	t.Helper()
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatalf("read dir %s: %v", dir, err)
	}
	if len(entries) != 0 {
		names := make([]string, 0, len(entries))
		for _, entry := range entries {
			names = append(names, entry.Name())
		}
		t.Fatalf("expected %s to be empty, found %v", dir, names)
	}
}
