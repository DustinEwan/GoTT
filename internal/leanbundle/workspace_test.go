package leanbundle

import (
	"context"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestWorkspaceCompileTopologicalAndIsolatedEnvironment(t *testing.T) {
	runner := &fakeRunner{}
	options, workParent := newFakeOptions(t, runner)
	workspace, err := NewWorkspace(options)
	if err != nil {
		t.Fatalf("NewWorkspace: %v", err)
	}
	bundle, err := NewBundle([]Module{
		module("Alpha", "import Beta\ndef Alpha.x := Beta.x\n"),
		module("Beta", "def Beta.x := 1\n"),
	})
	if err != nil {
		t.Fatalf("NewBundle: %v", err)
	}
	if err := workspace.CompileApp(context.Background(), bundle); err != nil {
		t.Fatalf("CompileApp: %v", err)
	}
	root := workspace.root
	if got := strings.Join(workspace.CompiledModules(), ","); got != "Beta,Alpha" {
		t.Fatalf("CompiledModules = %q, want Beta,Alpha", got)
	}
	if len(runner.commands) != 3 {
		t.Fatalf("commands = %d, want 3 (version, Beta, Alpha)", len(runner.commands))
	}
	version := runner.commands[0]
	if strings.Join(version.Args, " ") != "--version" {
		t.Fatalf("first command args = %v, want --version", version.Args)
	}
	wantEnv := []string{
		"ELAN_HOME=" + options.Toolchain.ELANHome,
		"ELAN_TOOLCHAIN=" + PinnedLeanToolchain,
		"LEAN_PATH=" + root,
		"PWD=" + root,
	}
	for index, command := range runner.commands {
		if command.Path != options.Toolchain.LeanPath {
			t.Errorf("command %d path = %q", index, command.Path)
		}
		if strings.Join(command.Env, "\n") != strings.Join(wantEnv, "\n") {
			t.Errorf("command %d env = %v, want %v", index, command.Env, wantEnv)
		}
		for _, entry := range command.Env {
			if strings.HasPrefix(entry, "HOME=") || strings.HasPrefix(entry, "PATH=") || strings.Contains(entry, "GOTT_SECRET") {
				t.Errorf("command %d env leaked caller path/secret: %q", index, entry)
			}
		}
		if command.Dir != root || command.WorkspaceRoot != root {
			t.Errorf("command %d dir=%q workspaceRoot=%q, want %q", index, command.Dir, command.WorkspaceRoot, root)
		}
	}
	betaCompile := runner.commands[1]
	if strings.Join(betaCompile.Args[:4], "|") != "-R|"+root+"|-o|"+filepath.Join(root, "Beta.olean") {
		t.Errorf("Beta compile args = %v", betaCompile.Args)
	}
	if betaCompile.Args[4] != filepath.Join(root, "Beta.lean") {
		t.Errorf("Beta compile source = %q", betaCompile.Args[4])
	}
	alphaCompile := runner.commands[2]
	if alphaCompile.Args[3] != filepath.Join(root, "Alpha.olean") || alphaCompile.Args[4] != filepath.Join(root, "Alpha.lean") {
		t.Errorf("Alpha compile args = %v", alphaCompile.Args)
	}
	if len(runner.snapshots) != 2 {
		t.Fatalf("snapshots = %d, want 2", len(runner.snapshots))
	}
	if got := strings.Join(runner.snapshots[0].files, ","); got != "Alpha.lean,Beta.lean" {
		t.Fatalf("snapshot before Beta = %s", got)
	}
	if got := strings.Join(runner.snapshots[1].files, ","); got != "Alpha.lean,Beta.lean,Beta.olean" {
		t.Fatalf("snapshot before Alpha = %s", got)
	}
	if _, err := os.Stat(filepath.Join(root, "Alpha.olean")); err != nil {
		t.Fatalf("Alpha.olean missing before close: %v", err)
	}
	if err := workspace.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	if err := workspace.Close(); err != nil {
		t.Fatalf("second Close: %v", err)
	}
	if _, err := os.Lstat(root); !os.IsNotExist(err) {
		t.Fatalf("workspace root still exists after Close: %v", err)
	}
	assertDirEmpty(t, workParent)
}

func TestCompileBundleOneShotCleansUp(t *testing.T) {
	runner := &fakeRunner{}
	options, workParent := newFakeOptions(t, runner)
	result, err := CompileBundle(context.Background(), options, []Module{
		module("Alpha", "import Beta\ndef Alpha.x := 1\n"),
		module("Beta", "def Beta.x := 1\n"),
	})
	if err != nil {
		t.Fatalf("CompileBundle: %v", err)
	}
	if strings.Join(result.CompileOrder, ",") != "Beta,Alpha" {
		t.Fatalf("CompileOrder = %v", result.CompileOrder)
	}
	assertDirEmpty(t, workParent)
}

func TestWorkspaceRejectsBadCompilerBehaviorAndCleansUp(t *testing.T) {
	cases := map[string]struct {
		version    string
		handler    func(Command) (CommandResult, error)
		checkError func(*testing.T, error, *fakeRunner)
	}{
		"wrong version": {
			version: "Lean (version 4.37.1, x86_64-unknown-linux-gnu, commit fake, Release)\n",
			checkError: func(t *testing.T, err error, runner *fakeRunner) {
				if err == nil || !strings.Contains(err.Error(), "pinned version") {
					t.Fatalf("error = %v, want pinned version error", err)
				}
				if len(runner.commands) != 1 {
					t.Fatalf("commands = %d, want only version probe", len(runner.commands))
				}
			},
		},
		"compile exit error": {
			handler: func(Command) (CommandResult, error) {
				return CommandResult{Stdout: []byte("out"), Stderr: []byte("err")}, fmt.Errorf("exit status 1")
			},
			checkError: func(t *testing.T, err error, _ *fakeRunner) {
				if err == nil || !strings.Contains(err.Error(), "compile module") {
					t.Fatalf("error = %v, want compile error", err)
				}
			},
		},
		"compile stdout": {
			handler: func(command Command) (CommandResult, error) {
				if _, err := defaultFakeCompile(command); err != nil {
					return CommandResult{}, err
				}
				return CommandResult{Stdout: []byte("unexpected")}, nil
			},
			checkError: func(t *testing.T, err error, _ *fakeRunner) {
				if err == nil || !strings.Contains(err.Error(), "unexpected output") {
					t.Fatalf("error = %v, want unexpected output error", err)
				}
			},
		},
		"compile stderr": {
			handler: func(command Command) (CommandResult, error) {
				if _, err := defaultFakeCompile(command); err != nil {
					return CommandResult{}, err
				}
				return CommandResult{Stderr: []byte("warning")}, nil
			},
			checkError: func(t *testing.T, err error, _ *fakeRunner) {
				if err == nil || !strings.Contains(err.Error(), "unexpected output") {
					t.Fatalf("error = %v, want unexpected output error", err)
				}
			},
		},
		"missing olean": {
			handler: func(Command) (CommandResult, error) { return CommandResult{}, nil },
			checkError: func(t *testing.T, err error, _ *fakeRunner) {
				if err == nil || !strings.Contains(err.Error(), "missing expected file") {
					t.Fatalf("error = %v, want missing expected file error", err)
				}
			},
		},
		"empty olean": {
			handler: func(command Command) (CommandResult, error) {
				return CommandResult{}, os.WriteFile(command.Args[3], nil, 0600)
			},
			checkError: func(t *testing.T, err error, _ *fakeRunner) {
				if err == nil || !strings.Contains(err.Error(), "empty") {
					t.Fatalf("error = %v, want empty artifact error", err)
				}
			},
		},
		"extra artifact": {
			handler: func(command Command) (CommandResult, error) {
				if _, err := defaultFakeCompile(command); err != nil {
					return CommandResult{}, err
				}
				return CommandResult{}, os.WriteFile(filepath.Join(command.WorkspaceRoot, "Extra.txt"), []byte("x"), 0600)
			},
			checkError: func(t *testing.T, err error, _ *fakeRunner) {
				if err == nil || !strings.Contains(err.Error(), "unexpected artifact") {
					t.Fatalf("error = %v, want unexpected artifact error", err)
				}
			},
		},
		"extra directory": {
			handler: func(command Command) (CommandResult, error) {
				if _, err := defaultFakeCompile(command); err != nil {
					return CommandResult{}, err
				}
				return CommandResult{}, os.Mkdir(filepath.Join(command.WorkspaceRoot, "ExtraDir"), 0700)
			},
			checkError: func(t *testing.T, err error, _ *fakeRunner) {
				if err == nil || !strings.Contains(err.Error(), "unexpected directory") {
					t.Fatalf("error = %v, want unexpected directory error", err)
				}
			},
		},
		"symlink artifact": {
			handler: func(command Command) (CommandResult, error) {
				if _, err := defaultFakeCompile(command); err != nil {
					return CommandResult{}, err
				}
				return CommandResult{}, os.Symlink(command.Args[4], filepath.Join(command.WorkspaceRoot, "ExtraLink"))
			},
			checkError: func(t *testing.T, err error, _ *fakeRunner) {
				if err == nil || !strings.Contains(err.Error(), "symlink") {
					t.Fatalf("error = %v, want symlink error", err)
				}
			},
		},
	}
	for name, tc := range cases {
		t.Run(name, func(t *testing.T) {
			runner := &fakeRunner{versionOutput: tc.version, compileHandler: tc.handler}
			options, workParent := newFakeOptions(t, runner)
			workspace, err := NewWorkspace(options)
			if err != nil {
				t.Fatalf("NewWorkspace: %v", err)
			}
			bundle, err := NewBundle([]Module{module("A", "def A.x := 1\n")})
			if err != nil {
				t.Fatalf("NewBundle: %v", err)
			}
			compileErr := workspace.CompileApp(context.Background(), bundle)
			root := workspace.root
			tc.checkError(t, compileErr, runner)
			if err := workspace.Close(); err != nil {
				t.Fatalf("Close: %v", err)
			}
			if _, err := os.Lstat(root); !os.IsNotExist(err) {
				t.Fatalf("workspace root still exists after failed compile: %v", err)
			}
			assertDirEmpty(t, workParent)
		})
	}
}

func TestWorkspaceRejectsInvalidGeneratedAndDuplicateModules(t *testing.T) {
	runner := &fakeRunner{}
	options, _ := newFakeOptions(t, runner)
	workspace, err := NewWorkspace(options)
	if err != nil {
		t.Fatalf("NewWorkspace: %v", err)
	}
	defer func() {
		if err := workspace.Close(); err != nil {
			t.Errorf("Close: %v", err)
		}
	}()
	if err := workspace.CompileGenerated(context.Background(), []Module{module("NotGenerated", "def NotGenerated.x := 1\n")}); err == nil {
		t.Fatal("CompileGenerated accepted app module name")
	}
	if err := workspace.CompileGenerated(context.Background(), nil); err == nil {
		t.Fatal("CompileGenerated accepted empty module set")
	}
	runtimeModule := module(ModuleRuntime, "namespace GoTT.Runtime\nend GoTT.Runtime\n")
	if err := workspace.CompileGenerated(context.Background(), []Module{runtimeModule}); err != nil {
		t.Fatalf("CompileGenerated runtime: %v", err)
	}
	if err := workspace.CompileGenerated(context.Background(), []Module{runtimeModule}); err == nil || !strings.Contains(err.Error(), "already contains") {
		t.Fatalf("duplicate compile error = %v, want already contains error", err)
	}
}

func TestWorkspaceAuditAxiomsUnit(t *testing.T) {
	const closureA = "A.x"
	const closureB = "A.y"
	prepare := func(t *testing.T, handler func(Command) (CommandResult, error)) (*Workspace, *fakeRunner, Options, string, string) {
		t.Helper()
		runner := &fakeRunner{auditHandler: handler}
		options, workParent := newFakeOptions(t, runner)
		workspace, err := NewWorkspace(options)
		if err != nil {
			t.Fatalf("NewWorkspace: %v", err)
		}
		bundle, err := NewBundle([]Module{module("A", "def A.x := 1\ndef A.y := 2\n")})
		if err != nil {
			t.Fatalf("NewBundle: %v", err)
		}
		if err := workspace.CompileApp(context.Background(), bundle); err != nil {
			t.Fatalf("CompileApp: %v", err)
		}
		return workspace, runner, options, workParent, workspace.root
	}

	t.Run("valid report", func(t *testing.T) {
		var auditStdin string
		workspace, runner, options, workParent, root := prepare(t, func(command Command) (CommandResult, error) {
			auditStdin = string(command.Stdin)
			return CommandResult{Stdout: []byte("'A.x' depends on axioms: [propext, Quot.sound]\n'A.y' does not depend on any axioms\n")}, nil
		})
		report, err := workspace.AuditAxioms(context.Background(), []string{closureA, closureB})
		if err != nil {
			t.Fatalf("AuditAxioms: %v", err)
		}
		if strings.Join(report.ObservedStandardAxioms, ",") != "propext,Quot.sound" {
			t.Fatalf("observed = %v", report.ObservedStandardAxioms)
		}
		wantSource := "import A\n#print axioms A.x\n#print axioms A.y\n"
		if auditStdin != wantSource {
			t.Fatalf("audit stdin = %q, want %q", auditStdin, wantSource)
		}
		last := runner.commands[len(runner.commands)-1]
		if strings.Join(last.Args, " ") != "--stdin" {
			t.Fatalf("audit args = %v, want --stdin", last.Args)
		}
		wantEnv := []string{
			"ELAN_HOME=" + options.Toolchain.ELANHome,
			"ELAN_TOOLCHAIN=" + PinnedLeanToolchain,
			"LEAN_PATH=" + root,
			"PWD=" + root,
		}
		if strings.Join(last.Env, "\n") != strings.Join(wantEnv, "\n") {
			t.Fatalf("audit env = %v, want %v", last.Env, wantEnv)
		}
		if err := workspace.Close(); err != nil {
			t.Fatalf("Close: %v", err)
		}
		assertDirEmpty(t, workParent)
	})

	t.Run("audit before compile", func(t *testing.T) {
		runner := &fakeRunner{}
		options, workParent := newFakeOptions(t, runner)
		workspace, err := NewWorkspace(options)
		if err != nil {
			t.Fatalf("NewWorkspace: %v", err)
		}
		if _, err := workspace.AuditAxioms(context.Background(), []string{closureA}); err == nil {
			t.Fatal("AuditAxioms succeeded before compile")
		}
		if err := workspace.Close(); err != nil {
			t.Fatalf("Close: %v", err)
		}
		assertDirEmpty(t, workParent)
	})

	badCases := map[string]struct {
		handler func(Command) (CommandResult, error)
		closure []string
		want    string
	}{
		"sorryAx": {
			handler: func(Command) (CommandResult, error) {
				return CommandResult{Stdout: []byte("'A.x' depends on axioms: [sorryAx]\n")}, nil
			},
			closure: []string{closureA},
			want:    "sorryAx",
		},
		"unknown axiom": {
			handler: func(Command) (CommandResult, error) {
				return CommandResult{Stdout: []byte("'A.x' depends on axioms: [myAxiom]\n")}, nil
			},
			closure: []string{closureA},
			want:    "allowlist",
		},
		"missing report": {
			handler: func(Command) (CommandResult, error) {
				return CommandResult{Stdout: []byte("'A.x' does not depend on any axioms\n")}, nil
			},
			closure: []string{closureA, closureB},
			want:    "lines",
		},
		"extra report": {
			handler: func(Command) (CommandResult, error) {
				return CommandResult{Stdout: []byte("'A.x' does not depend on any axioms\n'A.y' does not depend on any axioms\n'A.z' does not depend on any axioms\n")}, nil
			},
			closure: []string{closureA, closureB},
			want:    "lines",
		},
		"stderr": {
			handler: func(Command) (CommandResult, error) {
				return CommandResult{Stdout: []byte("'A.x' does not depend on any axioms\n"), Stderr: []byte("warning")}, nil
			},
			closure: []string{closureA},
			want:    "stderr",
		},
		"runner error": {
			handler: func(Command) (CommandResult, error) {
				return CommandResult{Stderr: []byte("bad")}, fmt.Errorf("exit status 1")
			},
			closure: []string{closureA},
			want:    "run Lean axiom audit",
		},
		"extra artifact": {
			handler: func(command Command) (CommandResult, error) {
				if err := os.WriteFile(filepath.Join(command.WorkspaceRoot, "AuditExtra.txt"), []byte("x"), 0600); err != nil {
					return CommandResult{}, err
				}
				return CommandResult{Stdout: []byte("'A.x' does not depend on any axioms\n")}, nil
			},
			closure: []string{closureA},
			want:    "unexpected artifact",
		},
	}
	for name, tc := range badCases {
		t.Run(name, func(t *testing.T) {
			workspace, _, _, workParent, root := prepare(t, tc.handler)
			if report, err := workspace.AuditAxioms(context.Background(), tc.closure); err == nil || !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("AuditAxioms report=%+v error=%v, want error containing %q", report, err, tc.want)
			}
			if err := workspace.Close(); err != nil {
				t.Fatalf("Close: %v", err)
			}
			if _, err := os.Lstat(root); !os.IsNotExist(err) {
				t.Fatalf("workspace root still exists after failed audit: %v", err)
			}
			assertDirEmpty(t, workParent)
		})
	}
}
