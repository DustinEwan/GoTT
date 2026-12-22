package leanbundle

import (
	"context"
	"crypto/sha256"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestContractModuleAndDefaultClosure(t *testing.T) {
	module, err := ContractModule(ContractSpec{Entry: "step"})
	if err != nil {
		t.Fatalf("ContractModule: %v", err)
	}
	if module.Name != ModuleCheck {
		t.Fatalf("contract module name = %q, want %q", module.Name, ModuleCheck)
	}
	if module.SHA256 != sha256.Sum256(module.Source) || module.SHA256 != sha256.Sum256([]byte(string(module.Source))) {
		t.Fatal("contract module hash mismatch")
	}
	text := string(module.Source)
	for _, want := range []string{
		"import GoTTAppSpec\n",
		"import GoTTGenerated.Implementation\n",
		"import GoTTAppSpecProof\n",
		"import GoTTRuntime\n",
		"namespace GoTTCheck",
		"(forall inputs, GoTTAppSpec.domain inputs ->\n",
		"GoTTGenerated.Implementation.step inputs = GoTT.Runtime.Outcome.ok (GoTTAppSpec.specification inputs))",
		"GoTTAppSpecProof.proof",
		"def witness : { x // GoTTAppSpec.domain x } :=",
		"GoTTAppSpec.domainWitness",
	} {
		if !strings.Contains(text, want) {
			t.Errorf("contract source missing %q:\n%s", want, text)
		}
	}
	for _, bad := range []string{"", "bad name", "step\nimport Lean", "1step", "step; axiom"} {
		if _, err := ContractModule(ContractSpec{Entry: bad}); err == nil {
			t.Errorf("ContractModule accepted invalid entry %q", bad)
		}
	}
	got := DefaultContractClosure("step")
	want := []string{
		"GoTTAppSpec.domain",
		"GoTTAppSpec.domainWitness",
		"GoTTAppSpec.specification",
		"GoTTGenerated.Implementation.step",
		"GoTTAppSpecProof.proof",
		"GoTTCheck.contract",
		"GoTTCheck.witness",
	}
	if strings.Join(got, ",") != strings.Join(want, ",") {
		t.Fatalf("DefaultContractClosure = %v, want %v", got, want)
	}
}

func unitCheckFixture() (Bundle, []Module) {
	app, err := NewBundle([]Module{
		module("ExampleModel", "import Init\ndef ExampleModel.model (n : Nat) : Nat := n + 1\n"),
		module(ModuleAppSpec, "import GoTTGenerated.Types\nimport ExampleModel\n"+
			"namespace GoTTAppSpec\n"+
			"def domain (inputs : GoTTGenerated.Types.Input) : Prop := True\n"+
			"def domainWitness : { inputs // domain inputs } := ⟨0, by trivial⟩\n"+
			"def specification (inputs : GoTTGenerated.Types.Input) : GoTTGenerated.Types.Output := ExampleModel.model inputs\n"+
			"end GoTTAppSpec\n"),
		module(ModuleAppSpecProof, "import GoTTAppSpec\nimport GoTTGenerated.Implementation\n"+
			"namespace GoTTAppSpecProof\n"+
			"theorem proof : ∀ inputs, GoTTAppSpec.domain inputs -> GoTTGenerated.Implementation.step inputs = GoTT.Runtime.Outcome.ok (GoTTAppSpec.specification inputs) := by\n  intro inputs _\n  rfl\n"+
			"end GoTTAppSpecProof\n"),
	})
	if err != nil {
		panic(err)
	}
	generated := []Module{
		module(ModuleRuntime, "namespace GoTT.Runtime\nend GoTT.Runtime\n"),
		module(ModuleGeneratedTypes, "import GoTTRuntime\ndef GoTTGenerated.Types.Input := Nat\n"),
		module(ModuleGeneratedImplementation, "import GoTTGenerated.Types\nnamespace GoTTGenerated.Implementation\ndef step (inputs : GoTTGenerated.Types.Input) : GoTT.Runtime.Outcome GoTTGenerated.Types.Output := GoTT.Runtime.Outcome.ok inputs\nend GoTTGenerated.Implementation\n"),
	}
	return *app, generated
}

func testAuditHandler(t *testing.T, inspect func(string)) func(Command) (CommandResult, error) {
	return func(command Command) (CommandResult, error) {
		stdin := string(command.Stdin)
		if inspect != nil {
			inspect(stdin)
		}
		var out strings.Builder
		for _, line := range strings.Split(stdin, "\n") {
			if !strings.HasPrefix(line, "#print axioms ") {
				continue
			}
			name := strings.TrimPrefix(line, "#print axioms ")
			if name == "GoTTAppSpec.domain" {
				fmt.Fprintf(&out, "'%s' depends on axioms: [propext]\n", name)
			} else {
				fmt.Fprintf(&out, "'%s' does not depend on any axioms\n", name)
			}
		}
		return CommandResult{Stdout: []byte(out.String())}, nil
	}
}

func TestRunCheckUnitPhasesAndAudit(t *testing.T) {
	runner := &fakeRunner{}
	options, workParent := newFakeOptions(t, runner)
	var auditStdin string
	runner.auditHandler = testAuditHandler(t, func(stdin string) { auditStdin = stdin })
	app, generated := unitCheckFixture()
	result, err := RunCheck(context.Background(), options, CheckRequest{
		GeneratedModules: generated,
		App:              &app,
		Contract:         ContractSpec{Entry: "step"},
	})
	if err != nil {
		t.Fatalf("RunCheck: %v", err)
	}
	wantOrder := []string{
		"GoTTRuntime",
		"GoTTGenerated.Types",
		"ExampleModel",
		"GoTTAppSpec",
		"GoTTGenerated.SpecPhaseCheck",
		"GoTTGenerated.Implementation",
		"GoTTAppSpecProof",
		"GoTTCheck",
	}
	if strings.Join(result.CompileOrder, ",") != strings.Join(wantOrder, ",") {
		t.Fatalf("CompileOrder = %v, want %v", result.CompileOrder, wantOrder)
	}
	if result.Contract.Name != ModuleCheck || result.Contract.SHA256 != sha256.Sum256(result.Contract.Source) {
		t.Fatalf("contract result invalid: name=%q", result.Contract.Name)
	}
	if strings.Join(result.Axioms.ObservedStandardAxioms, ",") != "propext" {
		t.Fatalf("observed axioms = %v, want [propext]", result.Axioms.ObservedStandardAxioms)
	}
	for _, name := range DefaultContractClosure("step") {
		if _, ok := result.Axioms.Axioms[name]; !ok {
			t.Errorf("audit report missing %q", name)
		}
	}
	for _, snapshot := range runner.snapshots {
		if snapshot.module != ModuleAppSpec {
			continue
		}
		joined := strings.Join(snapshot.files, ",")
		if strings.Contains(joined, "GoTTGenerated/Implementation.lean") || strings.Contains(joined, "GoTTGenerated/Implementation.olean") {
			t.Fatalf("Spec compiled while Implementation was already present: %v", snapshot.files)
		}
		if strings.Contains(joined, "GoTTAppSpecProof.lean") {
			t.Fatalf("Spec compiled while Proof was already present: %v", snapshot.files)
		}
		if !strings.Contains(joined, "GoTTGenerated/Types.olean") || !strings.Contains(joined, "GoTTAppSpec.lean") {
			t.Fatalf("Spec snapshot missing expected dependency artifacts: %v", snapshot.files)
		}
	}
	foundSpecSnapshot := false
	for _, snapshot := range runner.snapshots {
		if snapshot.module == ModuleAppSpec {
			foundSpecSnapshot = true
		}
	}
	if !foundSpecSnapshot {
		t.Fatal("missing snapshot for Spec compile")
	}
	wantAuditPrefix := "import GoTTRuntime\nimport GoTTGenerated.Types\nimport ExampleModel\nimport GoTTAppSpec\nimport GoTTGenerated.SpecPhaseCheck\nimport GoTTGenerated.Implementation\nimport GoTTAppSpecProof\nimport GoTTCheck\n"
	if !strings.HasPrefix(auditStdin, wantAuditPrefix) {
		t.Fatalf("audit stdin prefix = %q, want %q", auditStdin, wantAuditPrefix)
	}
	for _, declaration := range DefaultContractClosure("step") {
		if !strings.Contains(auditStdin, "#print axioms "+declaration+"\n") {
			t.Errorf("audit stdin missing #print axioms %q", declaration)
		}
	}
	// The workspace is cleaned before RunCheck returns.
	assertDirEmpty(t, workParent)
}

func TestRunCheckShapeCheckFailsClosedBeforeImplementationOrProof(t *testing.T) {
	runner := &fakeRunner{}
	options, workParent := newFakeOptions(t, runner)
	app, generated := unitCheckFixture()
	var sawShape, sawImplementation, sawProof bool
	runner.compileHandler = func(command Command) (CommandResult, error) {
		source, err := os.ReadFile(command.Args[4])
		if err != nil {
			return CommandResult{}, err
		}
		text := string(source)
		if strings.Contains(text, "namespace GoTTGenerated.SpecPhaseCheck") {
			sawShape = true
			if strings.Contains(text, "GoTTGenerated.Implementation") || strings.Contains(text, "GoTTAppSpecProof") {
				t.Fatalf("shape check source references implementation or proof:\n%s", text)
			}
			return CommandResult{Stderr: []byte("unknown identifier GoTTAppSpec.domain")}, fmt.Errorf("exit status 1")
		}
		if command.Args[4] == filepath.Join(command.WorkspaceRoot, "GoTTGenerated", "Implementation.lean") {
			sawImplementation = true
		}
		if command.Args[4] == filepath.Join(command.WorkspaceRoot, "GoTTAppSpecProof.lean") {
			sawProof = true
		}
		return defaultFakeCompile(command)
	}
	_, err := RunCheck(context.Background(), options, CheckRequest{
		GeneratedModules: generated,
		App:              &app,
		Contract:         ContractSpec{Entry: "step"},
	})
	if err == nil || !strings.Contains(err.Error(), "specification shape phase") {
		t.Fatalf("RunCheck error = %v, want specification shape phase error", err)
	}
	if !sawShape || sawImplementation || sawProof {
		t.Fatalf("shape phase ordering: sawShape=%v sawImplementation=%v sawProof=%v", sawShape, sawImplementation, sawProof)
	}
	assertDirEmpty(t, workParent)
}

func TestRunCheckUnitRejectsInvalidRequestsAndCleansUp(t *testing.T) {
	app, generated := unitCheckFixture()

	t.Run("missing spec module", func(t *testing.T) {
		runner := &fakeRunner{}
		options, workParent := newFakeOptions(t, runner)
		bad, err := NewBundle([]Module{
			module("ExampleModel", "def ExampleModel.x := 1\n"),
			module(ModuleAppSpecProof, "import GoTTGenerated.Implementation\ndef GoTTAppSpecProof.proof := True\n"),
		})
		if err != nil {
			t.Fatalf("NewBundle: %v", err)
		}
		if _, err := RunCheck(context.Background(), options, CheckRequest{
			GeneratedModules: generated, App: bad, Contract: ContractSpec{Entry: "step"},
		}); err == nil || !strings.Contains(err.Error(), "GoTTAppSpec") {
			t.Fatalf("RunCheck error = %v, want missing GoTTAppSpec error", err)
		}
		assertDirEmpty(t, workParent)
	})

	t.Run("generated includes check", func(t *testing.T) {
		runner := &fakeRunner{}
		options, workParent := newFakeOptions(t, runner)
		withCheck := append(append([]Module(nil), generated...), module(ModuleCheck, "def GoTTCheck.x := 1\n"))
		if _, err := RunCheck(context.Background(), options, CheckRequest{
			GeneratedModules: withCheck, App: &app, Contract: ContractSpec{Entry: "step"},
		}); err == nil || !strings.Contains(err.Error(), "RunCheck generates") {
			t.Fatalf("RunCheck error = %v, want generated GoTTCheck error", err)
		}
		assertDirEmpty(t, workParent)
	})

	t.Run("audit sorryAx rejected", func(t *testing.T) {
		runner := &fakeRunner{}
		options, workParent := newFakeOptions(t, runner)
		runner.auditHandler = func(command Command) (CommandResult, error) {
			var out strings.Builder
			for _, line := range strings.Split(string(command.Stdin), "\n") {
				if !strings.HasPrefix(line, "#print axioms ") {
					continue
				}
				name := strings.TrimPrefix(line, "#print axioms ")
				if name == "GoTTAppSpec.domain" {
					fmt.Fprintf(&out, "'%s' depends on axioms: [sorryAx]\n", name)
				} else {
					fmt.Fprintf(&out, "'%s' does not depend on any axioms\n", name)
				}
			}
			return CommandResult{Stdout: []byte(out.String())}, nil
		}
		if _, err := RunCheck(context.Background(), options, CheckRequest{
			GeneratedModules: generated, App: &app, Contract: ContractSpec{Entry: "step"},
		}); err == nil || !strings.Contains(err.Error(), "sorryAx") {
			t.Fatalf("RunCheck error = %v, want sorryAx error", err)
		}
		assertDirEmpty(t, workParent)
	})

	t.Run("contract compile failure cleans up", func(t *testing.T) {
		runner := &fakeRunner{}
		options, workParent := newFakeOptions(t, runner)
		runner.auditHandler = testAuditHandler(t, nil)
		runner.compileHandler = func(command Command) (CommandResult, error) {
			source, err := os.ReadFile(command.Args[4])
			if err != nil {
				return CommandResult{}, err
			}
			if strings.Contains(string(source), "namespace GoTTCheck") {
				return CommandResult{Stderr: []byte("type mismatch")}, fmt.Errorf("exit status 1")
			}
			return defaultFakeCompile(command)
		}
		if _, err := RunCheck(context.Background(), options, CheckRequest{
			GeneratedModules: generated, App: &app, Contract: ContractSpec{Entry: "step"},
		}); err == nil || !strings.Contains(err.Error(), "GoTTCheck contract phase") {
			t.Fatalf("RunCheck error = %v, want contract phase error", err)
		}
		assertDirEmpty(t, workParent)
		for _, entry := range runner.commands {
			if strings.Contains(entry.Dir, filepath.Join("workspaces", ".gott-leanbundle-")) {
				if _, err := os.Lstat(entry.Dir); !os.IsNotExist(err) {
					t.Fatalf("workspace %q still exists after failed RunCheck", entry.Dir)
				}
			}
		}
	})
}
