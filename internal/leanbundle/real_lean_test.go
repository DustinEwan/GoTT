//go:build leanbridge && linux

package leanbundle

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

const realRuntimeModule = `namespace GoTT.Runtime

inductive Outcome (α : Type) where
  | ok : α → Outcome α
  | panic : Outcome α

end GoTT.Runtime
`

const realTypesModule = `import GoTTRuntime

namespace GoTTGenerated.Types

abbrev Input := Nat
abbrev Output := Nat

end GoTTGenerated.Types
`

const realModelModule = `import Init

namespace ExampleModel

def model (n : Nat) : Nat := n + 1

end ExampleModel
`

const realSpecModule = `import GoTTGenerated.Types
import ExampleModel

namespace GoTTAppSpec

def domain (_inputs : GoTTGenerated.Types.Input) : Prop := True

def domainWitness : { inputs // domain inputs } := ⟨0, by trivial⟩

def specification (inputs : GoTTGenerated.Types.Input) : GoTTGenerated.Types.Output :=
  ExampleModel.model inputs

end GoTTAppSpec
`

const realImplementationModule = `import GoTTGenerated.Types

namespace GoTTGenerated.Implementation

def step (inputs : GoTTGenerated.Types.Input) : GoTT.Runtime.Outcome GoTTGenerated.Types.Output :=
  GoTT.Runtime.Outcome.ok (inputs + 1)

end GoTTGenerated.Implementation
`

const realProofModule = `import GoTTAppSpec
import GoTTGenerated.Implementation

namespace GoTTAppSpecProof

theorem proof :
    ∀ inputs, GoTTAppSpec.domain inputs →
      GoTTGenerated.Implementation.step inputs =
        GoTT.Runtime.Outcome.ok (GoTTAppSpec.specification inputs) := by
  intro inputs _
  rfl

end GoTTAppSpecProof
`

const realWrongProofModule = `import GoTTAppSpec
import GoTTGenerated.Implementation

namespace GoTTAppSpecProof

theorem proof : True := by
  trivial

end GoTTAppSpecProof
`

const realEmptyDomainSpecModule = `import GoTTGenerated.Types

namespace GoTTAppSpec

def domain (_inputs : GoTTGenerated.Types.Input) : Prop := False

/-- Deliberately wrong witness type; contract checking must reject it. -/
theorem domainWitness : True := trivial

def specification (_inputs : GoTTGenerated.Types.Input) : GoTTGenerated.Types.Output := 0

end GoTTAppSpec
`

const realVacuousProofModule = `import GoTTAppSpec
import GoTTGenerated.Implementation

namespace GoTTAppSpecProof

theorem proof :
    ∀ inputs, GoTTAppSpec.domain inputs →
      GoTTGenerated.Implementation.step inputs =
        GoTT.Runtime.Outcome.ok (GoTTAppSpec.specification inputs) := by
  intro _ h
  exact False.elim h

end GoTTAppSpecProof
`

const realEmptySpecModule = `import GoTTGenerated.Types

namespace GoTTAppSpec

end GoTTAppSpec
`

const realInjectedSpecDeclarations = `import GoTTGenerated.Implementation
import GoTTGenerated.Types

namespace GoTTAppSpec

def domain (_inputs : GoTTGenerated.Types.Input) : Prop := True

def domainWitness : { inputs // domain inputs } := ⟨0, by trivial⟩

def specification (inputs : GoTTGenerated.Types.Input) : GoTTGenerated.Types.Output :=
  match GoTTGenerated.Implementation.step inputs with
  | .ok value => value
  | .panic => 0

end GoTTAppSpec
`

const realInjectedProofModule = realInjectedSpecDeclarations + `
namespace GoTTAppSpecProof

theorem proof :
    ∀ inputs, GoTTAppSpec.domain inputs →
      GoTTGenerated.Implementation.step inputs =
        GoTT.Runtime.Outcome.ok (GoTTAppSpec.specification inputs) := by
  intro inputs _
  unfold GoTTAppSpec.specification
  unfold GoTTGenerated.Implementation.step
  rfl

end GoTTAppSpecProof
`

const realEvilSpecModule = realInjectedSpecDeclarations

const realProofOnlyInjectedSpecModule = `import Evil
import GoTTAppSpec
import GoTTGenerated.Implementation

namespace GoTTAppSpecProof

theorem proof :
    ∀ inputs, GoTTAppSpec.domain inputs →
      GoTTGenerated.Implementation.step inputs =
        GoTT.Runtime.Outcome.ok (GoTTAppSpec.specification inputs) := by
  intro inputs _
  unfold GoTTAppSpec.specification
  unfold GoTTGenerated.Implementation.step
  rfl

end GoTTAppSpecProof
`

func realGeneratedModules() []Module {
	return []Module{
		module(ModuleRuntime, realRuntimeModule),
		module(ModuleGeneratedTypes, realTypesModule),
		module(ModuleGeneratedImplementation, realImplementationModule),
	}
}

func realAppBundle(t *testing.T, specSource, proofSource string) *Bundle {
	t.Helper()
	bundle, err := NewBundle([]Module{
		module("ExampleModel", realModelModule),
		module(ModuleAppSpec, specSource),
		module(ModuleAppSpecProof, proofSource),
	})
	if err != nil {
		t.Fatalf("NewBundle real fixture: %v", err)
	}
	return bundle
}

func realLeanOptions(t *testing.T) (Options, string) {
	t.Helper()
	if os.Geteuid() == 0 {
		t.Fatal("real Lean tests cannot run as root")
	}
	toolchain, err := DiscoverHostToolchain()
	if err != nil {
		t.Fatalf("discover pinned Lean 4.37.0 toolchain: %v", err)
	}
	if _, err := os.Stat(toolchain.LeanPath); err != nil {
		t.Fatalf("discovered lean executable: %v", err)
	}
	workParent := filepath.Join(t.TempDir(), "workspaces")
	if err := os.Mkdir(workParent, 0700); err != nil {
		t.Fatalf("mkdir workspace parent: %v", err)
	}
	return Options{
		TempParent: workParent,
		Toolchain:  toolchain,
		Runner:     DirectRunner{},
		Timeout:    60 * time.Second,
	}, workParent
}

func TestRealLeanSpecCompilesIndependentlyThenProofContractAndAudit(t *testing.T) {
	options, workParent := realLeanOptions(t)
	app := realAppBundle(t, realSpecModule, realProofModule)
	generated := realGeneratedModules()
	specNames := specClosure(app)
	specBundle := subsetBundle(app, specNames)
	proofNames := map[string]bool{}
	for name := range app.modules {
		if !specNames[name] {
			proofNames[name] = true
		}
	}
	proofBundle := subsetBundle(app, proofNames)
	if len(proofBundle.order) == 0 {
		t.Fatal("proof subset is empty")
	}

	workspace, err := NewWorkspace(options)
	if err != nil {
		t.Fatalf("NewWorkspace: %v", err)
	}
	defer func() { _ = workspace.Close() }()
	root := workspace.root
	ctx := context.Background()

	preImplementation := []Module{generated[0], generated[1]}
	if err := workspace.CompileGenerated(ctx, preImplementation); err != nil {
		t.Fatalf("compile runtime/types: %v", err)
	}
	if err := workspace.CompileApp(ctx, specBundle); err != nil {
		t.Fatalf("compile independent specification: %v", err)
	}
	for _, relative := range []string{
		"GoTTGenerated/Implementation.lean",
		"GoTTGenerated/Implementation.olean",
		"GoTTAppSpecProof.lean",
		"GoTTAppSpecProof.olean",
	} {
		if _, err := os.Lstat(filepath.Join(root, filepath.FromSlash(relative))); !os.IsNotExist(err) {
			t.Fatalf("spec phase unexpectedly created %q: %v", relative, err)
		}
	}
	if err := workspace.CompileApp(ctx, proofBundle); err == nil || !strings.Contains(err.Error(), "not compiled") {
		t.Fatalf("proof compilation without implementation error = %v, want missing implementation error", err)
	}
	if err := workspace.CompileGenerated(ctx, []Module{generated[2]}); err != nil {
		t.Fatalf("compile implementation: %v", err)
	}
	if err := workspace.CompileApp(ctx, proofBundle); err != nil {
		t.Fatalf("compile proof: %v", err)
	}
	contractModule, err := ContractModule(ContractSpec{Entry: "step"})
	if err != nil {
		t.Fatalf("ContractModule: %v", err)
	}
	if err := workspace.CompileGenerated(ctx, []Module{contractModule}); err != nil {
		t.Fatalf("compile GoTTCheck contract: %v", err)
	}
	closure := DefaultContractClosure("step")
	report, err := workspace.AuditAxioms(ctx, closure)
	if err != nil {
		t.Fatalf("AuditAxioms: %v", err)
	}
	for _, name := range closure {
		if _, ok := report.Axioms[name]; !ok {
			t.Errorf("real audit report missing %q", name)
		}
	}
	if len(report.ObservedStandardAxioms) != 0 {
		t.Logf("real fixture observed standard axioms: %v", report.ObservedStandardAxioms)
	}
	if err := workspace.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	if _, err := os.Lstat(root); !os.IsNotExist(err) {
		t.Fatalf("workspace root still exists after Close: %v", err)
	}
	assertDirEmpty(t, workParent)

	t.Run("RunCheck one-shot", func(t *testing.T) {
		options, workParent := realLeanOptions(t)
		result, err := RunCheck(context.Background(), options, CheckRequest{
			GeneratedModules: realGeneratedModules(),
			App:              app,
			Contract:         ContractSpec{Entry: "step"},
		})
		if err != nil {
			t.Fatalf("RunCheck real Lean: %v", err)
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
			t.Fatalf("RunCheck order = %v, want %v", result.CompileOrder, wantOrder)
		}
		assertDirEmpty(t, workParent)
	})
}

func TestRealLeanWrongProofEmptyDomainAxiomAndSorryFail(t *testing.T) {
	t.Run("wrong proof type", func(t *testing.T) {
		options, workParent := realLeanOptions(t)
		app := realAppBundle(t, realSpecModule, realWrongProofModule)
		if _, err := RunCheck(context.Background(), options, CheckRequest{
			GeneratedModules: realGeneratedModules(),
			App:              app,
			Contract:         ContractSpec{Entry: "step"},
		}); err == nil || !strings.Contains(err.Error(), "GoTTCheck contract phase") {
			t.Fatalf("wrong proof type error = %v, want GoTTCheck contract failure", err)
		}
		assertDirEmpty(t, workParent)
	})

	t.Run("empty domain non-vacuity witness", func(t *testing.T) {
		options, workParent := realLeanOptions(t)
		app := realAppBundle(t, realEmptyDomainSpecModule, realVacuousProofModule)
		if _, err := RunCheck(context.Background(), options, CheckRequest{
			GeneratedModules: realGeneratedModules(),
			App:              app,
			Contract:         ContractSpec{Entry: "step"},
		}); err == nil || !strings.Contains(err.Error(), "GoTTCheck contract phase") {
			t.Fatalf("empty domain error = %v, want GoTTCheck contract failure", err)
		}
		assertDirEmpty(t, workParent)
	})

	t.Run("axiom construct rejected", func(t *testing.T) {
		_, err := NewBundle([]Module{
			module(ModuleAppSpec, "import GoTTGenerated.Types\nnamespace GoTTAppSpec\naxiom bad : True\nend GoTTAppSpec\n"),
		})
		if err == nil || !strings.Contains(err.Error(), "axiom") {
			t.Fatalf("axiom bundle error = %v, want axiom rejection", err)
		}
	})

	t.Run("sorry construct rejected", func(t *testing.T) {
		_, err := NewBundle([]Module{
			module(ModuleAppSpecProof, "namespace GoTTAppSpecProof\ntheorem proof : True := by sorry\nend GoTTAppSpecProof\n"),
		})
		if err == nil || !strings.Contains(err.Error(), "sorry") {
			t.Fatalf("sorry bundle error = %v, want sorry rejection", err)
		}
	})
}

func TestRealLeanRejectsProofPhaseSpecificationInjection(t *testing.T) {
	t.Run("proof module defines specification declarations", func(t *testing.T) {
		options, workParent := realLeanOptions(t)
		app := realAppBundle(t, realEmptySpecModule, realInjectedProofModule)
		_, err := RunCheck(context.Background(), options, CheckRequest{
			GeneratedModules: realGeneratedModules(),
			App:              app,
			Contract:         ContractSpec{Entry: "step"},
		})
		if err == nil || !strings.Contains(err.Error(), "specification shape phase") {
			t.Fatalf("injected proof module error = %v, want specification shape phase failure", err)
		}
		assertDirEmpty(t, workParent)
	})

	t.Run("proof-only imported module defines specification declarations", func(t *testing.T) {
		options, workParent := realLeanOptions(t)
		app, err := NewBundle([]Module{
			module("ExampleModel", realModelModule),
			module(ModuleAppSpec, realEmptySpecModule),
			module("Evil", realEvilSpecModule),
			module(ModuleAppSpecProof, realProofOnlyInjectedSpecModule),
		})
		if err != nil {
			t.Fatalf("NewBundle proof-only injection fixture: %v", err)
		}
		_, err = RunCheck(context.Background(), options, CheckRequest{
			GeneratedModules: realGeneratedModules(),
			App:              app,
			Contract:         ContractSpec{Entry: "step"},
		})
		if err == nil || !strings.Contains(err.Error(), "specification shape phase") {
			t.Fatalf("proof-only injected module error = %v, want specification shape phase failure", err)
		}
		assertDirEmpty(t, workParent)
	})
}
