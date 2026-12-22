package leanbridge_test

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/fsm"
	"github.com/DustinEwan/GoTT/examples/selfcontained/strategy"
	"github.com/DustinEwan/GoTT/leanbridge"
)

func publicStrategyModule(t *testing.T, name, rel string) leanbridge.SpecBundleModule {
	t.Helper()
	data, err := os.ReadFile(filepath.Join("..", "examples", "selfcontained", "strategy", rel))
	if err != nil {
		t.Fatalf("read strategy module %s: %v", name, err)
	}
	sum := sha256.Sum256(data)
	return leanbridge.SpecBundleModule{
		Name:   name,
		Source: string(data),
		SHA256: hex.EncodeToString(sum[:]),
	}
}

func publicStrategyBinding(t *testing.T) leanbridge.SpecBundleBinding {
	t.Helper()
	return leanbridge.SpecBundleBinding{
		ID: "strategy-public-negative",
		Modules: []leanbridge.SpecBundleModule{
			publicStrategyModule(t, "StrategyModel", filepath.Join("gottspec", "model", "StrategyModel.lean")),
			publicStrategyModule(t, "GoTTAppSpec", filepath.Join("gottspec", "GoTTAppSpec.lean")),
			publicStrategyModule(t, "GoTTAppSpecProof", filepath.Join("gottspec", "GoTTAppSpecProof.lean")),
		},
	}
}

func replacePublicModule(binding leanbridge.SpecBundleBinding, name, source string) leanbridge.SpecBundleBinding {
	out := leanbridge.SpecBundleBinding{ID: binding.ID, Modules: append([]leanbridge.SpecBundleModule(nil), binding.Modules...)}
	sum := sha256.Sum256([]byte(source))
	for i := range out.Modules {
		if out.Modules[i].Name == name {
			out.Modules[i].Source = source
			out.Modules[i].SHA256 = hex.EncodeToString(sum[:])
		}
	}
	return out
}

func requirePublicUnsupported(t *testing.T, fn any, binding leanbridge.SpecBundleBinding) {
	t.Helper()
	result, evidence, err := leanbridge.VerifySpecBundleWithEvidence(t, fn, binding)
	if err == nil {
		t.Fatal("VerifySpecBundleWithEvidence succeeded")
	}
	if !errors.Is(err, leanbridge.ErrUnsupported) {
		t.Fatalf("error does not wrap ErrUnsupported: %v", err)
	}
	if result != leanbridge.Unsupported {
		t.Fatalf("result = %v, want Unsupported", result)
	}
	if evidence.SpecID != "" || len(evidence.Sources) != 0 || len(evidence.AppModules) != 0 ||
		len(evidence.GeneratedImplementation) != 0 || len(evidence.Axioms) != 0 {
		t.Fatalf("failure returned nonzero evidence: %+v", evidence)
	}
}

func TestVerifySpecBundleRejectsInvalidInputsAndTampering(t *testing.T) {
	good := publicStrategyBinding(t)

	nilTesting := good
	result, evidence, err := leanbridge.VerifySpecBundleWithEvidence(nil, strategy.Config.Decide, nilTesting)
	if err == nil || !errors.Is(err, leanbridge.ErrUnsupported) || result != leanbridge.Unsupported ||
		evidence.SpecID != "" || len(evidence.AppModules) != 0 {
		t.Fatalf("nil testing.T result = %v evidence = %+v err = %v", result, evidence, err)
	}

	closure := func() bool { return true }
	for name, fn := range map[string]any{
		"nil function": nil,
		"closure":      closure,
		"method value": strategy.Config{Limit: 1}.Decide,
	} {
		t.Run(name, func(t *testing.T) {
			requirePublicUnsupported(t, fn, good)
		})
	}

	emptyID := good
	emptyID.ID = ""
	emptyModules := good
	emptyModules.Modules = nil
	duplicate := good
	duplicate.Modules = append(append([]leanbridge.SpecBundleModule(nil), good.Modules...), good.Modules[0])
	tamperedDigest := good
	tamperedDigest.Modules = append([]leanbridge.SpecBundleModule(nil), good.Modules...)
	tamperedDigest.Modules[0].SHA256 = strings.Repeat("0", 64)
	malformedHash := good
	malformedHash.Modules = append([]leanbridge.SpecBundleModule(nil), good.Modules...)
	malformedHash.Modules[0].SHA256 = "short"
	emptyModuleName := good
	emptyModuleName.Modules = append([]leanbridge.SpecBundleModule(nil), good.Modules...)
	emptyModuleName.Modules[0].Name = ""
	badModuleName := good
	badModuleName.Modules = append([]leanbridge.SpecBundleModule(nil), good.Modules...)
	badModuleName.Modules[0].Name = "bad-name"
	missingModule := good
	missingModule.Modules = []leanbridge.SpecBundleModule{good.Modules[1], good.Modules[2]}

	implementationImport := replacePublicModule(good, "GoTTAppSpec",
		"import GoTTGenerated.Implementation\n\nnamespace GoTTAppSpec\n\nend GoTTAppSpec\n")
	var originalModel string
	for _, module := range good.Modules {
		if module.Name == "StrategyModel" {
			originalModel = module.Source
		}
	}
	if originalModel == "" {
		t.Fatal("strategy binding missing StrategyModel")
	}
	transitiveImplementationImport := replacePublicModule(good, "StrategyModel",
		"import GoTTGenerated.Implementation\n"+originalModel)
	emptyProof := replacePublicModule(good, "GoTTAppSpecProof",
		"namespace GoTTAppSpecProof\n\nend GoTTAppSpecProof\n")
	cycle := replacePublicModule(good, "StrategyModel", "import GoTTAppSpec\n")
	malformedSource := replacePublicModule(good, "StrategyModel", "\xff\xfe not utf8\n")
	for name, binding := range map[string]leanbridge.SpecBundleBinding{
		"empty ID":                               emptyID,
		"empty modules":                          emptyModules,
		"duplicate module":                       duplicate,
		"tampered module digest":                 tamperedDigest,
		"malformed module hash":                  malformedHash,
		"empty module name":                      emptyModuleName,
		"invalid module name":                    badModuleName,
		"missing model module":                   missingModule,
		"malformed module source":                malformedSource,
		"import cycle":                           cycle,
		"spec imports implementation":            implementationImport,
		"model closure imports implementation":   transitiveImplementationImport,
		"proof module missing proof declaration": emptyProof,
	} {
		t.Run(name, func(t *testing.T) {
			requirePublicUnsupported(t, strategy.Config.Decide, binding)
		})
	}
}

func TestVerifySpecBundleRejectsForbiddenProofAndWrongContractType(t *testing.T) {
	good := publicStrategyBinding(t)

	t.Run("sorry proof", func(t *testing.T) {
		binding := replacePublicModule(good, "GoTTAppSpecProof",
			"namespace GoTTAppSpecProof\n\ntheorem proof : False := by\n  sorry\n\nend GoTTAppSpecProof\n")
		requirePublicUnsupported(t, strategy.Config.Decide, binding)
	})
	t.Run("declared axiom", func(t *testing.T) {
		binding := replacePublicModule(good, "GoTTAppSpecProof",
			"namespace GoTTAppSpecProof\n\naxiom forbidden : False\n\ntheorem proof : False := forbidden\n\nend GoTTAppSpecProof\n")
		requirePublicUnsupported(t, strategy.Config.Decide, binding)
	})
	t.Run("wrong proof type", func(t *testing.T) {
		binding := replacePublicModule(good, "GoTTAppSpecProof",
			"namespace GoTTAppSpecProof\n\ntheorem proof : True := by\n  trivial\n\nend GoTTAppSpecProof\n")
		requirePublicUnsupported(t, strategy.Config.Decide, binding)
	})
	model := good.Modules[0].Source
	t.Run("raw string bypass attempt", func(t *testing.T) {
		binding := replacePublicModule(good, "StrategyModel",
			"def junk := r\"\\\"\nset_option debug.skipKernelTC true\ndef closer := \"x\"\n-- \"\n"+model)
		requirePublicUnsupported(t, strategy.Config.Decide, binding)
	})
	t.Run("hash eval command", func(t *testing.T) {
		binding := replacePublicModule(good, "StrategyModel", "#eval pure ()\n"+model)
		requirePublicUnsupported(t, strategy.Config.Decide, binding)
	})
	t.Run("meta command", func(t *testing.T) {
		binding := replacePublicModule(good, "StrategyModel", "run_cmd pure ()\n"+model)
		requirePublicUnsupported(t, strategy.Config.Decide, binding)
	})
}

func publicSourceModule(name, source string) leanbridge.SpecBundleModule {
	sum := sha256.Sum256([]byte(source))
	return leanbridge.SpecBundleModule{
		Name:   name,
		Source: source,
		SHA256: hex.EncodeToString(sum[:]),
	}
}

func TestVerifySpecBundleRejectsProofPhaseSpecificationInjection(t *testing.T) {
	const emptySpec = `import GoTTGenerated.Types

namespace GoTTAppSpec

end GoTTAppSpec
`
	const injectedDeclarations = `import GoTTGenerated.Implementation
import GoTTGenerated.Types

namespace GoTTAppSpec

def domain (_inputs : GoTTGenerated.Types.FsmStepInput) : Prop := True

def domainWitness : { inputs // domain inputs } :=
  ⟨{ state := false, event := false }, trivial⟩

def specification (inputs : GoTTGenerated.Types.FsmStepInput) : Bool :=
  match GoTTGenerated.Implementation.FsmStep inputs with
  | .ok value => value
  | .panic => false

end GoTTAppSpec
`
	const proofBody = `namespace GoTTAppSpecProof

theorem proof :
    ∀ inputs, GoTTAppSpec.domain inputs →
      GoTTGenerated.Implementation.FsmStep inputs =
        GoTT.Runtime.Outcome.ok (GoTTAppSpec.specification inputs) := by
  intro inputs _
  unfold GoTTAppSpec.specification
  unfold GoTTGenerated.Implementation.FsmStep
  by_cases h : inputs.state = true <;> simp [h]

end GoTTAppSpecProof
`

	t.Run("proof module defines specification declarations", func(t *testing.T) {
		proof := injectedDeclarations + "\n" + proofBody
		binding := leanbridge.SpecBundleBinding{
			ID: "fsm-proof-injected-spec",
			Modules: []leanbridge.SpecBundleModule{
				publicSourceModule("GoTTAppSpec", emptySpec),
				publicSourceModule("GoTTAppSpecProof", proof),
			},
		}
		requirePublicUnsupported(t, fsm.Step, binding)
	})

	t.Run("proof-only imported module defines specification declarations", func(t *testing.T) {
		proof := `import Evil
import GoTTAppSpec
import GoTTGenerated.Implementation

` + proofBody
		binding := leanbridge.SpecBundleBinding{
			ID: "fsm-evil-proof-injected-spec",
			Modules: []leanbridge.SpecBundleModule{
				publicSourceModule("Evil", injectedDeclarations),
				publicSourceModule("GoTTAppSpec", emptySpec),
				publicSourceModule("GoTTAppSpecProof", proof),
			},
		}
		requirePublicUnsupported(t, fsm.Step, binding)
	})
}
