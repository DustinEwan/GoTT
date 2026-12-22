package leanbridge

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/selfcontained/strategy"
)

func strategyGeneralBinding(t *testing.T) GeneralSpecBinding {
	t.Helper()
	read := func(name, rel string) GeneralSpecModule {
		t.Helper()
		data, err := os.ReadFile(filepath.Join("..", "..", "examples", "selfcontained", "strategy", rel))
		if err != nil {
			t.Fatalf("read strategy module %s: %v", name, err)
		}
		sum := sha256.Sum256(data)
		return GeneralSpecModule{Name: name, Source: string(data), SHA256: hex.EncodeToString(sum[:])}
	}
	return GeneralSpecBinding{
		ID: "strategy-general-tests",
		Modules: []GeneralSpecModule{
			read("StrategyModel", filepath.Join("gottspec", "model", "StrategyModel.lean")),
			read("GoTTAppSpec", filepath.Join("gottspec", "GoTTAppSpec.lean")),
			read("GoTTAppSpecProof", filepath.Join("gottspec", "GoTTAppSpecProof.lean")),
		},
	}
}

func TestPrepareGeneralBindingRejectsInvalidAndTamperedBundles(t *testing.T) {
	valid := strategyGeneralBinding(t)
	tamperedDigest := valid
	tamperedDigest.Modules = append([]GeneralSpecModule(nil), valid.Modules...)
	tamperedDigest.Modules[0].SHA256 = strings.Repeat("0", 64)

	emptyID := valid
	emptyID.ID = ""
	emptyModules := valid
	emptyModules.Modules = nil
	duplicate := valid
	duplicate.Modules = append(append([]GeneralSpecModule(nil), valid.Modules...), valid.Modules[0])

	implementationImport := valid
	implementationImport.Modules = append([]GeneralSpecModule(nil), valid.Modules...)
	source := "import GoTTGenerated.Implementation\n\nnamespace GoTTAppSpec\n\nend GoTTAppSpec\n"
	sum := sha256.Sum256([]byte(source))
	implementationImport.Modules[1] = GeneralSpecModule{
		Name:   "GoTTAppSpec",
		Source: source,
		SHA256: hex.EncodeToString(sum[:]),
	}

	cycle := valid
	cycle.Modules = []GeneralSpecModule{}
	for _, module := range valid.Modules {
		switch module.Name {
		case "GoTTAppSpec":
			module.Source = "import GoTTAppSpecProof\n\nnamespace GoTTAppSpec\n\nend GoTTAppSpec\n"
		case "GoTTAppSpecProof":
			module.Source = "import GoTTAppSpec\n\nnamespace GoTTAppSpecProof\n\nend GoTTAppSpecProof\n"
		default:
			continue
		}
		sum := sha256.Sum256([]byte(module.Source))
		module.SHA256 = hex.EncodeToString(sum[:])
		cycle.Modules = append(cycle.Modules, module)
	}

	for name, binding := range map[string]GeneralSpecBinding{
		"tampered digest":       tamperedDigest,
		"empty id":              emptyID,
		"empty modules":         emptyModules,
		"duplicate module":      duplicate,
		"implementation import": implementationImport,
		"import cycle":          cycle,
	} {
		t.Run(name, func(t *testing.T) {
			if _, _, _, _, err := prepareGeneralBinding(binding); err == nil {
				t.Fatalf("prepareGeneralBinding accepted %s bundle", name)
			}
		})
	}
}

func TestGeneralEvidenceReauthenticationRejectsTampering(t *testing.T) {
	ctx := context.Background()
	binding := strategyGeneralBinding(t)
	evidence, err := VerifyGeneralSpecBundle(ctx, strategy.Config.Decide, binding)
	if err != nil {
		t.Fatalf("VerifyGeneralSpecBundle: %v", err)
	}
	if evidence.SpecID != binding.ID {
		t.Fatalf("evidence spec ID = %q, want %q", evidence.SpecID, binding.ID)
	}
	if err := ReauthenticateGeneralEvidence(ctx, strategy.Config.Decide, binding, evidence); err != nil {
		t.Fatalf("baseline reauthentication: %v", err)
	}

	mutations := []struct {
		name   string
		mutate func(*GeneralEvidence)
	}{
		{"empty spec ID", func(e *GeneralEvidence) { e.SpecID = "" }},
		{"binding digest", func(e *GeneralEvidence) { e.BindingSHA256[0] ^= 0xff }},
		{"go entrypoint", func(e *GeneralEvidence) { e.GoEntrypoint += "X" }},
		{"entrypoint", func(e *GeneralEvidence) { e.Entrypoint += "X" }},
		{"entry name", func(e *GeneralEvidence) { e.EntryName += "X" }},
		{"input type", func(e *GeneralEvidence) { e.InputType += "X" }},
		{"result type", func(e *GeneralEvidence) { e.ResultType += "X" }},
		{"package path", func(e *GeneralEvidence) { e.PackagePath += "X" }},
		{"source digest", func(e *GeneralEvidence) { e.SourceSHA256[0] ^= 0xff }},
		{"source bytes", func(e *GeneralEvidence) { e.Sources[0].Source = append(e.Sources[0].Source, ' ') }},
		{"semantic IR bytes", func(e *GeneralEvidence) { e.SemanticIR = append(e.SemanticIR, ' ') }},
		{"semantic IR digest", func(e *GeneralEvidence) { e.SemanticIRSHA256[0] ^= 0xff }},
		{"runtime bytes", func(e *GeneralEvidence) { e.RuntimeSource = append(e.RuntimeSource, ' ') }},
		{"generated types bytes", func(e *GeneralEvidence) { e.GeneratedTypes = append(e.GeneratedTypes, ' ') }},
		{"generated implementation bytes", func(e *GeneralEvidence) {
			e.GeneratedImplementation = append(e.GeneratedImplementation, ' ')
		}},
		{"lowering metadata bytes", func(e *GeneralEvidence) {
			e.LoweringMetadata = append(e.LoweringMetadata, ' ')
		}},
		{"app bundle digest", func(e *GeneralEvidence) { e.AppBundleSHA256[0] ^= 0xff }},
		{"app module bytes", func(e *GeneralEvidence) { e.AppModules[0].Source = append(e.AppModules[0].Source, ' ') }},
		{"app module name", func(e *GeneralEvidence) { e.AppModules[0].Name = "GoTTAppSpec" }},
		{"contract bytes", func(e *GeneralEvidence) { e.Contract = append(e.Contract, ' ') }},
		{"manifest bytes", func(e *GeneralEvidence) { e.Manifest = append(e.Manifest, ' ') }},
		{"compile order", func(e *GeneralEvidence) {
			e.CompileOrder = removeString(e.CompileOrder, "GoTTCheck")
		}},
		{"specification phase check compile order", func(e *GeneralEvidence) {
			e.CompileOrder = removeString(e.CompileOrder, "GoTTGenerated.SpecPhaseCheck")
		}},
		{"closure", func(e *GeneralEvidence) { e.Closure = removeString(e.Closure, "GoTTAppSpecProof.proof") }},
		{"forbidden axiom", func(e *GeneralEvidence) {
			e.Axioms["GoTTAppSpecProof.proof"] = append(e.Axioms["GoTTAppSpecProof.proof"], "sorryAx")
		}},
		{"missing axiom report", func(e *GeneralEvidence) { delete(e.Axioms, "GoTTAppSpecProof.proof") }},
		{"observed standard axioms", func(e *GeneralEvidence) { e.TCB.ObservedStandardAxioms = nil }},
		{"runner executable", func(e *GeneralEvidence) { e.TCB.LeanExecutable += ".tampered" }},
		{"runner executable digest", func(e *GeneralEvidence) { e.TCB.LeanExecutableSHA256 = strings.Repeat("0", 64) }},
		{"workspace binding", func(e *GeneralEvidence) { e.TCB.WorkspaceBinding += "X" }},
	}

	for _, mutation := range mutations {
		t.Run(mutation.name, func(t *testing.T) {
			tampered := cloneGeneralEvidence(evidence)
			mutation.mutate(&tampered)
			if err := ReauthenticateGeneralEvidence(ctx, strategy.Config.Decide, binding, tampered); err == nil {
				t.Fatalf("ReauthenticateGeneralEvidence accepted tampered %s", mutation.name)
			}
		})
	}
}

func removeString(values []string, target string) []string {
	out := make([]string, 0, len(values))
	for _, value := range values {
		if value != target {
			out = append(out, value)
		}
	}
	return out
}

func TestGeneralVerificationRejectsUnsupportedEntrypoints(t *testing.T) {
	ctx := context.Background()
	binding := strategyGeneralBinding(t)
	methodValue := strategy.Config{Limit: 4}.Decide
	closure := func() bool { return true }
	for name, fn := range map[string]any{
		"nil function": nil,
		"closure":      closure,
		"method value": methodValue,
	} {
		t.Run(name, func(t *testing.T) {
			evidence, err := VerifyGeneralSpecBundle(ctx, fn, binding)
			if err == nil {
				t.Fatalf("VerifyGeneralSpecBundle accepted %s", name)
			}
			if evidence.SpecID != "" || len(evidence.Sources) != 0 || len(evidence.AppModules) != 0 {
				t.Fatalf("failed verification returned nonzero evidence: %+v", evidence)
			}
		})
	}
}

func TestResolveGeneralFunctionRejectsPointerAdaptedMethodExpression(t *testing.T) {
	original, err := os.Getwd()
	if err != nil {
		t.Fatalf("getwd: %v", err)
	}
	t.Cleanup(func() {
		if err := os.Chdir(original); err != nil {
			t.Errorf("restore cwd: %v", err)
		}
	})
	if err := os.Chdir(filepath.Join("..", "..", "examples", "selfcontained", "strategy")); err != nil {
		t.Fatalf("chdir strategy: %v", err)
	}
	if _, err := resolveGeneralFunction((*strategy.Config).Decide); err == nil {
		t.Fatal("resolveGeneralFunction accepted pointer-adapted value-receiver method expression")
	}
	resolved, err := resolveGeneralFunction(strategy.Config.Decide)
	if err != nil {
		t.Fatalf("resolveGeneralFunction rejected declared method expression: %v", err)
	}
	if resolved.Receiver != "Config" || resolved.ReceiverPtr {
		t.Fatalf("resolved receiver = %+v, want value receiver Config", resolved)
	}
}
