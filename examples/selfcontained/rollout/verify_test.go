package rollout

import (
	"crypto/sha256"
	"encoding/hex"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/leanbridge"
)

func embeddedSpecModule(t *testing.T, name string, source []byte, pinnedSHA256 string) leanbridge.SpecBundleModule {
	t.Helper()
	// Hash the embedded bytes only to reject a stale pin; the binding digest is
	// always the pinned constant, never a value derived at test runtime.
	sum := sha256.Sum256(source)
	if got := hex.EncodeToString(sum[:]); got != pinnedSHA256 {
		t.Fatalf("embedded module %q digest = %s, want pinned %s", name, got, pinnedSHA256)
	}
	return leanbridge.SpecBundleModule{
		Name:   name,
		Source: string(source),
		SHA256: pinnedSHA256,
	}
}

func TestApplyRollout_VerifySpecBundle(t *testing.T) {
	binding := leanbridge.SpecBundleBinding{
		ID: "rollout-apply",
		Modules: []leanbridge.SpecBundleModule{
			embeddedSpecModule(t, "model.RolloutModel", rolloutModelSpec, rolloutModelSpecSHA256),
			embeddedSpecModule(t, "GoTTAppSpec", rolloutAppSpec, rolloutAppSpecSHA256),
			embeddedSpecModule(t, "GoTTAppSpecProof", rolloutAppSpecProof, rolloutAppSpecProofSHA256),
		},
	}
	result, evidence, err := leanbridge.VerifySpecBundleWithEvidence(t, ApplyRollout, binding)
	if err != nil {
		t.Fatalf("VerifySpecBundleWithEvidence: %v", err)
	}
	if result != leanbridge.LeanImplementationLevel {
		t.Fatalf("result = %v, want LeanImplementationLevel", result)
	}
	if evidence.SpecID != binding.ID {
		t.Fatalf("evidence spec ID = %q, want %q", evidence.SpecID, binding.ID)
	}
	if evidence.Entrypoint != "GoTTGenerated.Implementation.RolloutApplyRollout" {
		t.Fatalf("evidence entrypoint = %q", evidence.Entrypoint)
	}
	if evidence.EntryName != "RolloutApplyRollout" {
		t.Fatalf("evidence entry name = %q", evidence.EntryName)
	}
	wantCompileOrder := []string{
		"GoTTRuntime",
		"GoTTGenerated.Types",
		"model.RolloutModel",
		"GoTTAppSpec",
		"GoTTGenerated.SpecPhaseCheck",
		"GoTTGenerated.Implementation",
		"GoTTAppSpecProof",
		"GoTTCheck",
	}
	if len(evidence.CompileOrder) != len(wantCompileOrder) {
		t.Fatalf("compile order = %v, want %v", evidence.CompileOrder, wantCompileOrder)
	}
	for i := range wantCompileOrder {
		if evidence.CompileOrder[i] != wantCompileOrder[i] {
			t.Fatalf("compile order = %v, want %v", evidence.CompileOrder, wantCompileOrder)
		}
	}
	wantClosure := []string{
		"GoTTAppSpec.domain",
		"GoTTAppSpec.domainWitness",
		"GoTTAppSpec.specification",
		"GoTTGenerated.Implementation.RolloutApplyRollout",
		"GoTTAppSpecProof.proof",
		"GoTTCheck.contract",
		"GoTTCheck.witness",
	}
	if len(evidence.Closure) != len(wantClosure) {
		t.Fatalf("closure = %v, want %v", evidence.Closure, wantClosure)
	}
	for i := range wantClosure {
		if evidence.Closure[i] != wantClosure[i] {
			t.Fatalf("closure = %v, want %v", evidence.Closure, wantClosure)
		}
	}
	generated := string(evidence.GeneratedImplementation)
	for _, helper := range []string{
		"RolloutContainsFrom",
		"RolloutContainsID",
		"RolloutUpsertFrom",
		"RolloutUpsertUnit",
		"RolloutApplyRollout",
		"let rec loop_b1",
	} {
		if !strings.Contains(generated, helper) {
			t.Fatalf("generated implementation omits transition closure element %q", helper)
		}
	}
	if len(evidence.AppModules) != len(binding.Modules) {
		t.Fatalf("evidence modules = %d, want %d", len(evidence.AppModules), len(binding.Modules))
	}
	modulesByName := make(map[string]leanbridge.BundleModuleEvidence, len(evidence.AppModules))
	for _, module := range evidence.AppModules {
		modulesByName[module.Name] = module
	}
	for _, want := range binding.Modules {
		got, ok := modulesByName[want.Name]
		if !ok {
			t.Fatalf("evidence omits module %q", want.Name)
		}
		if hex.EncodeToString(got.SHA256[:]) != want.SHA256 {
			t.Fatalf("evidence module %q digest mismatch", got.Name)
		}
		if string(got.Source) != want.Source {
			t.Fatalf("evidence module %q source mismatch", got.Name)
		}
	}
	if len(evidence.TCB.ObservedStandardAxioms) == 0 {
		t.Fatal("evidence observed standard axioms are empty")
	}
	proofAxioms, ok := evidence.Axioms["GoTTAppSpecProof.proof"]
	if !ok {
		t.Fatal("evidence axiom report omits GoTTAppSpecProof.proof")
	}
	for _, axiom := range proofAxioms {
		switch axiom {
		case "propext", "Classical.choice", "Quot.sound":
		default:
			t.Fatalf("GoTTAppSpecProof.proof depends on non-standard axiom %q", axiom)
		}
	}
}
