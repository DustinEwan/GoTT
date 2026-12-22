package strategy

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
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

func TestConfigDecide_VerifySpecBundle(t *testing.T) {
	binding := leanbridge.SpecBundleBinding{
		ID: "strategy-config-decide",
		Modules: []leanbridge.SpecBundleModule{
			embeddedSpecModule(t, "StrategyModel", strategyModelSpec, strategyModelSpecSHA256),
			embeddedSpecModule(t, "GoTTAppSpec", strategyAppSpec, strategyAppSpecSHA256),
			embeddedSpecModule(t, "GoTTAppSpecProof", strategyAppSpecProof, strategyAppSpecProofSHA256),
		},
	}
	result, evidence, err := leanbridge.VerifySpecBundleWithEvidence(t, Config.Decide, binding)
	if err != nil {
		t.Fatalf("VerifySpecBundleWithEvidence: %v", err)
	}
	if result != leanbridge.LeanImplementationLevel {
		t.Fatalf("result = %v, want LeanImplementationLevel", result)
	}
	if evidence.SpecID != binding.ID {
		t.Fatalf("evidence spec ID = %q, want %q", evidence.SpecID, binding.ID)
	}
	if evidence.Entrypoint != "GoTTGenerated.Implementation.StrategyConfigDecide" {
		t.Fatalf("evidence entrypoint = %q", evidence.Entrypoint)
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
	if _, ok := evidence.Axioms["GoTTAppSpecProof.proof"]; !ok {
		t.Fatal("evidence axiom report omits GoTTAppSpecProof.proof")
	}
}

func TestPointerAdaptedMethodExpressionRejected(t *testing.T) {
	binding := leanbridge.SpecBundleBinding{
		ID: "strategy-pointer-wrapper",
		Modules: []leanbridge.SpecBundleModule{
			embeddedSpecModule(t, "StrategyModel", strategyModelSpec, strategyModelSpecSHA256),
			embeddedSpecModule(t, "GoTTAppSpec", strategyAppSpec, strategyAppSpecSHA256),
			embeddedSpecModule(t, "GoTTAppSpecProof", strategyAppSpecProof, strategyAppSpecProofSHA256),
		},
	}
	result, evidence, err := leanbridge.VerifySpecBundleWithEvidence(t, (*Config).Decide, binding)
	if !errors.Is(err, leanbridge.ErrUnsupported) {
		t.Fatalf("error = %v, want ErrUnsupported", err)
	}
	if result != leanbridge.Unsupported {
		t.Fatalf("result = %v, want Unsupported", result)
	}
	if evidence.SpecID != "" || len(evidence.AppModules) != 0 {
		t.Fatalf("failed verification returned evidence: %+v", evidence)
	}
}
