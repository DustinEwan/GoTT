package leanbundle

import (
	"crypto/sha256"
	"strings"
	"testing"
)

func module(name, source string) Module {
	return NewModule(name, []byte(source))
}

func TestValidateModuleName(t *testing.T) {
	for _, valid := range []string{"A", "Init", "GoTTAppSpec", "GoTTGenerated.Types", "A.B_C9", "A.b'"} {
		if err := ValidateModuleName(valid); err != nil {
			t.Errorf("ValidateModuleName(%q) = %v, want nil", valid, err)
		}
	}
	invalid := []string{
		"", ".", "..", "A.", ".A", "A..B", "A/B", "../Evil", "/Evil", `A\B`,
		"1A", "A.1B", "A-B", "A B", "A\x00B", "A\nB", "A._", "_", "Ä.B",
		strings.Repeat("A", 1025),
	}
	for _, name := range invalid {
		if err := ValidateModuleName(name); err == nil {
			t.Errorf("ValidateModuleName(%q) = nil, want error", name)
		}
	}
}

func TestNewBundleBasicValidation(t *testing.T) {
	if _, err := NewBundle(nil); err == nil {
		t.Fatal("NewBundle(nil) succeeded, want error")
	}
	duplicate := []Module{module("A", "def A.x := 1\n"), module("A", "def A.y := 2\n")}
	if _, err := NewBundle(duplicate); err == nil {
		t.Fatal("duplicate module bundle succeeded, want error")
	}
	badHash := module("A", "def A.x := 1\n")
	badHash.SHA256[0] ^= 0xff
	if _, err := NewBundle([]Module{badHash}); err == nil || !strings.Contains(err.Error(), "SHA-256") {
		t.Fatalf("hash mismatch error = %v, want SHA-256 error", err)
	}
	badSource := module("A", "def A.x := 1\n")
	badSource.Source = append(badSource.Source, 0)
	badSource.SHA256 = sha256.Sum256(badSource.Source)
	if _, err := NewBundle([]Module{badSource}); err == nil || !strings.Contains(err.Error(), "NUL") {
		t.Fatalf("NUL source error = %v, want NUL error", err)
	}
	badUTF8 := Module{Name: "A", Source: []byte{0xff, 0xfe}, SHA256: sha256.Sum256([]byte{0xff, 0xfe})}
	if _, err := NewBundle([]Module{badUTF8}); err == nil || !strings.Contains(err.Error(), "UTF-8") {
		t.Fatalf("invalid UTF-8 error = %v, want UTF-8 error", err)
	}
	badCR := module("A", "def A.x := 1\r\n")
	if _, err := NewBundle([]Module{badCR}); err == nil || !strings.Contains(err.Error(), "carriage") {
		t.Fatalf("CR source error = %v, want carriage return error", err)
	}

	for _, reserved := range []string{
		"GoTTGenerated",
		"GoTTRuntime", "GoTTRuntime.Extra",
		"GoTTGenerated.Types", "GoTTGenerated.Types.Extra",
		"GoTTGenerated.Implementation", "GoTTGenerated.Implementation.Extra",
		"GoTTCheck", "GoTTCheck.Extra",
	} {
		if _, err := NewBundle([]Module{module(reserved, "def X.x := 1\n")}); err == nil || !strings.Contains(err.Error(), "reserved generated") {
			t.Errorf("reserved module %q error = %v, want reserved generated error", reserved, err)
		}
	}
}

func TestBundleTopologicalOrderAndCopies(t *testing.T) {
	bundle, err := NewBundle([]Module{
		module("Zeta", "import Alpha\ndef Zeta.z := 1\n"),
		module("Alpha", "import Init.Data.List\ndef Alpha.a := 1\n"),
		module("Beta", "def Beta.b := 1\n"),
	})
	if err != nil {
		t.Fatalf("NewBundle: %v", err)
	}
	got := bundle.CompileOrder()
	want := []string{"Alpha", "Beta", "Zeta"}
	if strings.Join(got, ",") != strings.Join(want, ",") {
		t.Fatalf("CompileOrder = %v, want %v", got, want)
	}
	if imports := bundle.Imports("Zeta"); len(imports) != 1 || imports[0] != "Alpha" {
		t.Fatalf("Zeta imports = %v, want [Alpha]", imports)
	}
	modules := bundle.Modules()
	modules[0].Source[0] = 'X'
	again, _ := bundle.Module("Alpha")
	if again.Source[0] == 'X' {
		t.Fatal("Bundle.Module returned mutable source storage")
	}
}

func TestBundleImportRules(t *testing.T) {
	validImports := []string{"Init", "Init.Prelude", "Init.Data.List", "Init.Control.State", "GoTTRuntime", "GoTTGenerated.Types", "GoTTGenerated.Implementation"}
	for _, importName := range validImports {
		bundle, err := NewBundle([]Module{
			module("ProofUser", "import "+importName+"\ndef ProofUser.x := 1\n"),
		})
		if err != nil {
			t.Errorf("import %q rejected: %v", importName, err)
		} else if imports := bundle.Imports("ProofUser"); len(imports) != 1 || imports[0] != importName {
			t.Errorf("import %q parsed as %v", importName, imports)
		}
	}

	for _, importName := range []string{
		"Lean", "Lean.Elab", "Lake", "Lake.Build",
		"Init.Meta", "Init.Meta.Basic", "Init.System", "Init.System.IO", "Init.Dynamic",
		"Mathlib", "Std.Data.HashMap",
	} {
		_, err := NewBundle([]Module{module("A", "import "+importName+"\ndef A.x := 1\n")})
		if err == nil {
			t.Errorf("import %q accepted, want error", importName)
			continue
		}
		if (importName == "Lean" || strings.HasPrefix(importName, "Lean.") ||
			importName == "Init.Meta" || strings.HasPrefix(importName, "Init.Meta.")) &&
			!strings.Contains(err.Error(), "forbidden") {
			t.Errorf("import %q error = %v, want forbidden meta error", importName, err)
		}
	}

	if _, err := NewBundle([]Module{module("A", "import Missing\ndef A.x := 1\n")}); err == nil {
		t.Fatal("missing import accepted, want error")
	}
	if _, err := NewBundle([]Module{
		module("A", "import B\ndef A.x := 1\n"),
		module("B", "import A\ndef B.x := 1\n"),
	}); err == nil || !strings.Contains(err.Error(), "cycle") {
		t.Fatalf("cycle error = %v, want cycle error", err)
	}
	if _, err := NewBundle([]Module{module("A", "import A\ndef A.x := 1\n")}); err == nil || !strings.Contains(err.Error(), "cycle") {
		t.Fatalf("self cycle error = %v, want cycle error", err)
	}
}

func TestBundleSpecIndependence(t *testing.T) {
	if _, err := NewBundle([]Module{
		module(ModuleAppSpec, "import GoTTGenerated.Implementation\ndef GoTTAppSpec.domain := True\n"),
	}); err == nil || !strings.Contains(err.Error(), "independent") {
		t.Fatalf("spec importing implementation error = %v, want independence error", err)
	}
	if _, err := NewBundle([]Module{
		module(ModuleAppSpec, "import Model\ndef GoTTAppSpec.domain := True\n"),
		module("Model", "import GoTTGenerated.Implementation\ndef Model.x := 1\n"),
	}); err == nil || !strings.Contains(err.Error(), "independent") {
		t.Fatalf("transitive spec implementation import error = %v, want independence error", err)
	}
	if _, err := NewBundle([]Module{
		module(ModuleAppSpec, "import GoTTAppSpecProof\ndef GoTTAppSpec.domain := True\n"),
		module(ModuleAppSpecProof, "def GoTTAppSpecProof.proof := True\n"),
	}); err == nil || !strings.Contains(err.Error(), "independent") {
		t.Fatalf("spec importing proof error = %v, want independence error", err)
	}
	if _, err := NewBundle([]Module{
		module(ModuleAppSpec, "import Model\ndef GoTTAppSpec.domain := True\n"),
		module("Model", "import GoTTGenerated.Types\ndef Model.x := 1\n"),
		module(ModuleAppSpecProof, "import GoTTGenerated.Implementation\ndef GoTTAppSpecProof.proof := True\n"),
	}); err != nil {
		t.Fatalf("valid spec/proof bundle rejected: %v", err)
	}
}
