package leanbridge

import (
	"os"
	"path/filepath"
	"testing"
)

// TestLoadRuntimePackagesConsumerModule checks the module metadata needed by
// app-owned bindings. The module path and package name intentionally differ:
// runtime function symbols use the import path, while go/types uses the same
// path in FullName; neither may be inferred from the package's base name.
func TestLoadRuntimePackagesConsumerModule(t *testing.T) {
	dir := t.TempDir()
	writeModuleFixture(t, dir, "module-aware", "consumerapi")
	source := filepath.Join(dir, "app.go")

	loaded, err := loadRuntimePackages(functionIdentity{file: source})
	if err != nil {
		t.Fatalf("loadRuntimePackages(consumer module) error = %v", err)
	}
	if len(loaded) != 1 {
		t.Fatalf("loadRuntimePackages(consumer module) returned %d packages, want 1", len(loaded))
	}
	pkg := loaded[0]
	if pkg.PkgPath != "example.com/module-aware" || pkg.Name != "consumerapi" {
		t.Fatalf("loaded identity = %q/%q, want example.com/module-aware/consumerapi", pkg.PkgPath, pkg.Name)
	}
	if pkg.Module == nil {
		t.Fatal("loaded consumer package has nil Module; NeedModule was not honored")
	}
	if !pkg.Module.Main || pkg.Module.Path != "example.com/module-aware" || pkg.Module.Dir != dir || pkg.Module.GoMod != filepath.Join(dir, "go.mod") {
		t.Fatalf("loaded module metadata = %+v, want main module rooted at %q", pkg.Module, dir)
	}
}

func TestLoadRuntimePackagesExternalTestModule(t *testing.T) {
	dir := t.TempDir()
	writeModuleFixture(t, dir, "module-aware", "consumerapi")
	source := filepath.Join(dir, "app_test.go")
	testSource := []byte("package consumerapi_test\n\nfunc ExternalThreshold(value int) bool { return value >= 5 }\n")
	if err := os.WriteFile(source, testSource, 0o600); err != nil {
		t.Fatal(err)
	}
	loaded, err := loadRuntimePackages(functionIdentity{file: source})
	if err != nil {
		t.Fatalf("loadRuntimePackages(external test module) error = %v", err)
	}
	if len(loaded) != 1 {
		t.Fatalf("loadRuntimePackages(external test module) returned %d packages, want 1", len(loaded))
	}
	if loaded[0].Module == nil || !loaded[0].Module.Main || loaded[0].Module.Path != "example.com/module-aware" {
		t.Fatalf("external test package module metadata = %+v", loaded[0].Module)
	}
	candidates, err := buildFunctionCandidates(loaded)
	if err != nil {
		t.Fatalf("buildFunctionCandidates(external test module) error = %v", err)
	}
	var identity functionIdentity
	for _, candidate := range candidates {
		if candidate.object != nil && candidate.object.Name() == "ExternalThreshold" {
			if identity.name != "" {
				t.Fatalf("external test function has duplicate identities %q and %q", identity.name, candidate.object.FullName())
			}
			identity.name = candidate.object.FullName()
		}
	}
	if identity.name == "" {
		t.Fatal("external test function candidate was not found")
	}
	if _, err := selectFunctionCandidate(candidates, identity); err != nil {
		t.Fatalf("selectFunctionCandidate(external test module) error = %v", err)
	}
}

func TestLoadRuntimePackagesRejectsNonModuleLayout(t *testing.T) {
	dir := t.TempDir()
	source := filepath.Join(dir, "app.go")
	if err := os.WriteFile(source, []byte("package standalone\n\nfunc Ready(value int) bool { return value >= 1 }\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if _, err := loadRuntimePackages(functionIdentity{file: source}); err == nil {
		t.Fatal("loadRuntimePackages(non-module layout) unexpectedly succeeded")
	}
}

func writeModuleFixture(t *testing.T, dir, modulePath, packageName string) {
	t.Helper()
	files := map[string]string{
		"go.mod": "module example.com/" + modulePath + "\n\ngo 1.26.8\n",
		"app.go": "package " + packageName + "\n\nfunc Threshold(value int) bool { return value >= 5 }\n",
	}
	for name, contents := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(contents), 0o600); err != nil {
			t.Fatal(err)
		}
	}
}
