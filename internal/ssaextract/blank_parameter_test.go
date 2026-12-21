package ssaextract

import (
	"errors"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"testing"

	"github.com/DustinEwan/GoTT/internal/ir"
	"github.com/DustinEwan/GoTT/internal/tt"
)

func TestNestedProvenanceParameterNamesBlankDeclarations(t *testing.T) {
	tests := []struct {
		name        string
		declaration string
		count       int
		want        []string
		unsupported bool
	}{
		{
			name:        "single blank",
			declaration: "func Target(_ bool) bool { return true }",
			count:       1,
			unsupported: true,
		},
		{
			name:        "multiple separate blanks",
			declaration: "func Target(_ bool, _ bool) bool { return true }",
			count:       2,
			unsupported: true,
		},
		{
			name:        "multiple grouped blanks",
			declaration: "func Target(_, _ bool) bool { return true }",
			count:       2,
			unsupported: true,
		},
		{
			name:        "named",
			declaration: "func Target(first, second bool) bool { return first }",
			count:       2,
			want:        []string{"first", "second"},
		},
		{
			name:        "unnamed",
			declaration: "func Target(bool, bool) bool { return true }",
			count:       2,
			want:        []string{"", ""},
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fset := token.NewFileSet()
			file, err := parser.ParseFile(fset, "parameters.go", "package parameters\n"+test.declaration, 0)
			if err != nil {
				t.Fatalf("ParseFile: %v", err)
			}
			declaration, ok := file.Decls[0].(*ast.FuncDecl)
			if !ok {
				t.Fatalf("declaration has type %T, want *ast.FuncDecl", file.Decls[0])
			}
			got, err := nestedProvenanceParameterNames(declaration, test.count)
			if test.unsupported {
				if !errors.Is(err, ErrUnsupported) {
					t.Fatalf("nestedProvenanceParameterNames error = %v, want ErrUnsupported", err)
				}
				return
			}
			if err != nil {
				t.Fatalf("nestedProvenanceParameterNames: %v", err)
			}
			if len(got) != len(test.want) {
				t.Fatalf("parameter name count = %d, want %d", len(got), len(test.want))
			}
			for index := range test.want {
				if got[index] != test.want[index] {
					t.Errorf("parameter %d name = %q, want %q", index, got[index], test.want[index])
				}
			}
		})
	}
}

type blankParameterFixture struct {
	fn       *ir.Function
	want     Entrypoint
	mapping  *Mapping
	property Property
}

func loadBlankParameterFixture(t *testing.T, declaration string, bindingNames []string) blankParameterFixture {
	t.Helper()
	directory := t.TempDir()
	if err := os.WriteFile(filepath.Join(directory, "go.mod"), []byte("module example.com/blankparameter\n\ngo 1.23\n"), 0o600); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	sourcePath := filepath.Join(directory, "target.go")
	source := "package blankparameter\n\n" + declaration + "\n"
	if err := os.WriteFile(sourcePath, []byte(source), 0o600); err != nil {
		t.Fatalf("write source: %v", err)
	}
	fn, err := LoadAndExtract("file="+sourcePath, "Target")
	if err != nil {
		t.Fatalf("LoadAndExtract(Target): %v", err)
	}
	parameters := functionParameters(fn)
	if len(parameters) != len(bindingNames) {
		t.Fatalf("extracted parameter count = %d, want %d", len(parameters), len(bindingNames))
	}
	bindings := make([]ParameterBinding, len(parameters))
	for index, parameter := range parameters {
		bindings[index] = ParameterBinding{Value: parameter.ID, Name: bindingNames[index]}
	}
	mapping, err := Translate(fn, bindings)
	if err != nil {
		t.Fatalf("Translate(Target): %v", err)
	}
	return blankParameterFixture{
		fn:      fn,
		want:    mapping.Entry,
		mapping: mapping,
		property: Property{
			Expected: mapping.Root.Term,
			Proof:    tt.Proof{Kind: tt.ProofRefl},
		},
	}
}

func TestRefineSourceBackedBlankParametersUnsupported(t *testing.T) {
	tests := []struct {
		name         string
		declaration  string
		bindingNames []string
	}{
		{
			name:         "single blank with fresh binding",
			declaration:  "func Target(_ bool) bool { return true }",
			bindingNames: []string{"fresh"},
		},
		{
			name:         "single blank with literal blank binding",
			declaration:  "func Target(_ bool) bool { return true }",
			bindingNames: []string{"_"},
		},
		{
			name:         "multiple blanks with fresh bindings",
			declaration:  "func Target(_ bool, _ bool) bool { return true }",
			bindingNames: []string{"fresh0", "fresh1"},
		},
		{
			name:         "multiple blanks with mixed bindings",
			declaration:  "func Target(_, _ bool) bool { return true }",
			bindingNames: []string{"_", "fresh"},
		},
	}
	checks := []struct {
		name  string
		check func(*ir.Function, Entrypoint, *Mapping, Property) error
	}{
		{name: "CheckRefinement", check: CheckRefinement},
		{name: "CheckSyntheticRefinement", check: CheckSyntheticRefinement},
	}
	for _, test := range tests {
		for _, check := range checks {
			t.Run(test.name+"/"+check.name, func(t *testing.T) {
				fixture := loadBlankParameterFixture(t, test.declaration, test.bindingNames)
				err := check.check(fixture.fn, fixture.want, fixture.mapping, fixture.property)
				if !errors.Is(err, ErrUnsupported) {
					t.Fatalf("refinement error = %v, want ErrUnsupported", err)
				}
			})
		}
	}
}

func TestRefineSourceBackedParameterNameControls(t *testing.T) {
	checks := []struct {
		name  string
		check func(*ir.Function, Entrypoint, *Mapping, Property) error
	}{
		{name: "CheckRefinement", check: CheckRefinement},
		{name: "CheckSyntheticRefinement", check: CheckSyntheticRefinement},
	}
	tests := []struct {
		name         string
		declaration  string
		bindingNames []string
	}{
		{
			name:         "named declaration and matching binding",
			declaration:  "func Target(value bool) bool { return value }",
			bindingNames: []string{"value"},
		},
		{
			name:         "unnamed declaration with fresh binding",
			declaration:  "func Target(bool) bool { return true }",
			bindingNames: []string{"fresh"},
		},
	}
	for _, test := range tests {
		for _, check := range checks {
			t.Run(test.name+"/"+check.name, func(t *testing.T) {
				fixture := loadBlankParameterFixture(t, test.declaration, test.bindingNames)
				if err := check.check(fixture.fn, fixture.want, fixture.mapping, fixture.property); err != nil {
					t.Fatalf("refinement rejected valid control: %v", err)
				}
			})
		}
	}

	for _, check := range checks {
		t.Run("named declaration identity mismatch/"+check.name, func(t *testing.T) {
			fixture := loadBlankParameterFixture(t, "func Target(value bool) bool { return value }", []string{"other"})
			err := check.check(fixture.fn, fixture.want, fixture.mapping, fixture.property)
			if !errors.Is(err, ErrIdentity) {
				t.Fatalf("refinement error = %v, want ErrIdentity", err)
			}
			if errors.Is(err, ErrUnsupported) {
				t.Fatalf("named declaration mismatch misclassified as ErrUnsupported: %v", err)
			}
		})
	}
}

func TestRefineSyntheticMetadataFreeLiteralBlankBinding(t *testing.T) {
	parameter := &ir.Value{ID: "synthetic-parameter", Type: ir.TypeBool, Kind: ir.ValueParameter}
	result := &ir.Value{ID: "synthetic-result", Type: ir.TypeBool, Kind: ir.ValueInstruction}
	not := &ir.Instruction{Op: ir.OpNot, Result: result, Operands: []*ir.Value{parameter}}
	returnInstruction := &ir.Instruction{Op: ir.OpReturn, Operands: []*ir.Value{result}}
	entry := &ir.Block{ID: "synthetic-entry", Instructions: []*ir.Instruction{not, returnInstruction}}
	fn := &ir.Function{
		ID:          "example.com/synthetic.Not",
		PackagePath: "example.com/synthetic",
		Name:        "Not",
		Signature: ir.Signature{
			Params:  []ir.Type{ir.TypeBool},
			Results: []ir.Type{ir.TypeBool},
		},
		Entry:  entry,
		Blocks: []*ir.Block{entry},
		Values: []*ir.Value{parameter, result},
	}
	bindings := []ParameterBinding{{Value: parameter.ID, Name: "_"}}
	mapping, err := Translate(fn, bindings)
	if err != nil {
		t.Fatalf("Translate(metadata-free literal blank binding): %v", err)
	}
	property := Property{Expected: mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
	if err := CheckSyntheticRefinement(fn, mapping.Entry, mapping, property); err != nil {
		t.Fatalf("CheckSyntheticRefinement rejected metadata-free literal blank binding: %v", err)
	}
	if err := CheckRefinement(fn, mapping.Entry, mapping, property); !errors.Is(err, ErrIdentity) {
		t.Fatalf("CheckRefinement metadata-free error = %v, want ErrIdentity", err)
	}
}
