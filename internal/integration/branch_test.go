package integration_test

import (
	"crypto/sha256"
	"errors"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"testing"

	branchexample "github.com/DustinEwan/GoTT/examples/branch"
	"github.com/DustinEwan/GoTT/internal/ir"
	branchproof "github.com/DustinEwan/GoTT/internal/proofs/branch"
	"github.com/DustinEwan/GoTT/internal/ssaextract"
	"github.com/DustinEwan/GoTT/internal/tt"
)

const branchIntegrationPackage = "github.com/DustinEwan/GoTT/examples/branch"

type branchIntegrationFixture struct {
	fn       *ir.Function
	want     ssaextract.Entrypoint
	mapping  *ssaextract.Mapping
	property ssaextract.Property
	bindings []ssaextract.ParameterBinding
	source   string
	hash     [32]byte

	conditionID ir.ValueID
	valueID     ir.ValueID
	notID       ir.ValueID
	phiID       ir.ValueID
}

func newBranchIntegrationFixture(t *testing.T) branchIntegrationFixture {
	t.Helper()
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok {
		t.Fatal("could not locate integration test")
	}
	source := filepath.Clean(filepath.Join(filepath.Dir(thisFile), "..", "..", "examples", "branch", "branch.go"))
	contents, err := os.ReadFile(source)
	if err != nil {
		t.Fatal(err)
	}
	hash := sha256.Sum256(contents)

	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, source, nil, 0)
	if err != nil {
		t.Fatal(err)
	}
	var declaration *ast.FuncDecl
	for _, decl := range file.Decls {
		if candidate, ok := decl.(*ast.FuncDecl); ok && candidate.Recv == nil && candidate.Name.Name == "Toggle" {
			declaration = candidate
		}
	}
	if declaration == nil {
		t.Fatal("production Toggle declaration not found")
	}
	declarationPosition := fset.PositionFor(declaration.Name.Pos(), false)
	var parameterPositions []ir.SourcePos
	for _, field := range declaration.Type.Params.List {
		for _, name := range field.Names {
			position := fset.PositionFor(name.Pos(), false)
			parameterPositions = append(parameterPositions, ir.SourcePos{File: source, Line: position.Line, Column: position.Column})
		}
	}
	if len(parameterPositions) != 2 {
		t.Fatalf("Toggle has %d source parameters, want 2", len(parameterPositions))
	}

	fn, err := ssaextract.LoadAndExtract(branchIntegrationPackage, "Toggle")
	if err != nil {
		t.Fatal(err)
	}
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatal(err)
	}
	var parameters []*ir.Value
	for _, value := range fn.Values {
		if value.Kind == ir.ValueParameter {
			parameters = append(parameters, value)
		}
	}
	if len(parameters) != 2 {
		t.Fatalf("Toggle has %d IR parameters, want 2", len(parameters))
	}
	bindings := make([]ssaextract.ParameterBinding, 2)
	for i, position := range parameterPositions {
		var matches []*ir.Value
		for _, value := range parameters {
			if branchIntegrationPositionEqual(value.Source, position) {
				matches = append(matches, value)
			}
		}
		if len(matches) != 1 {
			t.Fatalf("parameter source position %+v has %d matches, want 1", position, len(matches))
		}
		if matches[0] != parameters[i] {
			t.Fatalf("parameter %d is not in declaration order", i)
		}
		bindings[i] = ssaextract.ParameterBinding{Value: matches[0].ID, Name: []string{"condition", "value"}[i]}
	}

	want := ssaextract.Entrypoint{
		PackagePath: branchIntegrationPackage,
		Name:        "Toggle",
		ID:          branchIntegrationPackage + ".Toggle",
		Signature: ir.Signature{
			Params:  []ir.Type{ir.TypeBool, ir.TypeBool},
			Results: []ir.Type{ir.TypeBool},
		},
		Source:   ir.SourceFile{Path: source, SHA256: hash},
		Position: ir.SourcePos{File: source, Line: declarationPosition.Line, Column: declarationPosition.Column},
		Params:   append([]ssaextract.ParameterBinding(nil), bindings...),
	}
	if fn.PackagePath != want.PackagePath || fn.Name != want.Name || fn.ID != want.ID ||
		!reflect.DeepEqual(fn.Signature, want.Signature) || fn.Source != want.Source || fn.Position != want.Position {
		t.Fatalf("extracted entrypoint does not match source declaration: fn=%+v want=%+v", fn, want)
	}
	mapping, err := ssaextract.Translate(fn, bindings)
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(mapping.Entry, want) {
		t.Fatalf("mapping entrypoint = %+v, want %+v", mapping.Entry, want)
	}

	fixture := branchIntegrationFixture{
		fn: fn, want: want, mapping: mapping,
		property: ssaextract.Property{Expected: branchproof.ExpectedTerm(), Proof: branchproof.ToggleCertificate()},
		bindings: bindings, source: source, hash: hash,
		conditionID: bindings[0].Value, valueID: bindings[1].Value,
	}
	for _, block := range fn.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Op == ir.OpNot && instruction.Result != nil {
				fixture.notID = instruction.Result.ID
			}
			if instruction.Op == ir.OpPhi && instruction.Result != nil {
				fixture.phiID = instruction.Result.ID
			}
		}
	}
	if fixture.notID == "" || fixture.phiID == "" {
		t.Fatal("could not identify extracted Not and phi values")
	}
	return fixture
}

func branchIntegrationPositionEqual(got, want ir.SourcePos) bool {
	return got.Line == want.Line && got.Column == want.Column && filepath.Clean(got.File) == filepath.Clean(want.File)
}

func TestBranchToggleIntegration(t *testing.T) {
	fixture := newBranchIntegrationFixture(t)
	if fixture.hash != sha256.Sum256(mustReadBranchSource(t, fixture.source)) {
		t.Fatal("recomputed source hash changed")
	}
	if err := branchproof.CheckToggleProof(); err != nil {
		t.Fatal(err)
	}

	fn := fixture.fn
	if len(fn.Blocks) != 4 || fn.Entry == nil || fn.Entry.ID != "b0" {
		t.Fatalf("Toggle blocks = %d, entry = %+v; want four blocks with b0 entry", len(fn.Blocks), fn.Entry)
	}
	entry := fn.Entry
	if len(entry.Instructions) != 1 || entry.Instructions[0].Op != ir.OpBranch ||
		len(entry.Instructions[0].Operands) != 1 || entry.Instructions[0].Operands[0].ID != fixture.conditionID ||
		len(entry.Successors) != 2 || entry.Successors[0].ID != "b1" || entry.Successors[1].ID != "b3" {
		t.Fatalf("entry is not branch(condition) with ordered b1/b3 arms: %+v", entry)
	}
	trueArm, falseArm := entry.Successors[0], entry.Successors[1]
	if len(trueArm.Instructions) != 2 || trueArm.Instructions[0].Op != ir.OpNot ||
		trueArm.Instructions[0].Result == nil || trueArm.Instructions[0].Result.ID != fixture.notID ||
		len(trueArm.Instructions[0].Operands) != 1 || trueArm.Instructions[0].Operands[0].ID != fixture.valueID ||
		trueArm.Instructions[1].Op != ir.OpJump || len(trueArm.Successors) != 1 || trueArm.Successors[0].ID != "b2" {
		t.Fatalf("true arm is not Not(value), Jump(b2): %+v", trueArm)
	}
	if len(falseArm.Instructions) != 1 || falseArm.Instructions[0].Op != ir.OpJump ||
		len(falseArm.Successors) != 1 || falseArm.Successors[0].ID != "b2" {
		t.Fatalf("false arm is not Jump(b2): %+v", falseArm)
	}
	merge := trueArm.Successors[0]
	if merge.ID != "b2" || len(merge.Instructions) != 2 || merge.Instructions[0].Op != ir.OpPhi ||
		merge.Instructions[0].Result == nil || merge.Instructions[0].Result.ID != fixture.phiID ||
		merge.Instructions[1].Op != ir.OpReturn || len(merge.Successors) != 0 {
		t.Fatalf("merge is not phi/return b2: %+v", merge)
	}
	phi := merge.Instructions[0].Phi
	if phi == nil || len(phi.Inputs) != 2 {
		t.Fatalf("merge phi = %+v, want two inputs", phi)
	}
	var sawNot, sawValue bool
	for _, input := range phi.Inputs {
		switch {
		case input.Block == trueArm && input.Value.ID == fixture.notID:
			sawNot = true
		case input.Block == falseArm && input.Value.ID == fixture.valueID:
			sawValue = true
		default:
			t.Errorf("phi input %s from %s is not predecessor-specific", input.Value.ID, input.Block.ID)
		}
	}
	if !sawNot || !sawValue {
		t.Fatalf("phi inputs do not select Not(value) from true and value from false: %+v", phi.Inputs)
	}
	if len(merge.Instructions[1].Operands) != 1 || merge.Instructions[1].Operands[0].ID != fixture.phiID {
		t.Fatalf("return does not return the merge phi: %+v", merge.Instructions[1])
	}

	if got := fixture.mapping.Root.Term; !reflect.DeepEqual(got, branchproof.ToggleTerm()) {
		t.Fatalf("root = %#v, want ToggleTerm %#v", got, branchproof.ToggleTerm())
	}
	root := fixture.mapping.Root
	if root.True == nil || root.False == nil || root.True.Block != "b1" || root.False.Block != "b3" ||
		root.True.Next == nil || root.False.Next == nil || root.True.Next.Block != "b2" || root.False.Next.Block != "b2" ||
		root.True.Next.Pred != "b1" || root.False.Next.Pred != "b3" || root.True.Next == root.False.Next {
		t.Fatalf("path-specific branch/merge mappings are incorrect: root=%+v", root)
	}
	trueMerge, falseMerge := root.True.Next, root.False.Next
	notTerm := tt.If{Condition: tt.Var{Name: "value"}, Then: tt.BoolConst{Value: false}, Else: tt.BoolConst{Value: true}}
	valueTerm := tt.Var{Name: "value"}
	if got := trueMerge.Values[fixture.notID].Term; !reflect.DeepEqual(got, notTerm) {
		t.Errorf("true-path Not mapping = %#v, want %#v", got, notTerm)
	}
	if got := falseMerge.Values[fixture.valueID].Term; !reflect.DeepEqual(got, valueTerm) {
		t.Errorf("false-path value mapping = %#v, want %#v", got, valueTerm)
	}
	if got := trueMerge.Values[fixture.phiID].Term; !reflect.DeepEqual(got, notTerm) {
		t.Errorf("true-path phi mapping = %#v, want Not(value)", got)
	}
	if got := falseMerge.Values[fixture.phiID].Term; !reflect.DeepEqual(got, valueTerm) {
		t.Errorf("false-path phi mapping = %#v, want value", got)
	}

	for name, check := range map[string]func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error{
		"pinned":    ssaextract.CheckBranchRefinement,
		"generic":   ssaextract.CheckRefinement,
		"synthetic": ssaextract.CheckSyntheticRefinement,
	} {
		if err := check(fn, fixture.want, fixture.mapping, fixture.property); err != nil {
			t.Errorf("%s refinement with independent property: %v", name, err)
		}
	}

	for _, test := range []struct {
		condition, value, want bool
	}{{false, false, false}, {false, true, true}, {true, false, true}, {true, true, false}} {
		env := tt.Environment{"condition": tt.BoolValue(test.condition), "value": tt.BoolValue(test.value)}
		for _, term := range []struct {
			name string
			term tt.Term
		}{{"root", fixture.mapping.Root.Term}, {"ExpectedTerm", branchproof.ExpectedTerm()}} {
			value, err := tt.Eval(term.term, env)
			if err != nil {
				t.Fatal(err)
			}
			got, ok := value.Bool()
			goGot := branchexample.Toggle(test.condition, test.value)
			if !ok || got != test.want || goGot != test.want {
				t.Errorf("%s(%t,%t): TT=%t Go=%t, want %t", term.name, test.condition, test.value, got, goGot, test.want)
			}
		}
	}
}

func mustReadBranchSource(t *testing.T, path string) []byte {
	t.Helper()
	contents, err := os.ReadFile(path)
	if err != nil {
		t.Fatal(err)
	}
	return contents
}

func TestBranchRefinementRejectsSelfAndAlteredProperties(t *testing.T) {
	base := newBranchIntegrationFixture(t)
	tests := []struct {
		name     string
		property func(branchIntegrationFixture) ssaextract.Property
	}{
		{name: "root plus Refl", property: func(f branchIntegrationFixture) ssaextract.Property {
			return ssaextract.Property{Expected: f.mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
		}},
		{name: "ToggleTerm plus Refl", property: func(f branchIntegrationFixture) ssaextract.Property {
			return ssaextract.Property{Expected: branchproof.ToggleTerm(), Proof: tt.Proof{Kind: tt.ProofRefl}}
		}},
		{name: "ExpectedTerm plus Refl", property: func(f branchIntegrationFixture) ssaextract.Property {
			return ssaextract.Property{Expected: branchproof.ExpectedTerm(), Proof: tt.Proof{Kind: tt.ProofRefl}}
		}},
		{name: "ToggleTerm plus independent certificate", property: func(f branchIntegrationFixture) ssaextract.Property {
			return ssaextract.Property{Expected: branchproof.ToggleTerm(), Proof: branchproof.ToggleCertificate()}
		}},
		{name: "changed expected result", property: func(f branchIntegrationFixture) ssaextract.Property {
			expected := branchproof.ExpectedTerm().(tt.If)
			expected.Else = tt.BoolConst{Value: true}
			return ssaextract.Property{Expected: expected, Proof: branchproof.ToggleCertificate()}
		}},
		{name: "changed certificate leaf", property: func(f branchIntegrationFixture) ssaextract.Property {
			certificate := branchproof.ToggleCertificate()
			inner := certificate.Cases[0].Proof
			inner.Cases[0].Proof = tt.Proof{}
			certificate.Cases[0].Proof = inner
			return ssaextract.Property{Expected: branchproof.ExpectedTerm(), Proof: certificate}
		}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fixture := cloneBranchIntegrationFixture(base)
			property := test.property(fixture)
			for name, check := range map[string]func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error{
				"pinned":    ssaextract.CheckBranchRefinement,
				"generic":   ssaextract.CheckRefinement,
				"synthetic": ssaextract.CheckSyntheticRefinement,
			} {
				err := check(fixture.fn, fixture.want, fixture.mapping, property)
				branchIntegrationRequireError(t, name, err, ssaextract.ErrMapping)
			}
		})
	}
}

func TestBranchRefinementRejectsIdentitySourceAndBindingTampering(t *testing.T) {
	base := newBranchIntegrationFixture(t)
	for _, representation := range []string{"function", "want", "mapping_entrypoint"} {
		for _, component := range []string{"package_path", "name", "function_ID"} {
			t.Run(representation+"/"+component, func(t *testing.T) {
				fixture := cloneBranchIntegrationFixture(base)
				branchIntegrationTamperIdentity(&fixture, representation, component)
				want := ssaextract.ErrIdentity
				if representation == "mapping_entrypoint" {
					want = ssaextract.ErrMapping
				}
				err := ssaextract.CheckBranchRefinement(fixture.fn, fixture.want, fixture.mapping, fixture.property)
				branchIntegrationRequireError(t, "identity tamper", err, want)
			})
		}
	}

	tests := []struct {
		name   string
		mutate func(*branchIntegrationFixture)
		want   error
	}{
		{name: "function signature parameter count", mutate: func(f *branchIntegrationFixture) {
			f.fn.Signature.Params = f.fn.Signature.Params[:1]
		}, want: ssaextract.ErrIdentity},
		{name: "want signature parameter type", mutate: func(f *branchIntegrationFixture) {
			f.want.Signature.Params[0] = ir.TypeInt
		}, want: ssaextract.ErrIdentity},
		{name: "mapping signature parameter type", mutate: func(f *branchIntegrationFixture) {
			f.mapping.Entry.Signature.Params[0] = ir.TypeInt
		}, want: ssaextract.ErrMapping},
		{name: "function source hash", mutate: func(f *branchIntegrationFixture) {
			f.fn.Source.SHA256[0] ^= 1
		}, want: ssaextract.ErrIdentity},
		{name: "want source hash", mutate: func(f *branchIntegrationFixture) {
			f.want.Source.SHA256[0] ^= 1
		}, want: ssaextract.ErrIdentity},
		{name: "mapping source hash", mutate: func(f *branchIntegrationFixture) {
			f.mapping.Entry.Source.SHA256[0] ^= 1
		}, want: ssaextract.ErrMapping},
		{name: "function source path", mutate: func(f *branchIntegrationFixture) {
			f.fn.Source.Path = "/tmp/tampered-branch.go"
		}, want: ssaextract.ErrIdentity},
		{name: "want source path", mutate: func(f *branchIntegrationFixture) {
			f.want.Source.Path = "/tmp/tampered-branch.go"
		}, want: ssaextract.ErrIdentity},
		{name: "mapping source path", mutate: func(f *branchIntegrationFixture) {
			f.mapping.Entry.Source.Path = "/tmp/tampered-branch.go"
		}, want: ssaextract.ErrMapping},
		{name: "function declaration position", mutate: func(f *branchIntegrationFixture) {
			f.fn.Position.Line++
		}, want: ssaextract.ErrIdentity},
		{name: "want declaration column", mutate: func(f *branchIntegrationFixture) {
			f.want.Position.Column++
		}, want: ssaextract.ErrIdentity},
		{name: "mapping declaration file", mutate: func(f *branchIntegrationFixture) {
			f.mapping.Entry.Position.File = "/tmp/tampered-branch.go"
		}, want: ssaextract.ErrMapping},
		{name: "want parameter order", mutate: func(f *branchIntegrationFixture) {
			f.want.Params[0], f.want.Params[1] = f.want.Params[1], f.want.Params[0]
		}, want: ssaextract.ErrIdentity},
		{name: "mapping parameter name", mutate: func(f *branchIntegrationFixture) {
			f.mapping.Entry.Params[0].Name = "value"
		}, want: ssaextract.ErrMapping},
		{name: "function parameter source position", mutate: func(f *branchIntegrationFixture) {
			for _, value := range f.fn.Values {
				if value.ID == f.conditionID {
					value.Source.Line++
				}
			}
		}, want: ssaextract.ErrMapping},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fixture := cloneBranchIntegrationFixture(base)
			test.mutate(&fixture)
			err := ssaextract.CheckBranchRefinement(fixture.fn, fixture.want, fixture.mapping, fixture.property)
			branchIntegrationRequireError(t, test.name, err, test.want)
		})
	}
}

func branchIntegrationTamperIdentity(fixture *branchIntegrationFixture, representation, component string) {
	var packagePath, name, id string
	if representation == "function" {
		packagePath, name, id = fixture.fn.PackagePath, fixture.fn.Name, fixture.fn.ID
	} else {
		entry := &fixture.want
		if representation == "mapping_entrypoint" {
			entry = &fixture.mapping.Entry
		}
		packagePath, name, id = entry.PackagePath, entry.Name, entry.ID
	}
	switch component {
	case "package_path":
		packagePath = "example.com/tampered"
	case "name":
		name = "Other"
	case "function_ID":
		id = "example.com/tampered.Other"
	}
	if representation == "function" {
		fixture.fn.PackagePath, fixture.fn.Name, fixture.fn.ID = packagePath, name, id
	} else {
		entry := &fixture.want
		if representation == "mapping_entrypoint" {
			entry = &fixture.mapping.Entry
		}
		entry.PackagePath, entry.Name, entry.ID = packagePath, name, id
	}
}

func TestBranchRefinementRejectsCFGAndPathTampering(t *testing.T) {
	base := newBranchIntegrationFixture(t)
	tests := []struct {
		name   string
		mutate func(*branchIntegrationFixture)
	}{
		{name: "ordered successors", mutate: func(f *branchIntegrationFixture) {
			f.fn.Entry.Successors[0], f.fn.Entry.Successors[1] = f.fn.Entry.Successors[1], f.fn.Entry.Successors[0]
		}},
		{name: "phi values attached to wrong predecessors", mutate: func(f *branchIntegrationFixture) {
			_, phiInstruction := branchIntegrationMergePhi(f)
			phiInstruction.Phi.Inputs[0].Value, phiInstruction.Phi.Inputs[1].Value = phiInstruction.Phi.Inputs[1].Value, phiInstruction.Phi.Inputs[0].Value
		}},
		{name: "phi predecessor", mutate: func(f *branchIntegrationFixture) {
			_, phiInstruction := branchIntegrationMergePhi(f)
			phiInstruction.Phi.Inputs[0].Block = phiInstruction.Phi.Inputs[1].Block
		}},
		{name: "true arm operand", mutate: func(f *branchIntegrationFixture) {
			trueArm := f.fn.Entry.Successors[0]
			for _, value := range f.fn.Values {
				if value.ID == f.conditionID {
					trueArm.Instructions[0].Operands[0] = value
				}
			}
		}},
		{name: "false arm successor", mutate: func(f *branchIntegrationFixture) {
			f.fn.Entry.Successors[1].Successors[0] = f.fn.Entry.Successors[0]
		}},
		{name: "stored block order", mutate: func(f *branchIntegrationFixture) {
			f.fn.Blocks[1], f.fn.Blocks[2] = f.fn.Blocks[2], f.fn.Blocks[1]
		}},
		{name: "root term", mutate: func(f *branchIntegrationFixture) {
			f.mapping.Root.Term = branchproof.ExpectedTerm()
		}},
		{name: "true merge path phi", mutate: func(f *branchIntegrationFixture) {
			f.mapping.Root.True.Next.Values[f.phiID] = ssaextract.ValueMapping{Term: tt.Var{Name: "value"}, Proof: tt.Proof{Kind: tt.ProofRefl}}
		}},
		{name: "false merge path phi", mutate: func(f *branchIntegrationFixture) {
			f.mapping.Root.False.Next.Values[f.phiID] = ssaextract.ValueMapping{Term: branchproof.ToggleTerm(), Proof: tt.Proof{Kind: tt.ProofRefl}}
		}},
		{name: "mapping predecessor", mutate: func(f *branchIntegrationFixture) {
			f.mapping.Root.True.Next.Pred = "b3"
		}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fixture := cloneBranchIntegrationFixture(base)
			test.mutate(&fixture)
			err := ssaextract.CheckBranchRefinement(fixture.fn, fixture.want, fixture.mapping, fixture.property)
			branchIntegrationRequireError(t, test.name, err, ssaextract.ErrMapping)
		})
	}
}

func branchIntegrationMergePhi(fixture *branchIntegrationFixture) (*ir.Block, *ir.Instruction) {
	for _, block := range fixture.fn.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Op == ir.OpPhi && instruction.Result != nil && instruction.Result.ID == fixture.phiID {
				return block, instruction
			}
		}
	}
	return nil, nil
}

func TestBranchErasedProductionShapeRejectsSyntheticSelfProperty(t *testing.T) {
	fixture := cloneBranchIntegrationFixture(newBranchIntegrationFixture(t))
	fixture.fn.PackagePath, fixture.fn.Name, fixture.fn.ID = "", "", ""
	fixture.fn.Source, fixture.fn.Position = ir.SourceFile{}, ir.SourcePos{}
	for _, entry := range []*ssaextract.Entrypoint{&fixture.want, &fixture.mapping.Entry} {
		entry.PackagePath, entry.Name, entry.ID = "", "", ""
		entry.Source, entry.Position = ir.SourceFile{}, ir.SourcePos{}
	}
	for _, value := range fixture.fn.Values {
		value.Source = ir.SourcePos{}
	}
	for _, block := range fixture.fn.Blocks {
		for _, instruction := range block.Instructions {
			instruction.Source = ir.SourcePos{}
		}
	}
	property := ssaextract.Property{Expected: fixture.mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
	for name, check := range map[string]func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error{
		"generic":   ssaextract.CheckRefinement,
		"synthetic": ssaextract.CheckSyntheticRefinement,
	} {
		err := check(fixture.fn, fixture.want, fixture.mapping, property)
		branchIntegrationRequireError(t, name+" erased production shape", err, ssaextract.ErrIdentity)
	}
}

func TestBranchNonproductionSyntheticControl(t *testing.T) {
	left := &ir.Value{ID: "left", Type: ir.TypeBool, Kind: ir.ValueParameter}
	right := &ir.Value{ID: "right", Type: ir.TypeBool, Kind: ir.ValueParameter}
	result := &ir.Value{ID: "result", Type: ir.TypeBool, Kind: ir.ValueInstruction}
	operation := &ir.Instruction{Op: ir.OpAnd, Result: result, Operands: []*ir.Value{left, right}}
	entry := &ir.Block{ID: "entry", Instructions: []*ir.Instruction{operation, {Op: ir.OpReturn, Operands: []*ir.Value{result}}}}
	fn := &ir.Function{
		ID: "example.com/handcrafted.Simple", PackagePath: "example.com/handcrafted", Name: "Simple",
		Signature: ir.Signature{Params: []ir.Type{ir.TypeBool, ir.TypeBool}, Results: []ir.Type{ir.TypeBool}},
		Entry:     entry, Blocks: []*ir.Block{entry}, Values: []*ir.Value{left, right, result},
	}
	mapping, err := ssaextract.Translate(fn, []ssaextract.ParameterBinding{{Value: "left", Name: "left"}, {Value: "right", Name: "right"}})
	if err != nil {
		t.Fatal(err)
	}
	property := ssaextract.Property{Expected: mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
	if err := ssaextract.CheckSyntheticRefinement(fn, mapping.Entry, mapping, property); err != nil {
		t.Fatalf("metadata-free nonproduction synthetic control: %v", err)
	}
	if err := ssaextract.CheckRefinement(fn, mapping.Entry, mapping, property); !errors.Is(err, ssaextract.ErrIdentity) {
		t.Fatalf("generic nonproduction control error = %v, want ErrIdentity", err)
	}
}

func branchIntegrationRequireError(t *testing.T, name string, err, want error) {
	t.Helper()
	if err == nil {
		t.Fatalf("%s returned nil, want %v", name, want)
	}
	if !errors.Is(err, want) {
		t.Fatalf("%s error = %v, want errors.Is(_, %v)", name, err, want)
	}
}

func cloneBranchIntegrationFixture(base branchIntegrationFixture) branchIntegrationFixture {
	return branchIntegrationFixture{
		fn: cloneBranchIntegrationFunction(base.fn), want: cloneBranchIntegrationEntrypoint(base.want),
		mapping: cloneBranchIntegrationMapping(base.mapping), property: cloneBranchIntegrationProperty(base.property),
		bindings: append([]ssaextract.ParameterBinding(nil), base.bindings...), source: base.source, hash: base.hash,
		conditionID: base.conditionID, valueID: base.valueID, notID: base.notID, phiID: base.phiID,
	}
}

func cloneBranchIntegrationFunction(fn *ir.Function) *ir.Function {
	if fn == nil {
		return nil
	}
	out := *fn
	out.Signature.Params = append([]ir.Type(nil), fn.Signature.Params...)
	out.Signature.Results = append([]ir.Type(nil), fn.Signature.Results...)
	out.Values = make([]*ir.Value, len(fn.Values))
	values := make(map[*ir.Value]*ir.Value, len(fn.Values))
	for i, value := range fn.Values {
		if value == nil {
			continue
		}
		cloned := *value
		if value.Constant != nil {
			constant := *value.Constant
			cloned.Constant = &constant
		}
		values[value] = &cloned
		out.Values[i] = &cloned
	}
	out.Blocks = make([]*ir.Block, len(fn.Blocks))
	blocks := make(map[*ir.Block]*ir.Block, len(fn.Blocks))
	for i, block := range fn.Blocks {
		if block == nil {
			continue
		}
		cloned := *block
		blocks[block] = &cloned
		out.Blocks[i] = &cloned
	}
	out.Entry = blocks[fn.Entry]
	for _, block := range fn.Blocks {
		if block == nil {
			continue
		}
		clonedBlock := blocks[block]
		clonedBlock.Successors = make([]*ir.Block, len(block.Successors))
		for i, successor := range block.Successors {
			clonedBlock.Successors[i] = blocks[successor]
		}
		clonedBlock.Instructions = make([]*ir.Instruction, len(block.Instructions))
		for i, instruction := range block.Instructions {
			if instruction == nil {
				continue
			}
			clonedInstruction := *instruction
			clonedInstruction.Operands = make([]*ir.Value, len(instruction.Operands))
			for j, operand := range instruction.Operands {
				clonedInstruction.Operands[j] = values[operand]
			}
			if instruction.Result != nil {
				clonedInstruction.Result = values[instruction.Result]
			}
			if instruction.Phi != nil {
				phi := *instruction.Phi
				phi.Result = values[phi.Result]
				phi.Inputs = make([]ir.PhiInput, len(instruction.Phi.Inputs))
				for j, input := range instruction.Phi.Inputs {
					input.Value = values[input.Value]
					input.Block = blocks[input.Block]
					phi.Inputs[j] = input
				}
				clonedInstruction.Phi = &phi
			}
			clonedBlock.Instructions[i] = &clonedInstruction
		}
	}
	return &out
}

func cloneBranchIntegrationEntrypoint(entry ssaextract.Entrypoint) ssaextract.Entrypoint {
	out := entry
	out.Signature.Params = append([]ir.Type(nil), entry.Signature.Params...)
	out.Signature.Results = append([]ir.Type(nil), entry.Signature.Results...)
	out.Params = append([]ssaextract.ParameterBinding(nil), entry.Params...)
	return out
}

func cloneBranchIntegrationMapping(mapping *ssaextract.Mapping) *ssaextract.Mapping {
	if mapping == nil {
		return nil
	}
	out := *mapping
	out.Entry = cloneBranchIntegrationEntrypoint(mapping.Entry)
	out.Root = cloneBranchIntegrationBlockMapping(mapping.Root)
	return &out
}

func cloneBranchIntegrationBlockMapping(block *ssaextract.BlockMapping) *ssaextract.BlockMapping {
	if block == nil {
		return nil
	}
	out := *block
	out.Values = make(map[ir.ValueID]ssaextract.ValueMapping, len(block.Values))
	for id, value := range block.Values {
		value.Term = cloneBranchIntegrationTerm(value.Term)
		value.Proof = cloneBranchIntegrationProof(value.Proof)
		out.Values[id] = value
	}
	out.True = cloneBranchIntegrationBlockMapping(block.True)
	out.False = cloneBranchIntegrationBlockMapping(block.False)
	out.Next = cloneBranchIntegrationBlockMapping(block.Next)
	return &out
}

func cloneBranchIntegrationProperty(property ssaextract.Property) ssaextract.Property {
	property.Expected = cloneBranchIntegrationTerm(property.Expected)
	property.Proof = cloneBranchIntegrationProof(property.Proof)
	return property
}

func cloneBranchIntegrationProof(proof tt.Proof) tt.Proof {
	out := proof
	if proof.Cases != nil {
		out.Cases = make([]tt.ProofCase, len(proof.Cases))
		for i, proofCase := range proof.Cases {
			proofCase.Proof = cloneBranchIntegrationProof(proofCase.Proof)
			out.Cases[i] = proofCase
		}
	}
	return out
}

func cloneBranchIntegrationTerm(term tt.Term) tt.Term {
	switch value := term.(type) {
	case tt.BoolConst, tt.UnitConst, tt.Var:
		return value
	case tt.Fun:
		value.Body = cloneBranchIntegrationTerm(value.Body)
		return value
	case tt.App:
		value.Function = cloneBranchIntegrationTerm(value.Function)
		value.Argument = cloneBranchIntegrationTerm(value.Argument)
		return value
	case tt.If:
		value.Condition = cloneBranchIntegrationTerm(value.Condition)
		value.Then = cloneBranchIntegrationTerm(value.Then)
		value.Else = cloneBranchIntegrationTerm(value.Else)
		return value
	case tt.Eq:
		value.Left = cloneBranchIntegrationTerm(value.Left)
		value.Right = cloneBranchIntegrationTerm(value.Right)
		return value
	case *tt.BoolConst:
		if value == nil {
			return (*tt.BoolConst)(nil)
		}
		cloned := *value
		return &cloned
	case *tt.UnitConst:
		if value == nil {
			return (*tt.UnitConst)(nil)
		}
		cloned := *value
		return &cloned
	case *tt.Var:
		if value == nil {
			return (*tt.Var)(nil)
		}
		cloned := *value
		return &cloned
	case *tt.Fun:
		if value == nil {
			return (*tt.Fun)(nil)
		}
		cloned := *value
		cloned.Body = cloneBranchIntegrationTerm(value.Body)
		return &cloned
	case *tt.App:
		if value == nil {
			return (*tt.App)(nil)
		}
		cloned := *value
		cloned.Function = cloneBranchIntegrationTerm(value.Function)
		cloned.Argument = cloneBranchIntegrationTerm(value.Argument)
		return &cloned
	case *tt.If:
		if value == nil {
			return (*tt.If)(nil)
		}
		cloned := *value
		cloned.Condition = cloneBranchIntegrationTerm(value.Condition)
		cloned.Then = cloneBranchIntegrationTerm(value.Then)
		cloned.Else = cloneBranchIntegrationTerm(value.Else)
		return &cloned
	case *tt.Eq:
		if value == nil {
			return (*tt.Eq)(nil)
		}
		cloned := *value
		cloned.Left = cloneBranchIntegrationTerm(value.Left)
		cloned.Right = cloneBranchIntegrationTerm(value.Right)
		return &cloned
	case nil:
		return nil
	default:
		panic("unexpected TT term in branch integration fixture")
	}
}
