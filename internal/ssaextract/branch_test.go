package ssaextract

import (
	"reflect"
	"testing"

	"github.com/DustinEwan/GoTT/internal/ir"
	branchproof "github.com/DustinEwan/GoTT/internal/proofs/branch"
	"github.com/DustinEwan/GoTT/internal/tt"
)

func TestBranchExtractionStructureAndPinnedCertificate(t *testing.T) {
	fn, err := LoadAndExtract(branchPackagePath, "Toggle")
	if err != nil {
		t.Fatal(err)
	}
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatal(err)
	}
	if fn.PackagePath != branchPackagePath || fn.Name != "Toggle" || fn.ID != branchFunctionID {
		t.Fatalf("extracted identity = %+v", fn)
	}
	var parameters []*ir.Value
	for _, value := range fn.Values {
		if value.Kind == ir.ValueParameter {
			parameters = append(parameters, value)
		}
	}
	if len(parameters) != 2 {
		t.Fatalf("parameter count = %d, want 2", len(parameters))
	}
	bindings := []ParameterBinding{{Value: parameters[0].ID, Name: "condition"}, {Value: parameters[1].ID, Name: "value"}}
	mapping, err := Translate(fn, bindings)
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(mapping.Root.Term, branchproof.ToggleTerm()) {
		t.Fatalf("root = %#v, want ToggleTerm", mapping.Root.Term)
	}

	if len(fn.Blocks) != 4 || fn.Entry == nil || fn.Entry.ID != "b0" || len(fn.Entry.Successors) != 2 {
		t.Fatalf("unexpected block graph: %+v", fn.Blocks)
	}
	trueArm, falseArm := fn.Entry.Successors[0], fn.Entry.Successors[1]
	if trueArm.ID != "b1" || falseArm.ID != "b3" || len(trueArm.Instructions) != 2 ||
		trueArm.Instructions[0].Op != ir.OpNot || trueArm.Instructions[1].Op != ir.OpJump ||
		len(falseArm.Instructions) != 1 || falseArm.Instructions[0].Op != ir.OpJump {
		t.Fatalf("unexpected arm structure: true=%+v false=%+v", trueArm, falseArm)
	}
	merge := trueArm.Successors[0]
	if merge.ID != "b2" || falseArm.Successors[0] != merge || len(merge.Instructions) != 2 ||
		merge.Instructions[0].Op != ir.OpPhi || merge.Instructions[1].Op != ir.OpReturn {
		t.Fatalf("unexpected merge structure: %+v", merge)
	}
	phi := merge.Instructions[0].Phi
	if phi == nil || len(phi.Inputs) != 2 {
		t.Fatalf("phi = %+v, want two inputs", phi)
	}
	var sawNot, sawValue bool
	for _, input := range phi.Inputs {
		if input.Block == trueArm && input.Value == trueArm.Instructions[0].Result {
			sawNot = true
		}
		if input.Block == falseArm && input.Value == parameters[1] {
			sawValue = true
		}
	}
	if !sawNot || !sawValue {
		t.Fatalf("phi inputs are not predecessor-specific: %+v", phi.Inputs)
	}
	if len(merge.Instructions[1].Operands) != 1 || merge.Instructions[1].Operands[0] != merge.Instructions[0].Result {
		t.Fatal("return does not consume the merge phi")
	}

	property := Property{Expected: branchproof.ExpectedTerm(), Proof: branchproof.ToggleCertificate()}
	if err := CheckBranchRefinement(fn, mapping.Entry, mapping, property); err != nil {
		t.Fatalf("CheckBranchRefinement: %v", err)
	}
	if err := CheckRefinement(fn, mapping.Entry, mapping, property); err != nil {
		t.Fatalf("CheckRefinement: %v", err)
	}
	if err := CheckSyntheticRefinement(fn, mapping.Entry, mapping, property); err != nil {
		t.Fatalf("CheckSyntheticRefinement: %v", err)
	}
	// Eval is used here only as a four-case oracle for the extracted/Go term;
	// the certificate itself is checked exclusively by tt.CheckProof.
	for _, test := range []struct {
		condition, value, want bool
	}{{false, false, false}, {false, true, true}, {true, false, true}, {true, true, false}} {
		env := tt.Environment{"condition": tt.BoolValue(test.condition), "value": tt.BoolValue(test.value)}
		value, err := tt.Eval(mapping.Root.Term, env)
		if err != nil {
			t.Fatal(err)
		}
		got, ok := value.Bool()
		if !ok || got != test.want {
			t.Errorf("Toggle(%t,%t) TT = %t, want %t", test.condition, test.value, got, test.want)
		}
	}
}
