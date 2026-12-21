package ssaextract_test

import (
	"os"
	"path/filepath"
	"reflect"
	"testing"

	"github.com/DustinEwan/GoTT/internal/ir"
	"github.com/DustinEwan/GoTT/internal/ssaextract"
	"github.com/DustinEwan/GoTT/internal/tt"
)

type nestedProvenanceFixture struct {
	fn       *ir.Function
	want     ssaextract.Entrypoint
	mapping  *ssaextract.Mapping
	property ssaextract.Property
}

func loadNestedProvenanceFixture(t *testing.T) nestedProvenanceFixture {
	t.Helper()
	directory := t.TempDir()
	if err := os.WriteFile(filepath.Join(directory, "go.mod"), []byte("module example.com/nestedprovenance\n\ngo 1.23\n"), 0o600); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	sourcePath := filepath.Join(directory, "choose.go")
	source := `package nestedprovenance

func Choose(flag, value bool) bool {
	if flag {
		return !value
	}
	return false
}
`
	if err := os.WriteFile(sourcePath, []byte(source), 0o600); err != nil {
		t.Fatalf("write source: %v", err)
	}
	fn, err := ssaextract.LoadAndExtract("file="+sourcePath, "Choose")
	if err != nil {
		t.Fatalf("LoadAndExtract(Choose): %v", err)
	}
	var parameters []*ir.Value
	for _, value := range fn.Values {
		if value.Kind == ir.ValueParameter {
			parameters = append(parameters, value)
		}
	}
	if len(parameters) != 2 {
		t.Fatalf("Choose parameter count = %d, want 2", len(parameters))
	}
	bindings := []ssaextract.ParameterBinding{
		{Value: parameters[0].ID, Name: "flag"},
		{Value: parameters[1].ID, Name: "value"},
	}
	mapping, err := ssaextract.Translate(fn, bindings)
	if err != nil {
		t.Fatalf("Translate(Choose): %v", err)
	}
	return nestedProvenanceFixture{
		fn:      fn,
		want:    mapping.Entry,
		mapping: mapping,
		property: ssaextract.Property{
			Expected: mapping.Root.Term,
			Proof:    tt.Proof{Kind: tt.ProofRefl},
		},
	}
}

func loadNestedProvenancePairFixture(t *testing.T) nestedProvenanceFixture {
	t.Helper()
	directory := t.TempDir()
	if err := os.WriteFile(filepath.Join(directory, "go.mod"), []byte("module example.com/nestedprovenance\n\ngo 1.23\n"), 0o600); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	sourcePath := filepath.Join(directory, "pair.go")
	source := `package nestedprovenance

func Pair(flag, value bool) bool {
	left := !flag
	right := !value
	return left && right
}
`
	if err := os.WriteFile(sourcePath, []byte(source), 0o600); err != nil {
		t.Fatalf("write source: %v", err)
	}
	fn, err := ssaextract.LoadAndExtract("file="+sourcePath, "Pair")
	if err != nil {
		t.Fatalf("LoadAndExtract(Pair): %v", err)
	}
	var parameters []*ir.Value
	for _, value := range fn.Values {
		if value.Kind == ir.ValueParameter {
			parameters = append(parameters, value)
		}
	}
	if len(parameters) != 2 {
		t.Fatalf("Pair parameter count = %d, want 2", len(parameters))
	}
	bindings := []ssaextract.ParameterBinding{
		{Value: parameters[0].ID, Name: "flag"},
		{Value: parameters[1].ID, Name: "value"},
	}
	mapping, err := ssaextract.Translate(fn, bindings)
	if err != nil {
		t.Fatalf("Translate(Pair): %v", err)
	}
	return nestedProvenanceFixture{
		fn: fn, want: mapping.Entry, mapping: mapping,
		property: ssaextract.Property{Expected: mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}},
	}
}

func loadNestedProvenanceDeclarationPairFixture(t *testing.T) nestedProvenanceFixture {
	t.Helper()
	directory := t.TempDir()
	if err := os.WriteFile(filepath.Join(directory, "go.mod"), []byte("module example.com/nestedprovenance\n\ngo 1.23\n"), 0o600); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	sourcePath := filepath.Join(directory, "declarations.go")
	source := `package nestedprovenance

func Target(flag bool) bool {
	return flag
}

func Other(flag bool) bool {
	return !flag
}
`
	if err := os.WriteFile(sourcePath, []byte(source), 0o600); err != nil {
		t.Fatalf("write source: %v", err)
	}
	fn, err := ssaextract.LoadAndExtract("file="+sourcePath, "Other")
	if err != nil {
		t.Fatalf("LoadAndExtract(Other): %v", err)
	}
	var parameters []*ir.Value
	for _, value := range fn.Values {
		if value.Kind == ir.ValueParameter {
			parameters = append(parameters, value)
		}
	}
	if len(parameters) != 1 {
		t.Fatalf("Other parameter count = %d, want 1", len(parameters))
	}
	bindings := []ssaextract.ParameterBinding{{Value: parameters[0].ID, Name: "flag"}}
	mapping, err := ssaextract.Translate(fn, bindings)
	if err != nil {
		t.Fatalf("Translate(Other): %v", err)
	}
	return nestedProvenanceFixture{
		fn: fn, want: mapping.Entry, mapping: mapping,
		property: ssaextract.Property{Expected: mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}},
	}
}

func cloneNestedProvenanceFixture(fixture nestedProvenanceFixture) nestedProvenanceFixture {
	return nestedProvenanceFixture{
		fn:       refineCloneFunction(fixture.fn),
		want:     refineCloneEntrypoint(fixture.want),
		mapping:  refineCloneMapping(fixture.mapping),
		property: refineCloneProperty(fixture.property),
	}
}

func retranslateNestedProvenanceFixture(t *testing.T, fixture *nestedProvenanceFixture) {
	t.Helper()
	mapping, err := ssaextract.Translate(fixture.fn, fixture.want.Params)
	if err != nil {
		t.Fatalf("retranslate after nested provenance mutation: %v", err)
	}
	fixture.mapping = mapping
	fixture.want = mapping.Entry
}

func nestedProvenanceTestValue(t *testing.T, fn *ir.Function, kind ir.ValueKind) *ir.Value {
	t.Helper()
	for _, value := range fn.Values {
		if value.Kind == kind {
			return value
		}
	}
	t.Fatalf("no %s value", kind)
	return nil
}

func nestedProvenanceTestInstructions(t *testing.T, fn *ir.Function, op ir.Op) []*ir.Instruction {
	t.Helper()
	var instructions []*ir.Instruction
	for _, block := range fn.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Op == op {
				instructions = append(instructions, instruction)
			}
		}
	}
	if len(instructions) == 0 {
		t.Fatalf("no %s instruction", op)
	}
	return instructions
}

func nestedProvenanceParametersByBinding(t *testing.T, fixture *nestedProvenanceFixture) []*ir.Value {
	t.Helper()
	values := make(map[ir.ValueID]*ir.Value, len(fixture.fn.Values))
	for _, value := range fixture.fn.Values {
		values[value.ID] = value
	}
	if len(fixture.want.Params) != 2 {
		t.Fatalf("Choose binding count = %d, want 2", len(fixture.want.Params))
	}
	parameters := make([]*ir.Value, len(fixture.want.Params))
	for index, binding := range fixture.want.Params {
		value := values[binding.Value]
		if value == nil || value.Kind != ir.ValueParameter {
			t.Fatalf("binding %d does not identify a parameter", index)
		}
		parameters[index] = value
	}
	return parameters
}

func TestRefineSourceBackedNestedProvenanceTerminatorOperandRoles(t *testing.T) {
	checks := []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "generic", check: ssaextract.CheckRefinement},
		{name: "synthetic", check: ssaextract.CheckSyntheticRefinement},
	}
	mutations := []struct {
		name   string
		mutate func(*testing.T, *nestedProvenanceFixture)
	}{
		{name: "non-entry return operand", mutate: func(t *testing.T, fixture *nestedProvenanceFixture) {
			parameters := nestedProvenanceParametersByBinding(t, fixture)
			var returnInstruction *ir.Instruction
			for _, instruction := range nestedProvenanceTestInstructions(t, fixture.fn, ir.OpReturn) {
				if len(instruction.Operands) == 1 && instruction.Operands[0].Kind == ir.ValueInstruction {
					returnInstruction = instruction
					break
				}
			}
			if returnInstruction == nil {
				t.Fatal("Choose has no return of a defined instruction value")
			}
			// Replace return !value with return flag while retaining the
			// original instruction and all of its source positions.
			returnInstruction.Operands[0] = parameters[0]
		}},
		{name: "entry branch condition", mutate: func(t *testing.T, fixture *nestedProvenanceFixture) {
			parameters := nestedProvenanceParametersByBinding(t, fixture)
			if len(fixture.fn.Entry.Instructions) != 1 {
				t.Fatalf("Choose entry instruction count = %d, want 1", len(fixture.fn.Entry.Instructions))
			}
			branch := fixture.fn.Entry.Instructions[0]
			if branch.Op != ir.OpBranch || len(branch.Operands) != 1 {
				t.Fatalf("Choose entry terminator = %s with %d operands, want one branch condition", branch.Op, len(branch.Operands))
			}
			// Change if flag to if value without changing the CFG or source.
			branch.Operands[0] = parameters[1]
		}},
	}
	for _, mutation := range mutations {
		for _, api := range checks {
			t.Run(mutation.name+"/"+api.name, func(t *testing.T) {
				fixture := loadNestedProvenanceFixture(t)
				mutation.mutate(t, &fixture)
				retranslateNestedProvenanceFixture(t, &fixture)
				fixture.property = ssaextract.Property{Expected: fixture.mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
				err := api.check(fixture.fn, fixture.want, fixture.mapping, fixture.property)
				refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
			})
		}
	}
}

func TestRefineSourceBackedNestedProvenanceRejectsCrossDeclarationRelabeling(t *testing.T) {
	fixture := loadNestedProvenanceDeclarationPairFixture(t)
	checks := []struct {
		name   string
		check  func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
		direct bool
	}{
		{name: "direct Allow", check: ssaextract.CheckAllowRefinement, direct: true},
		{name: "direct FSM", check: ssaextract.CheckFSMRefinement, direct: true},
		{name: "direct Branch", check: ssaextract.CheckBranchRefinement, direct: true},
		{name: "generic", check: ssaextract.CheckRefinement},
		{name: "synthetic", check: ssaextract.CheckSyntheticRefinement},
	}
	for _, api := range checks {
		t.Run("exact source/"+api.name, func(t *testing.T) {
			err := api.check(fixture.fn, fixture.want, fixture.mapping, fixture.property)
			if api.direct {
				refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
				return
			}
			if err != nil {
				t.Fatalf("exact Other extraction rejected: %v", err)
			}
		})
		t.Run("cross declaration/"+api.name, func(t *testing.T) {
			cloned := cloneNestedProvenanceFixture(fixture)
			// Other returns !flag while Target returns flag. Move every claimed
			// identity to Target without changing any source hash or position.
			// The self-root property therefore describes Other, while every
			// claimed identity says Target.
			cloned.fn.Name = "Target"
			cloned.fn.ID = cloned.fn.PackagePath + ".Target"
			cloned.want.Name = "Target"
			cloned.want.ID = cloned.fn.ID
			cloned.mapping.Entry.Name = "Target"
			cloned.mapping.Entry.ID = cloned.fn.ID
			err := api.check(cloned.fn, cloned.want, cloned.mapping, cloned.property)
			refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
		})
	}
}

func TestRefineSourceBackedNestedProvenanceRejectsForgedPackageIdentity(t *testing.T) {
	fixture := loadNestedProvenanceDeclarationPairFixture(t)
	for _, api := range []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "generic", check: ssaextract.CheckRefinement},
		{name: "synthetic", check: ssaextract.CheckSyntheticRefinement},
	} {
		t.Run(api.name, func(t *testing.T) {
			cloned := cloneNestedProvenanceFixture(fixture)
			// Keep the IDs unchanged: package identity must be checked against
			// fresh extraction independently of the other identity fields.
			cloned.fn.PackagePath = "example.com/forged"
			cloned.want.PackagePath = "example.com/forged"
			cloned.mapping.Entry.PackagePath = "example.com/forged"
			err := api.check(cloned.fn, cloned.want, cloned.mapping, cloned.property)
			refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
		})
	}
}

func TestRefineSourceBackedNestedProvenanceRejectsFreshFunctionIdentityMismatch(t *testing.T) {
	fixture := loadNestedProvenanceDeclarationPairFixture(t)
	mutations := []struct {
		name   string
		mutate func(*nestedProvenanceFixture)
	}{
		{name: "function ID", mutate: func(cloned *nestedProvenanceFixture) {
			cloned.fn.ID = cloned.fn.PackagePath + ".Forged"
			cloned.want.ID = cloned.fn.ID
			cloned.mapping.Entry.ID = cloned.fn.ID
		}},
		{name: "signature", mutate: func(cloned *nestedProvenanceFixture) {
			cloned.fn.Signature.Params[0] = ir.TypeInt
			cloned.want.Signature.Params[0] = ir.TypeInt
			cloned.mapping.Entry.Signature.Params[0] = ir.TypeInt
		}},
	}
	for _, mutation := range mutations {
		for _, api := range []struct {
			name  string
			check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
		}{
			{name: "generic", check: ssaextract.CheckRefinement},
			{name: "synthetic", check: ssaextract.CheckSyntheticRefinement},
		} {
			t.Run(mutation.name+"/"+api.name, func(t *testing.T) {
				cloned := cloneNestedProvenanceFixture(fixture)
				mutation.mutate(&cloned)
				err := api.check(cloned.fn, cloned.want, cloned.mapping, cloned.property)
				refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
			})
		}
	}
}

func TestRefineSourceBackedNestedProvenanceNonProduction(t *testing.T) {
	fixture := loadNestedProvenanceFixture(t)
	for _, api := range []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "generic", check: ssaextract.CheckRefinement},
		{name: "synthetic", check: ssaextract.CheckSyntheticRefinement},
	} {
		t.Run("exact source/"+api.name, func(t *testing.T) {
			if err := api.check(fixture.fn, fixture.want, fixture.mapping, fixture.property); err != nil {
				t.Fatalf("exact extractor provenance rejected: %v", err)
			}
		})
	}

	tests := []struct {
		name   string
		mutate func(*testing.T, *ir.Function)
	}{
		{name: "parameter erased", mutate: func(t *testing.T, fn *ir.Function) {
			nestedProvenanceTestValue(t, fn, ir.ValueParameter).Source = ir.SourcePos{}
		}},
		{name: "parameter altered to declaration", mutate: func(t *testing.T, fn *ir.Function) {
			nestedProvenanceTestValue(t, fn, ir.ValueParameter).Source = fn.Position
		}},
		{name: "nonparameter value erased", mutate: func(t *testing.T, fn *ir.Function) {
			nestedProvenanceTestValue(t, fn, ir.ValueInstruction).Source = ir.SourcePos{}
		}},
		{name: "nonparameter value and instruction erased", mutate: func(t *testing.T, fn *ir.Function) {
			instruction := nestedProvenanceTestInstructions(t, fn, ir.OpNot)[0]
			instruction.Source = ir.SourcePos{}
			instruction.Result.Source = ir.SourcePos{}
		}},
		{name: "nonparameter value altered to parameter", mutate: func(t *testing.T, fn *ir.Function) {
			parameters := 0
			var parameter *ir.Value
			for _, value := range fn.Values {
				if value.Kind == ir.ValueParameter {
					parameters++
					if parameters == 2 {
						parameter = value
					}
				}
			}
			if parameter == nil {
				t.Fatal("second parameter not found")
			}
			nestedProvenanceTestValue(t, fn, ir.ValueInstruction).Source = parameter.Source
		}},
		{name: "legitimate constant zero replaced", mutate: func(t *testing.T, fn *ir.Function) {
			nestedProvenanceTestValue(t, fn, ir.ValueConstant).Source = fn.Position
		}},
		{name: "entry instruction position added", mutate: func(t *testing.T, fn *ir.Function) {
			fn.Entry.Instructions[0].Source = fn.Position
		}},
		{name: "nonentry instruction erased", mutate: func(t *testing.T, fn *ir.Function) {
			nestedProvenanceTestInstructions(t, fn, ir.OpReturn)[0].Source = ir.SourcePos{}
		}},
		{name: "nonentry instruction altered to other return", mutate: func(t *testing.T, fn *ir.Function) {
			returns := nestedProvenanceTestInstructions(t, fn, ir.OpReturn)
			if len(returns) != 2 {
				t.Fatalf("return count = %d, want 2", len(returns))
			}
			returns[0].Source = returns[1].Source
		}},
		{name: "swapped return instruction positions", mutate: func(t *testing.T, fn *ir.Function) {
			returns := nestedProvenanceTestInstructions(t, fn, ir.OpReturn)
			if len(returns) != 2 {
				t.Fatalf("return count = %d, want 2", len(returns))
			}
			returns[0].Source, returns[1].Source = returns[1].Source, returns[0].Source
		}},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			for _, api := range []struct {
				name  string
				check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
			}{
				{name: "generic", check: ssaextract.CheckRefinement},
				{name: "synthetic", check: ssaextract.CheckSyntheticRefinement},
			} {
				t.Run(api.name, func(t *testing.T) {
					cloned := cloneNestedProvenanceFixture(fixture)
					test.mutate(t, cloned.fn)
					retranslateNestedProvenanceFixture(t, &cloned)
					err := api.check(cloned.fn, cloned.want, cloned.mapping, cloned.property)
					refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
				})
			}
		})
	}
}

func TestRefineSourceBackedNestedProvenanceIgnoresIDsAndNonSemanticStorageOrder(t *testing.T) {
	for _, api := range []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "generic", check: ssaextract.CheckRefinement},
		{name: "synthetic", check: ssaextract.CheckSyntheticRefinement},
	} {
		t.Run(api.name, func(t *testing.T) {
			fixture := loadNestedProvenanceFixture(t)
			cloned := cloneNestedProvenanceFixture(fixture)
			valuesByID := make(map[ir.ValueID]*ir.Value, len(cloned.fn.Values))
			for _, value := range cloned.fn.Values {
				valuesByID[value.ID] = value
			}
			originalBindings := append([]ssaextract.ParameterBinding(nil), cloned.want.Params...)
			// Value and block IDs are caller-controlled structural labels
			// rather than source provenance identities.
			for _, value := range cloned.fn.Values {
				value.ID = ir.ValueID("structurally-renamed-" + string(value.ID))
			}
			for _, block := range cloned.fn.Blocks {
				block.ID = ir.BlockID("structurally-renamed-" + string(block.ID))
			}
			// Reverse only non-parameter storage slots. Parameter signature
			// order and its binding contract remain unchanged.
			var slots []int
			for index, value := range cloned.fn.Values {
				if value.Kind != ir.ValueParameter {
					slots = append(slots, index)
				}
			}
			for left, right := 0, len(slots)-1; left < right; left, right = left+1, right-1 {
				cloned.fn.Values[slots[left]], cloned.fn.Values[slots[right]] = cloned.fn.Values[slots[right]], cloned.fn.Values[slots[left]]
			}
			for left, right := 0, len(cloned.fn.Blocks)-1; left < right; left, right = left+1, right-1 {
				cloned.fn.Blocks[left], cloned.fn.Blocks[right] = cloned.fn.Blocks[right], cloned.fn.Blocks[left]
			}
			for index, binding := range originalBindings {
				cloned.want.Params[index].Value = valuesByID[binding.Value].ID
			}
			if err := ir.ValidateFunction(cloned.fn); err != nil {
				t.Fatalf("structurally reordered function is invalid: %v", err)
			}
			retranslateNestedProvenanceFixture(t, &cloned)
			cloned.property = ssaextract.Property{Expected: cloned.mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
			if err := api.check(cloned.fn, cloned.want, cloned.mapping, cloned.property); err != nil {
				t.Fatalf("ID/non-semantic-storage-order-independent exact provenance rejected: %v", err)
			}
		})
	}
}

func TestRefineSourceBackedNestedProvenanceParameterOrderRemainsPinned(t *testing.T) {
	for _, api := range []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "generic", check: ssaextract.CheckRefinement},
		{name: "synthetic", check: ssaextract.CheckSyntheticRefinement},
	} {
		t.Run(api.name, func(t *testing.T) {
			fixture := loadNestedProvenanceFixture(t)
			cloned := cloneNestedProvenanceFixture(fixture)
			valuesByID := make(map[ir.ValueID]*ir.Value, len(cloned.fn.Values))
			var parameterSlots []int
			for index, value := range cloned.fn.Values {
				valuesByID[value.ID] = value
				if value.Kind == ir.ValueParameter {
					parameterSlots = append(parameterSlots, index)
				}
			}
			if len(parameterSlots) != 2 {
				t.Fatalf("Choose parameter count = %d, want 2", len(parameterSlots))
			}
			originalBindings := append([]ssaextract.ParameterBinding(nil), cloned.want.Params...)
			cloned.fn.Values[parameterSlots[0]], cloned.fn.Values[parameterSlots[1]] = cloned.fn.Values[parameterSlots[1]], cloned.fn.Values[parameterSlots[0]]
			for index := range cloned.want.Params {
				original := originalBindings[len(originalBindings)-1-index]
				cloned.want.Params[index].Value = valuesByID[original.Value].ID
			}
			if err := ir.ValidateFunction(cloned.fn); err != nil {
				t.Fatalf("parameter-reordered function is invalid: %v", err)
			}
			retranslateNestedProvenanceFixture(t, &cloned)
			cloned.property = ssaextract.Property{Expected: cloned.mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
			err := api.check(cloned.fn, cloned.want, cloned.mapping, cloned.property)
			refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
		})
	}
}

func TestRefineSourceBackedNestedProvenanceValuePermutationAndInstructionReorder(t *testing.T) {
	checks := []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "generic", check: ssaextract.CheckRefinement},
		{name: "synthetic", check: ssaextract.CheckSyntheticRefinement},
	}
	for _, api := range checks {
		t.Run("exact source/"+api.name, func(t *testing.T) {
			fixture := loadNestedProvenancePairFixture(t)
			if err := api.check(fixture.fn, fixture.want, fixture.mapping, fixture.property); err != nil {
				t.Fatalf("exact Pair provenance rejected: %v", err)
			}
		})
		t.Run("swapped value positions/"+api.name, func(t *testing.T) {
			fixture := loadNestedProvenancePairFixture(t)
			first, second := nestedProvenancePairNots(t, fixture.fn)
			first.Result.Source, second.Result.Source = second.Result.Source, first.Result.Source
			first.Source, second.Source = second.Source, first.Source
			retranslateNestedProvenanceFixture(t, &fixture)
			fixture.property = ssaextract.Property{Expected: fixture.mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
			err := api.check(fixture.fn, fixture.want, fixture.mapping, fixture.property)
			refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
		})
		t.Run("instruction storage reorder/"+api.name, func(t *testing.T) {
			fixture := loadNestedProvenancePairFixture(t)
			first, second := nestedProvenancePairNots(t, fixture.fn)
			reordered := false
			for _, block := range fixture.fn.Blocks {
				firstIndex, secondIndex := -1, -1
				for index, instruction := range block.Instructions {
					if instruction == first {
						firstIndex = index
					}
					if instruction == second {
						secondIndex = index
					}
				}
				if firstIndex >= 0 && secondIndex >= 0 {
					block.Instructions[firstIndex], block.Instructions[secondIndex] = block.Instructions[secondIndex], block.Instructions[firstIndex]
					reordered = true
				}
			}
			if !reordered {
				t.Fatal("Pair Not instructions do not share a block")
			}
			retranslateNestedProvenanceFixture(t, &fixture)
			fixture.property = ssaextract.Property{Expected: fixture.mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
			if err := api.check(fixture.fn, fixture.want, fixture.mapping, fixture.property); err != nil {
				t.Fatalf("instruction storage reorder rejected: %v", err)
			}
		})
	}
}

func nestedProvenancePairNots(t *testing.T, fn *ir.Function) (*ir.Instruction, *ir.Instruction) {
	t.Helper()
	var nots []*ir.Instruction
	for _, block := range fn.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Op == ir.OpNot {
				nots = append(nots, instruction)
			}
		}
	}
	if len(nots) != 2 || nots[0].Result == nil || nots[1].Result == nil {
		t.Fatalf("Pair Not instructions = %d, want two defined instructions", len(nots))
	}
	return nots[0], nots[1]
}

func TestRefineSourceBackedNestedProvenanceRejectsCoordinatedParameterSubstitution(t *testing.T) {
	checks := []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "generic", check: ssaextract.CheckRefinement},
		{name: "synthetic", check: ssaextract.CheckSyntheticRefinement},
	}
	for _, api := range checks {
		t.Run(api.name, func(t *testing.T) {
			fixture := loadNestedProvenanceFixture(t)
			originalRoot := fixture.mapping.Root.Term
			environment := tt.Environment{"flag": tt.BoolValue(true), "value": tt.BoolValue(false)}
			originalValue, err := tt.Eval(originalRoot, environment)
			if err != nil {
				t.Fatalf("evaluate original self-root: %v", err)
			}
			originalBool, ok := originalValue.Bool()
			if !ok || !originalBool {
				t.Fatalf("original self-root evaluated to %v, want true", originalValue)
			}

			var parameters []*ir.Value
			var parameterSlots []int
			for index, value := range fixture.fn.Values {
				if value.Kind == ir.ValueParameter {
					parameters = append(parameters, value)
					parameterSlots = append(parameterSlots, index)
				}
			}
			if len(parameters) != 2 {
				t.Fatalf("Choose parameter count = %d, want 2", len(parameters))
			}
			first, second := parameters[0], parameters[1]

			// Coordinate all four representations of the parameter identities:
			// declaration positions, signature/storage slots, bindings, and uses.
			// The resulting certificate is a self-proof of a different function.
			first.Source, second.Source = second.Source, first.Source
			fixture.fn.Values[parameterSlots[0]], fixture.fn.Values[parameterSlots[1]] = fixture.fn.Values[parameterSlots[1]], fixture.fn.Values[parameterSlots[0]]
			for _, block := range fixture.fn.Blocks {
				for _, instruction := range block.Instructions {
					for index, operand := range instruction.Operands {
						switch operand {
						case first:
							instruction.Operands[index] = second
						case second:
							instruction.Operands[index] = first
						}
					}
				}
			}
			fixture.want.Params = []ssaextract.ParameterBinding{
				{Value: second.ID, Name: "value"},
				{Value: first.ID, Name: "flag"},
			}
			if err := ir.ValidateFunction(fixture.fn); err != nil {
				t.Fatalf("coordinated parameter substitution is invalid IR: %v", err)
			}
			retranslateNestedProvenanceFixture(t, &fixture)
			changedRoot := fixture.mapping.Root.Term
			if reflect.DeepEqual(changedRoot, originalRoot) {
				t.Fatal("coordinated substitution did not change the self-root property")
			}
			changedValue, err := tt.Eval(changedRoot, environment)
			if err != nil {
				t.Fatalf("evaluate changed self-root: %v", err)
			}
			changedBool, ok := changedValue.Bool()
			if !ok || changedBool {
				t.Fatalf("changed self-root evaluated to %v, want false", changedValue)
			}
			fixture.property = ssaextract.Property{Expected: changedRoot, Proof: tt.Proof{Kind: tt.ProofRefl}}

			err = api.check(fixture.fn, fixture.want, fixture.mapping, fixture.property)
			refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
		})
	}
}

func TestRefineSourceBackedNestedProvenanceDuplicateInstructions(t *testing.T) {
	checks := []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "generic", check: ssaextract.CheckRefinement},
		{name: "synthetic", check: ssaextract.CheckSyntheticRefinement},
	}
	tests := []struct {
		name    string
		mutate  func(*testing.T, *ir.Function)
		wantErr bool
	}{
		{name: "exact source"},
		{name: "instruction storage reorder", mutate: func(t *testing.T, fn *ir.Function) {
			first, second := nestedProvenanceDupEqNots(t, fn)
			reordered := false
			for _, block := range fn.Blocks {
				firstIndex, secondIndex := -1, -1
				for index, instruction := range block.Instructions {
					if instruction == first {
						firstIndex = index
					}
					if instruction == second {
						secondIndex = index
					}
				}
				if firstIndex >= 0 && secondIndex >= 0 {
					block.Instructions[firstIndex], block.Instructions[secondIndex] = block.Instructions[secondIndex], block.Instructions[firstIndex]
					reordered = true
				}
			}
			if !reordered {
				t.Fatal("DupEq Not instructions do not share a block")
			}
		}},
		{name: "coordinated provenance swap", wantErr: true, mutate: func(t *testing.T, fn *ir.Function) {
			first, second := nestedProvenanceDupEqNots(t, fn)
			first.Result.Source, second.Result.Source = second.Result.Source, first.Result.Source
			first.Source, second.Source = second.Source, first.Source
		}},
		{name: "erased position leaves no valid bijection", wantErr: true, mutate: func(t *testing.T, fn *ir.Function) {
			first, _ := nestedProvenanceDupEqNots(t, fn)
			first.Source = ir.SourcePos{}
			first.Result.Source = ir.SourcePos{}
		}},
	}
	for _, api := range checks {
		for _, test := range tests {
			t.Run(test.name+"/"+api.name, func(t *testing.T) {
				fixture := loadNestedProvenanceDupEqFixture(t)
				if test.mutate != nil {
					test.mutate(t, fixture.fn)
				}
				if err := ir.ValidateFunction(fixture.fn); err != nil {
					t.Fatalf("mutated DupEq function is invalid: %v", err)
				}
				retranslateNestedProvenanceFixture(t, &fixture)
				fixture.property = ssaextract.Property{Expected: fixture.mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
				err := api.check(fixture.fn, fixture.want, fixture.mapping, fixture.property)
				if test.wantErr {
					refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
				} else if err != nil {
					t.Fatalf("valid source-consistent bijection rejected: %v", err)
				}
			})
		}
	}
}

func loadNestedProvenanceDupEqFixture(t *testing.T) nestedProvenanceFixture {
	t.Helper()
	directory := t.TempDir()
	if err := os.WriteFile(filepath.Join(directory, "go.mod"), []byte("module example.com/nestedprovenancedup\n\ngo 1.23\n"), 0o600); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	sourcePath := filepath.Join(directory, "dup.go")
	source := `package nestedprovenancedup

func DupEq(flag bool) bool {
	a := !flag
	b := !flag
	return a == b
}
`
	if err := os.WriteFile(sourcePath, []byte(source), 0o600); err != nil {
		t.Fatalf("write source: %v", err)
	}
	fn, err := ssaextract.LoadAndExtract("file="+sourcePath, "DupEq")
	if err != nil {
		t.Fatalf("LoadAndExtract(DupEq): %v", err)
	}
	var parameters []*ir.Value
	for _, value := range fn.Values {
		if value.Kind == ir.ValueParameter {
			parameters = append(parameters, value)
		}
	}
	if len(parameters) != 1 {
		t.Fatalf("DupEq parameter count = %d, want 1", len(parameters))
	}
	bindings := []ssaextract.ParameterBinding{{Value: parameters[0].ID, Name: "flag"}}
	mapping, err := ssaextract.Translate(fn, bindings)
	if err != nil {
		t.Fatalf("Translate(DupEq): %v", err)
	}
	return nestedProvenanceFixture{
		fn: fn, want: mapping.Entry, mapping: mapping,
		property: ssaextract.Property{Expected: mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}},
	}
}

func nestedProvenanceDupEqNots(t *testing.T, fn *ir.Function) (*ir.Instruction, *ir.Instruction) {
	t.Helper()
	var nots []*ir.Instruction
	for _, block := range fn.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Op == ir.OpNot {
				nots = append(nots, instruction)
			}
		}
	}
	if len(nots) != 2 || nots[0].Result == nil || nots[1].Result == nil {
		t.Fatalf("DupEq Not instructions = %d, want two defined instructions", len(nots))
	}
	return nots[0], nots[1]
}

func TestRefineProductionGuardNestedProvenanceAcrossAPIs(t *testing.T) {
	fixture := refineLoadGuardFixture(t)
	checks := []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "allow", check: ssaextract.CheckAllowRefinement},
		{name: "generic", check: ssaextract.CheckRefinement},
		{name: "synthetic", check: ssaextract.CheckSyntheticRefinement},
	}
	for _, api := range checks {
		t.Run("exact source/"+api.name, func(t *testing.T) {
			if err := api.check(fixture.fn, fixture.want, fixture.mapping, fixture.property); err != nil {
				t.Fatalf("exact extractor provenance rejected: %v", err)
			}
		})
	}

	tests := []struct {
		name   string
		mutate func(*testing.T, *ir.Function)
	}{
		{name: "nonparameter constant position altered", mutate: func(t *testing.T, fn *ir.Function) {
			nestedProvenanceTestValue(t, fn, ir.ValueConstant).Source = fn.Position
		}},
		{name: "entry branch position altered", mutate: func(t *testing.T, fn *ir.Function) {
			fn.Entry.Instructions[0].Source = fn.Position
		}},
		{name: "nonentry return erased", mutate: func(t *testing.T, fn *ir.Function) {
			nestedProvenanceTestInstructions(t, fn, ir.OpReturn)[0].Source = ir.SourcePos{}
		}},
		{name: "nonentry return altered", mutate: func(t *testing.T, fn *ir.Function) {
			returns := nestedProvenanceTestInstructions(t, fn, ir.OpReturn)
			if len(returns) != 2 {
				t.Fatalf("return count = %d, want 2", len(returns))
			}
			returns[0].Source = returns[1].Source
		}},
		{name: "swapped return instruction positions", mutate: func(t *testing.T, fn *ir.Function) {
			returns := nestedProvenanceTestInstructions(t, fn, ir.OpReturn)
			if len(returns) != 2 {
				t.Fatalf("return count = %d, want 2", len(returns))
			}
			returns[0].Source, returns[1].Source = returns[1].Source, returns[0].Source
		}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			for _, api := range checks {
				t.Run(api.name, func(t *testing.T) {
					cloned := refineLoadGuardFixture(t)
					test.mutate(t, cloned.fn)
					mapping, err := ssaextract.Translate(cloned.fn, cloned.want.Params)
					if err != nil {
						t.Fatalf("retranslate after nested provenance mutation: %v", err)
					}
					cloned.mapping = mapping
					cloned.want = mapping.Entry
					err = api.check(cloned.fn, cloned.want, cloned.mapping, cloned.property)
					refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
				})
			}
		})
	}
}

func TestRefineProductionSharedNestedProvenance(t *testing.T) {
	type definedValue struct {
		value       *ir.Value
		instruction *ir.Instruction
	}
	mutations := []struct {
		name    string
		applies func(string) bool
		mutate  func(*testing.T, *refineProductionRegression)
	}{
		{name: "nonparameter value erased", applies: func(string) bool { return true }, mutate: func(t *testing.T, cloned *refineProductionRegression) {
			var value *ir.Value
			for _, candidate := range cloned.fn.Values {
				if (candidate.Kind == ir.ValueInstruction || candidate.Kind == ir.ValuePhi) && candidate.Source != (ir.SourcePos{}) {
					value = candidate
					break
				}
			}
			if value == nil {
				t.Fatal("no source-backed nonparameter value")
			}
			value.Source = ir.SourcePos{}
		}},
		{name: "swapped nonparameter value and instruction positions", applies: func(name string) bool { return name == "Toggle" }, mutate: func(t *testing.T, cloned *refineProductionRegression) {
			var defined []definedValue
			for _, block := range cloned.fn.Blocks {
				for _, instruction := range block.Instructions {
					result := instruction.Result
					if result == nil || (result.Kind != ir.ValueInstruction && result.Kind != ir.ValuePhi) ||
						result.Source == (ir.SourcePos{}) || instruction.Source == (ir.SourcePos{}) {
						continue
					}
					defined = append(defined, definedValue{value: result, instruction: instruction})
				}
			}
			for left := 0; left < len(defined); left++ {
				for right := left + 1; right < len(defined); right++ {
					first, second := defined[left], defined[right]
					if first.value.Source == first.instruction.Source && second.value.Source == second.instruction.Source &&
						first.value.Source != second.value.Source {
						first.value.Source, second.value.Source = second.value.Source, first.value.Source
						first.instruction.Source, second.instruction.Source = second.instruction.Source, first.instruction.Source
						return
					}
				}
			}
			t.Fatal("no pair of source-backed defined values with distinct positions")
		}},
	}
	for _, base := range refineProductionRegressionFixtures(t) {
		if base.direct == nil || (base.fn.Name != "Step" && base.fn.Name != "Toggle") {
			continue
		}
		checks := []struct {
			name  string
			check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
		}{
			{name: "direct", check: base.direct},
			{name: "generic", check: ssaextract.CheckRefinement},
			{name: "synthetic", check: ssaextract.CheckSyntheticRefinement},
		}
		for _, mutation := range mutations {
			if !mutation.applies(base.fn.Name) {
				continue
			}
			for _, api := range checks {
				t.Run(base.fn.Name+"/"+mutation.name+"/"+api.name, func(t *testing.T) {
					cloned := refineFreshProductionRegression(base)
					mutation.mutate(t, &cloned)
					mapping, err := ssaextract.Translate(cloned.fn, cloned.bindings)
					if err != nil {
						t.Fatalf("retranslate after nested provenance mutation: %v", err)
					}
					cloned.mapping = mapping
					cloned.want = mapping.Entry
					err = api.check(cloned.fn, cloned.want, cloned.mapping, cloned.independent)
					refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
				})
			}
		}
	}
}
