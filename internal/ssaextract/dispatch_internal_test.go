package ssaextract

import (
	"errors"
	"os"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/internal/ir"
	"github.com/DustinEwan/GoTT/internal/tt"
)

func dispatchInternalFunction() (*ir.Function, []ParameterBinding) {
	left := &ir.Value{ID: "dispatch-left", Type: ir.TypeBool, Kind: ir.ValueParameter}
	right := &ir.Value{ID: "dispatch-right", Type: ir.TypeBool, Kind: ir.ValueParameter}
	result := &ir.Value{ID: "dispatch-result", Type: ir.TypeBool, Kind: ir.ValueInstruction}
	operation := &ir.Instruction{Op: ir.OpAnd, Result: result, Operands: []*ir.Value{left, right}}
	returnInstruction := &ir.Instruction{Op: ir.OpReturn, Operands: []*ir.Value{result}}
	entry := &ir.Block{ID: "dispatch-entry", Instructions: []*ir.Instruction{operation, returnInstruction}}
	fn := &ir.Function{
		ID:          "example.com/dispatch.Simple",
		PackagePath: "example.com/dispatch",
		Name:        "Simple",
		Signature: ir.Signature{
			Params:  []ir.Type{ir.TypeBool, ir.TypeBool},
			Results: []ir.Type{ir.TypeBool},
		},
		Entry:  entry,
		Blocks: []*ir.Block{entry},
		Values: []*ir.Value{left, right, result},
	}
	bindings := []ParameterBinding{
		{Value: left.ID, Name: "left"},
		{Value: right.ID, Name: "right"},
	}
	return fn, bindings
}

func dispatchInternalFixture(t *testing.T, sourcePath string) (*ir.Function, Entrypoint, *Mapping, Property) {
	t.Helper()
	fn, bindings := dispatchInternalFunction()
	if sourcePath != "" {
		source, err := ir.HashFile(sourcePath)
		if err != nil {
			t.Fatalf("HashFile(%q): %v", sourcePath, err)
		}
		fn.Source = source
		fn.Position = ir.SourcePos{File: sourcePath, Line: 1, Column: 1}
	}
	mapping, err := Translate(fn, bindings)
	if err != nil {
		t.Fatalf("Translate: %v", err)
	}
	property := Property{Expected: mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
	return fn, mapping.Entry, mapping, property
}

func TestDispatchResolverErrorsFailClosed(t *testing.T) {
	fsmPath, err := resolveFSMSource()
	if err != nil {
		t.Fatalf("resolveFSMSource: %v", err)
	}
	guardPath, err := resolveGuardSource()
	if err != nil {
		t.Fatalf("resolveGuardSource: %v", err)
	}
	branchPath, err := resolveBranchSource()
	if err != nil {
		t.Fatalf("resolveBranchSource: %v", err)
	}

	tests := []struct {
		name         string
		sourcePath   string
		packagePath  string
		functionName string
		functionID   string
		pinned       func(*ir.Function, Entrypoint, *Mapping, Property, refinementSourceResolver) error
	}{
		{name: "FSM", sourcePath: fsmPath, packagePath: fsmPackagePath, functionName: "Step", functionID: fsmFunctionID, pinned: checkFSMRefinementWithResolver},
		{name: "Guard", sourcePath: guardPath, packagePath: guardPackagePath, functionName: "Allow", functionID: guardFunctionID, pinned: checkGuardRefinementWithResolver},
		{name: "Branch", sourcePath: branchPath, packagePath: branchPackagePath, functionName: "Toggle", functionID: branchFunctionID, pinned: checkBranchRefinementWithResolver},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fn, want, mapping, property := dispatchInternalFixture(t, test.sourcePath)
			failing := func() (string, error) {
				return "", errors.New("forced " + test.name + " resolver failure")
			}
			fsmResolver := refinementSourceResolver(resolveFSMSource)
			guardResolver := refinementSourceResolver(resolveGuardSource)
			branchResolver := refinementSourceResolver(resolveBranchSource)
			switch test.name {
			case "FSM":
				fsmResolver = failing
			case "Guard":
				guardResolver = failing
			case "Branch":
				branchResolver = failing
			}

			for _, allowSynthetic := range []bool{false, true} {
				err := checkRefinementWithResolvers(fn, want, mapping, property, allowSynthetic, fsmResolver, guardResolver, branchResolver)
				if !errors.Is(err, ErrIdentity) {
					t.Errorf("allowSynthetic=%v error = %v, want ErrIdentity", allowSynthetic, err)
				}
			}
			err = test.pinned(fn, want, mapping, property, failing)
			if !errors.Is(err, ErrIdentity) {
				t.Errorf("pinned error = %v, want ErrIdentity", err)
			}

			// Production identities must select the same pinned path before any
			// generic fallback; the exported pinned APIs delegate to these
			// resolver-injected implementations with their real resolvers.
			fn.PackagePath, fn.Name, fn.ID = test.packagePath, test.functionName, test.functionID
			want.PackagePath, want.Name, want.ID = test.packagePath, test.functionName, test.functionID
			mapping.Entry.PackagePath, mapping.Entry.Name, mapping.Entry.ID = test.packagePath, test.functionName, test.functionID
			for _, allowSynthetic := range []bool{false, true} {
				err := checkRefinementWithResolvers(fn, want, mapping, property, allowSynthetic, fsmResolver, guardResolver, branchResolver)
				if !errors.Is(err, ErrIdentity) {
					t.Errorf("production identity allowSynthetic=%v error = %v, want ErrIdentity", allowSynthetic, err)
				}
			}
		})
	}
}

func TestDispatchBranchPartialIdentityFailsClosed(t *testing.T) {
	components := []string{"package_path", "name", "function_ID"}
	representations := []string{"function", "want", "mapping_entrypoint"}
	for _, component := range components {
		for _, representation := range representations {
			t.Run(component+"/"+representation, func(t *testing.T) {
				fn, want, mapping, property := dispatchInternalFixture(t, "")
				branchCalls := 0
				branchResolver := func() (string, error) {
					branchCalls++
					return "", errors.New("forced branch resolver failure")
				}
				unexpected := func() (string, error) {
					t.Fatal("FSM or Guard resolver called for metadata-free branch identity")
					return "", nil
				}
				switch representation {
				case "function":
					switch component {
					case "package_path":
						fn.PackagePath = branchPackagePath
					case "name":
						fn.Name = "Toggle"
					case "function_ID":
						fn.ID = branchFunctionID
					}
				case "want":
					switch component {
					case "package_path":
						want.PackagePath = branchPackagePath
					case "name":
						want.Name = "Toggle"
					case "function_ID":
						want.ID = branchFunctionID
					}
				case "mapping_entrypoint":
					switch component {
					case "package_path":
						mapping.Entry.PackagePath = branchPackagePath
					case "name":
						mapping.Entry.Name = "Toggle"
					case "function_ID":
						mapping.Entry.ID = branchFunctionID
					}
				}
				err := checkRefinementWithResolvers(fn, want, mapping, property, true, unexpected, unexpected, branchResolver)
				if !errors.Is(err, ErrIdentity) {
					t.Fatalf("error = %v, want ErrIdentity", err)
				}
				if branchCalls != 1 {
					t.Fatalf("branch resolver calls = %d, want 1", branchCalls)
				}
			})
		}
	}
}

func TestDispatchBranchDeletedWorkingDirectoryFailsClosed(t *testing.T) {
	branchPath, err := resolveBranchSource()
	if err != nil {
		t.Fatal(err)
	}
	fn, want, mapping, _ := dispatchInternalFixture(t, branchPath)
	oldWorkingDirectory, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	temporaryDirectory := t.TempDir()
	if err := os.Chdir(temporaryDirectory); err != nil {
		t.Fatal(err)
	}
	defer func() {
		if err := os.Chdir(oldWorkingDirectory); err != nil {
			t.Errorf("restore working directory: %v", err)
		}
	}()
	if err := os.Remove(temporaryDirectory); err != nil {
		t.Fatal(err)
	}
	relativeBranchPath := "examples/branch/branch.go"
	fn.Source.Path = relativeBranchPath
	fn.Position.File = relativeBranchPath
	want.Source.Path = relativeBranchPath
	want.Position.File = relativeBranchPath
	mapping.Entry.Source.Path = relativeBranchPath
	mapping.Entry.Position.File = relativeBranchPath
	_, err = shouldCheckBranchRefinementWithResolver(fn, want, mapping, true, func() (string, error) {
		return branchPath, nil
	})
	if !errors.Is(err, ErrIdentity) {
		t.Fatalf("deleted-cwd error = %v, want ErrIdentity", err)
	}
}

func TestDispatchErasedProductionShapesRequirePinned(t *testing.T) {
	shapes := []struct {
		name         string
		packagePath  string
		functionName string
		resolve      refinementSourceResolver
	}{
		{name: "FSM", packagePath: fsmPackagePath, functionName: "Step", resolve: resolveFSMSource},
		{name: "Branch", packagePath: branchPackagePath, functionName: "Toggle", resolve: resolveBranchSource},
		{name: "Guard", packagePath: guardPackagePath, functionName: "Allow", resolve: resolveGuardSource},
	}
	for _, shape := range shapes {
		for _, mode := range []string{"resolver_error", "successful_resolver"} {
			t.Run(shape.name+"/"+mode, func(t *testing.T) {
				fn, want, mapping, property := dispatchErasedShapeFixture(t, shape.packagePath, shape.functionName)
				resolve := shape.resolve
				if mode == "resolver_error" {
					resolve = func() (string, error) {
						return "", errors.New("forced production resolver failure")
					}
				}
				err := checkRefinementWithResolvers(fn, want, mapping, property, true, resolve, resolve, resolve)
				if !errors.Is(err, ErrIdentity) {
					t.Fatalf("erased production-shaped self-property error = %v, want ErrIdentity", err)
				}
			})
		}
	}
}

func dispatchErasedShapeFixture(t *testing.T, packagePath, functionName string) (*ir.Function, Entrypoint, *Mapping, Property) {
	t.Helper()
	fn, err := LoadAndExtract(packagePath, functionName)
	if err != nil {
		t.Fatal(err)
	}
	var parameters []*ir.Value
	for _, value := range fn.Values {
		if value.Kind == ir.ValueParameter {
			parameters = append(parameters, value)
		}
	}
	if len(parameters) != 2 {
		t.Fatalf("%s has %d parameters, want 2", functionName, len(parameters))
	}
	mapping, err := Translate(fn, []ParameterBinding{{Value: parameters[0].ID, Name: "p0"}, {Value: parameters[1].ID, Name: "p1"}})
	if err != nil {
		t.Fatal(err)
	}
	want := mapping.Entry
	property := Property{Expected: mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}

	fn.PackagePath, fn.Name, fn.ID = "", "", ""
	fn.Source, fn.Position = ir.SourceFile{}, ir.SourcePos{}
	for _, entry := range []*Entrypoint{&want, &mapping.Entry} {
		entry.PackagePath, entry.Name, entry.ID = "", "", ""
		entry.Source, entry.Position = ir.SourceFile{}, ir.SourcePos{}
	}
	for _, value := range fn.Values {
		value.Source = ir.SourcePos{}
	}
	for _, block := range fn.Blocks {
		for _, instruction := range block.Instructions {
			instruction.Source = ir.SourcePos{}
		}
	}
	return fn, want, mapping, property
}

func dispatchAppendUnreachableCycle(fn *ir.Function) {
	block := &ir.Block{ID: "dispatch-unreachable-cycle", Instructions: []*ir.Instruction{{Op: ir.OpJump}}}
	block.Successors = []*ir.Block{block}
	fn.Blocks = append(fn.Blocks, block)
}

func TestDispatchErasedProductionShapesWithUnreachableCycleStayPinned(t *testing.T) {
	shapes := []struct {
		name         string
		packagePath  string
		functionName string
		direct       func(*ir.Function, Entrypoint, *Mapping, Property) error
	}{
		{name: "FSM", packagePath: fsmPackagePath, functionName: "Step", direct: CheckFSMRefinement},
		{name: "Toggle", packagePath: branchPackagePath, functionName: "Toggle", direct: CheckBranchRefinement},
		{name: "Guard", packagePath: guardPackagePath, functionName: "Allow", direct: CheckAllowRefinement},
	}
	for _, shape := range shapes {
		t.Run(shape.name, func(t *testing.T) {
			fn, want, mapping, property := dispatchErasedShapeFixture(t, shape.packagePath, shape.functionName)
			dispatchAppendUnreachableCycle(fn)
			if err := ir.ValidateFunction(fn); err != nil {
				t.Fatalf("unreachable-cycle fixture is not structurally valid: %v", err)
			}
			for _, check := range []struct {
				name  string
				check func(*ir.Function, Entrypoint, *Mapping, Property) error
			}{
				{name: "generic", check: CheckRefinement},
				{name: "synthetic", check: CheckSyntheticRefinement},
				{name: "direct", check: shape.direct},
			} {
				if err := check.check(fn, want, mapping, property); !errors.Is(err, ErrIdentity) {
					t.Fatalf("%s error = %v, want ErrIdentity", check.name, err)
				}
			}
		})
	}
}

func TestDispatchFallbackRejectsCycleWithoutResolver(t *testing.T) {
	fn, want, mapping, _ := dispatchInternalFixture(t, "")
	entry := fn.Entry
	entry.Instructions[len(entry.Instructions)-1] = &ir.Instruction{Op: ir.OpJump}
	entry.Successors = []*ir.Block{entry}
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatalf("cycle fixture is not structurally valid: %v", err)
	}
	checks := []struct {
		name  string
		check func(*ir.Function, Entrypoint, *Mapping, bool, refinementSourceResolver) (bool, error)
	}{
		{name: "FSM", check: shouldCheckFSMRefinementWithResolver},
		{name: "Toggle", check: shouldCheckBranchRefinementWithResolver},
		{name: "Guard", check: shouldCheckGuardRefinementWithResolver},
	}
	for _, check := range checks {
		t.Run(check.name, func(t *testing.T) {
			calls := 0
			resolve := func() (string, error) {
				calls++
				return "", errors.New("resolver must not be called for synthetic fallback")
			}
			pinned, err := check.check(fn, want, mapping, true, resolve)
			if pinned || !errors.Is(err, ErrUnsupported) {
				t.Fatalf("fallback pinned=%v error=%v, want false/ErrUnsupported", pinned, err)
			}
			if calls != 0 {
				t.Fatalf("resolver calls = %d, want 0", calls)
			}
		})
	}
}

func TestDispatchSyntheticRejectsUnreachableCycleBeforeFallback(t *testing.T) {
	fn, want, mapping, property := dispatchInternalFixture(t, "")
	dispatchAppendUnreachableCycle(fn)
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatalf("unreachable-cycle fixture is not structurally valid: %v", err)
	}
	if err := CheckSyntheticRefinement(fn, want, mapping, property); !errors.Is(err, ErrMapping) {
		t.Fatalf("synthetic unreachable-cycle error = %v, want ErrMapping", err)
	}
	checks := []struct {
		name  string
		check func(*ir.Function, Entrypoint, *Mapping, bool, refinementSourceResolver) (bool, error)
	}{
		{name: "FSM", check: shouldCheckFSMRefinementWithResolver},
		{name: "Toggle", check: shouldCheckBranchRefinementWithResolver},
		{name: "Guard", check: shouldCheckGuardRefinementWithResolver},
	}
	for _, check := range checks {
		t.Run(check.name, func(t *testing.T) {
			calls := 0
			resolve := func() (string, error) {
				calls++
				return "", errors.New("resolver must not be called for synthetic fallback")
			}
			pinned, err := check.check(fn, want, mapping, true, resolve)
			if pinned || !errors.Is(err, ErrMapping) {
				t.Fatalf("fallback pinned=%v error=%v, want false/ErrMapping", pinned, err)
			}
			if calls != 0 {
				t.Fatalf("resolver calls = %d, want 0", calls)
			}
		})
	}
}

func TestDispatchSyntheticRejectsReachableCycleBeforeFallback(t *testing.T) {
	shapes := []struct {
		name         string
		packagePath  string
		functionName string
	}{
		{name: "FSM", packagePath: fsmPackagePath, functionName: "Step"},
		{name: "Toggle", packagePath: branchPackagePath, functionName: "Toggle"},
		{name: "Guard", packagePath: guardPackagePath, functionName: "Allow"},
	}
	for _, shape := range shapes {
		t.Run(shape.name, func(t *testing.T) {
			fn, want, mapping, property := dispatchErasedShapeFixture(t, shape.packagePath, shape.functionName)
			var leaf *ir.Block
			for _, block := range fn.Blocks {
				if len(block.Successors) == 0 {
					leaf = block
					break
				}
			}
			if leaf == nil || len(leaf.Instructions) == 0 {
				t.Fatal("production fixture has no leaf to close into a cycle")
			}
			var boolValue *ir.Value
			for _, value := range fn.Values {
				if value.Type == ir.TypeBool {
					boolValue = value
					break
				}
			}
			for _, instruction := range leaf.Instructions {
				if instruction.Op == ir.OpPhi {
					instruction.Phi.Inputs = append(instruction.Phi.Inputs, ir.PhiInput{Block: leaf, Value: boolValue})
				}
			}
			leaf.Instructions[len(leaf.Instructions)-1] = &ir.Instruction{Op: ir.OpJump}
			leaf.Successors = []*ir.Block{leaf}
			if err := ir.ValidateFunction(fn); err != nil {
				t.Fatalf("cycle fixture is not structurally valid: %v", err)
			}
			for _, check := range []struct {
				name  string
				check func(*ir.Function, Entrypoint, *Mapping, Property) error
			}{
				{name: "generic", check: CheckRefinement},
				{name: "synthetic", check: CheckSyntheticRefinement},
			} {
				if err := check.check(fn, want, mapping, property); !errors.Is(err, ErrUnsupported) {
					t.Fatalf("%s cycle error = %v, want ErrUnsupported", check.name, err)
				}
			}
		})
	}
}

func TestDispatchProductionShapeMatchersIgnoreOrderAndRename(t *testing.T) {
	shapes := []struct {
		name         string
		packagePath  string
		functionName string
		match        func(*ir.Function) bool
	}{
		{name: "FSM", packagePath: fsmPackagePath, functionName: "Step", match: hasFSMPinnedShape},
		{name: "Toggle", packagePath: branchPackagePath, functionName: "Toggle", match: hasBranchPinnedShape},
		{name: "Guard", packagePath: guardPackagePath, functionName: "Allow", match: hasGuardPinnedShape},
	}
	mutations := []struct {
		name   string
		mutate func(*ir.Function)
	}{
		{name: "block order", mutate: func(fn *ir.Function) {
			for left, right := 0, len(fn.Blocks)-1; left < right; left, right = left+1, right-1 {
				fn.Blocks[left], fn.Blocks[right] = fn.Blocks[right], fn.Blocks[left]
			}
		}},
		{name: "value and parameter order", mutate: func(fn *ir.Function) {
			for left, right := 0, len(fn.Values)-1; left < right; left, right = left+1, right-1 {
				fn.Values[left], fn.Values[right] = fn.Values[right], fn.Values[left]
			}
		}},
		{name: "IDs", mutate: func(fn *ir.Function) {
			for _, value := range fn.Values {
				value.ID = ir.ValueID("renamed-" + string(value.ID))
			}
			for _, block := range fn.Blocks {
				block.ID = ir.BlockID("renamed-" + string(block.ID))
			}
		}},
		{name: "successor order", mutate: func(fn *ir.Function) {
			fn.Entry.Successors[0], fn.Entry.Successors[1] = fn.Entry.Successors[1], fn.Entry.Successors[0]
		}},
		{name: "phi input order", mutate: func(fn *ir.Function) {
			for _, block := range fn.Blocks {
				for _, instruction := range block.Instructions {
					if instruction.Op == ir.OpPhi {
						instruction.Phi.Inputs[0], instruction.Phi.Inputs[1] = instruction.Phi.Inputs[1], instruction.Phi.Inputs[0]
					}
				}
			}
		}},
		{name: "instruction order", mutate: func(fn *ir.Function) {
			for _, block := range fn.Blocks {
				for left, right := 0, len(block.Instructions)-1; left < right; left, right = left+1, right-1 {
					block.Instructions[left], block.Instructions[right] = block.Instructions[right], block.Instructions[left]
				}
			}
		}},
		{name: "unreachable block", mutate: func(fn *ir.Function) {
			var parameter *ir.Value
			for _, value := range fn.Values {
				if value.Kind == ir.ValueParameter && value.Type == ir.TypeBool {
					parameter = value
					break
				}
			}
			fn.Blocks = append(fn.Blocks, &ir.Block{ID: "unreachable", Instructions: []*ir.Instruction{{
				Op: ir.OpReturn, Operands: []*ir.Value{parameter},
			}}})
		}},
	}
	for _, shape := range shapes {
		for _, mutation := range mutations {
			t.Run(shape.name+"/"+mutation.name, func(t *testing.T) {
				fn, err := LoadAndExtract(shape.packagePath, shape.functionName)
				if err != nil {
					t.Fatal(err)
				}
				mutation.mutate(fn)
				if err := ir.ValidateFunction(fn); err != nil {
					t.Fatalf("permuted fixture is not structurally valid: %v", err)
				}
				if !shape.match(fn) {
					t.Fatal("production-like shape was not recognized after permutation")
				}
			})
		}
	}
}

func TestDispatchMetadataFreeSyntheticSkipsResolvers(t *testing.T) {
	fn, want, mapping, property := dispatchInternalFixture(t, "")
	calls := 0
	failing := func() (string, error) {
		calls++
		return "", errors.New("resolver must not be called")
	}
	if err := checkRefinementWithResolvers(fn, want, mapping, property, true, failing, failing); err != nil {
		t.Fatalf("metadata-free synthetic refinement error = %v", err)
	}
	if calls != 0 {
		t.Fatalf("metadata-free synthetic refinement called resolvers %d times", calls)
	}

	// The exception is specific to the synthetic API; generic dispatch fails
	// closed when its resolver cannot resolve production source.
	err := checkRefinementWithResolvers(fn, want, mapping, property, false, failing, failing)
	if !errors.Is(err, ErrIdentity) {
		t.Fatalf("metadata-free generic refinement error = %v, want ErrIdentity", err)
	}
	if calls != 1 {
		t.Fatalf("generic resolver call count = %d, want 1", calls)
	}
}

func TestDispatchGuardPartialIdentityFailsClosed(t *testing.T) {
	components := []struct {
		name         string
		packagePath  string
		functionName string
		functionID   string
	}{
		{name: "package path only", packagePath: guardPackagePath},
		{name: "name only", functionName: "Allow"},
		{name: "function ID only", functionID: guardFunctionID},
	}
	representations := []string{"function", "want", "mapping entrypoint"}

	for _, component := range components {
		for _, representation := range representations {
			t.Run(component.name+"/"+representation, func(t *testing.T) {
				fn, want, mapping, property := dispatchInternalFixture(t, "")
				fn.PackagePath, fn.Name, fn.ID = "", "", ""
				want.PackagePath, want.Name, want.ID = "", "", ""
				mapping.Entry.PackagePath, mapping.Entry.Name, mapping.Entry.ID = "", "", ""
				switch representation {
				case "function":
					fn.PackagePath, fn.Name, fn.ID = component.packagePath, component.functionName, component.functionID
				case "want":
					want.PackagePath, want.Name, want.ID = component.packagePath, component.functionName, component.functionID
				case "mapping entrypoint":
					mapping.Entry.PackagePath, mapping.Entry.Name, mapping.Entry.ID = component.packagePath, component.functionName, component.functionID
				}

				fsmCalls := 0
				fsmResolver := func() (string, error) {
					fsmCalls++
					return "", errors.New("unexpected FSM resolver call")
				}
				guardCalls := 0
				guardResolver := func() (string, error) {
					guardCalls++
					return "", errors.New("forced Guard resolver failure")
				}
				err := checkRefinementWithResolvers(fn, want, mapping, property, true, fsmResolver, guardResolver)
				if !errors.Is(err, ErrIdentity) {
					t.Fatalf("partial Guard identity error = %v, want ErrIdentity", err)
				}
				if fsmCalls != 0 {
					t.Fatalf("FSM resolver call count = %d, want 0", fsmCalls)
				}
				if guardCalls != 1 {
					t.Fatalf("Guard resolver call count = %d, want 1", guardCalls)
				}
			})
		}
	}
}

func TestTodoNextShapeSentinelIsOrderInvariant(t *testing.T) {
	base := loadTodoRefinementFixture(t, todoTargetNext)
	variants := []struct {
		name   string
		mutate func(*todoRefinementFixture)
	}{
		{name: "reverse stored blocks", mutate: func(f *todoRefinementFixture) {
			for left, right := 0, len(f.fn.Blocks)-1; left < right; left, right = left+1, right-1 {
				f.fn.Blocks[left], f.fn.Blocks[right] = f.fn.Blocks[right], f.fn.Blocks[left]
			}
		}},
		{name: "reverse stored values", mutate: func(f *todoRefinementFixture) {
			for left, right := 0, len(f.fn.Values)-1; left < right; left, right = left+1, right-1 {
				f.fn.Values[left], f.fn.Values[right] = f.fn.Values[right], f.fn.Values[left]
			}
		}},
		{name: "swap successors", mutate: func(f *todoRefinementFixture) {
			f.fn.Entry.Successors[0], f.fn.Entry.Successors[1] = f.fn.Entry.Successors[1], f.fn.Entry.Successors[0]
		}},
		{name: "swap arm instructions", mutate: func(f *todoRefinementFixture) {
			instructions := f.fn.Entry.Successors[0].Instructions
			instructions[0], instructions[1] = instructions[1], instructions[0]
		}},
		{name: "rename SSA identifiers", mutate: func(f *todoRefinementFixture) {
			for _, value := range f.fn.Values {
				value.ID = ir.ValueID("renamed-" + string(value.ID))
			}
			for _, block := range f.fn.Blocks {
				block.ID = ir.BlockID("renamed-" + string(block.ID))
			}
		}},
		{name: "unreachable block", mutate: func(f *todoRefinementFixture) {
			f.fn.Blocks = append(f.fn.Blocks, &ir.Block{ID: "unreachable"})
		}},
	}
	for _, variant := range variants {
		t.Run(variant.name, func(t *testing.T) {
			fixture := todoCloneFixture(base)
			variant.mutate(&fixture)
			if err := ir.ValidateFunction(fixture.fn); err != nil {
				t.Fatalf("permuted Next fixture is invalid: %v", err)
			}
			if !hasTodoNextPinnedShape(fixture.fn) {
				t.Fatal("Next shape sentinel did not survive permutation")
			}
		})
	}

	reset := loadTodoRefinementFixture(t, todoTargetReset)
	if hasTodoNextPinnedShape(reset.fn) {
		t.Fatal("Reset/Allow-shaped graph was recognized as Next")
	}
	guard, err := LoadAndExtract(guardPackagePath, "Allow")
	if err != nil {
		t.Fatalf("LoadAndExtract Guard: %v", err)
	}
	if hasTodoNextPinnedShape(guard) {
		t.Fatal("Guard Allow graph was recognized as Next")
	}
}

func TestTodoErasedProductionGraphsNeverUseSyntheticFallback(t *testing.T) {
	for _, target := range []todoTarget{todoTargetNext, todoTargetReset} {
		t.Run(todoSpecName(target), func(t *testing.T) {
			base := loadTodoRefinementFixture(t, target)
			for _, api := range []struct {
				name  string
				check func(*ir.Function, Entrypoint, *Mapping, Property) error
			}{
				{name: "generic", check: CheckRefinement},
				{name: "synthetic", check: CheckSyntheticRefinement},
			} {
				t.Run(api.name, func(t *testing.T) {
					fixture := todoCloneFixture(base)
					todoEraseFixtureMetadata(&fixture)
					fixture.property = Property{Expected: fixture.mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
					err := api.check(fixture.fn, fixture.want, fixture.mapping, fixture.property)
					requireTodoError(t, err, ErrIdentity)
				})
			}
			fixture := todoCloneFixture(base)
			todoEraseFixtureMetadata(&fixture)
			fixture.property = Property{Expected: fixture.mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
			requireTodoError(t, todoDirectChecker(target)(fixture.fn, fixture.want, fixture.mapping, fixture.property), ErrIdentity)

			todoCalls := 0
			failingTodo := func() (string, error) {
				todoCalls++
				return "", errors.New("forced erased Todo resolver failure")
			}
			fixture = todoCloneFixture(base)
			todoEraseFixtureMetadata(&fixture)
			fixture.property = Property{Expected: fixture.mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
			err := checkRefinementWithResolvers(fixture.fn, fixture.want, fixture.mapping, fixture.property, true, resolveFSMSource, resolveGuardSource, resolveBranchSource, failingTodo)
			requireTodoError(t, err, ErrIdentity)
			if target == todoTargetNext {
				if !strings.Contains(err.Error(), "forced erased Todo resolver failure") || todoCalls != 1 {
					t.Fatalf("erased Next did not select Todo resolver: calls=%d error=%v", todoCalls, err)
				}
			} else {
				if strings.Contains(err.Error(), "forced erased Todo resolver failure") || todoCalls != 0 {
					t.Fatalf("Allow/Reset shape alone selected Todo: calls=%d error=%v", todoCalls, err)
				}
			}
		})
	}
}

func TestTodoDispatchProvenanceAndIdentityFailClosed(t *testing.T) {
	for _, target := range []todoTarget{todoTargetNext, todoTargetReset} {
		t.Run(todoSpecName(target)+"/core provenance resolver", func(t *testing.T) {
			base := loadTodoRefinementFixture(t, target)
			fixture := todoCloneFixture(base)
			todoEraseFixtureMetadata(&fixture)
			fixture.fn.Source = base.fn.Source
			fixture.property = Property{Expected: fixture.mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
			failing := func() (string, error) { return "", errors.New("forced core provenance Todo resolver failure") }
			err := checkRefinementWithResolvers(fixture.fn, fixture.want, fixture.mapping, fixture.property, true, resolveFSMSource, resolveGuardSource, resolveBranchSource, failing)
			requireTodoError(t, err, ErrIdentity, "forced core provenance Todo resolver failure")
		})
	}

	t.Run("insufficient target", func(t *testing.T) {
		fn, want, mapping, property := dispatchInternalFixture(t, "")
		fn.PackagePath, fn.Name, fn.ID = todoPackagePath, "", ""
		want = Entrypoint{}
		mapping.Entry = Entrypoint{}
		err := checkRefinementWithResolvers(fn, want, mapping, property, true, resolveFSMSource, resolveGuardSource, resolveBranchSource, resolveTodoSource)
		requireTodoError(t, err, ErrIdentity, "insufficient or ambiguous")
	})
	t.Run("conflicting target", func(t *testing.T) {
		fn, want, mapping, property := dispatchInternalFixture(t, "")
		fn.PackagePath, fn.Name, fn.ID = "", "Next", ""
		want = Entrypoint{Name: "Reset"}
		mapping.Entry = Entrypoint{}
		err := checkRefinementWithResolvers(fn, want, mapping, property, true, resolveFSMSource, resolveGuardSource, resolveBranchSource, resolveTodoSource)
		requireTodoError(t, err, ErrIdentity, "conflict")
	})
	t.Run("synthetic fallback attempt", func(t *testing.T) {
		fn, want, mapping, property := dispatchInternalFixture(t, "")
		fn.PackagePath, fn.Name, fn.ID = "", "Next", ""
		want = Entrypoint{}
		mapping.Entry = Entrypoint{}
		err := CheckSyntheticRefinement(fn, want, mapping, property)
		requireTodoError(t, err, ErrIdentity)
	})
}
