package ssaextract

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/internal/ir"
	"github.com/DustinEwan/GoTT/internal/tt"
)

type todoRefinementFixture struct {
	fn       *ir.Function
	want     Entrypoint
	mapping  *Mapping
	property Property
}

func loadTodoRefinementFixture(t *testing.T, target todoTarget) todoRefinementFixture {
	t.Helper()
	spec, ok := todoSpec(target)
	if !ok {
		t.Fatalf("unknown todo target %v", target)
	}
	fn, err := LoadAndExtract(todoPackagePath, spec.name)
	if err != nil {
		t.Fatalf("LoadAndExtract(%s): %v", spec.name, err)
	}
	params := functionParameters(fn)
	if len(params) != 2 {
		t.Fatalf("%s has %d parameters", spec.name, len(params))
	}
	bindings := []ParameterBinding{{Value: params[0].ID, Name: "done"}, {Value: params[1].ID, Name: spec.parameters[1].name}}
	mapping, err := Translate(fn, bindings)
	if err != nil {
		t.Fatalf("Translate(%s): %v", spec.name, err)
	}
	want := mapping.Entry
	want.Params = append([]ParameterBinding(nil), mapping.Entry.Params...)
	return todoRefinementFixture{
		fn:      fn,
		want:    want,
		mapping: mapping,
		property: Property{
			Expected: spec.expected(),
			Proof:    spec.certificate(),
		},
	}
}

func todoEraseFixtureMetadata(fixture *todoRefinementFixture) {
	fixture.fn.ID = ""
	fixture.fn.PackagePath = ""
	fixture.fn.Name = ""
	fixture.fn.Source = ir.SourceFile{}
	fixture.fn.Position = ir.SourcePos{}
	for _, value := range fixture.fn.Values {
		value.Source = ir.SourcePos{}
	}
	for _, block := range fixture.fn.Blocks {
		for _, instruction := range block.Instructions {
			instruction.Source = ir.SourcePos{}
		}
	}
	fixture.want = Entrypoint{}
	fixture.mapping.Entry = Entrypoint{}
}

func todoCloneFixture(base todoRefinementFixture) todoRefinementFixture {
	return todoRefinementFixture{
		fn:       todoCloneFunction(base.fn),
		want:     todoCloneEntrypoint(base.want),
		mapping:  todoCloneMapping(base.mapping),
		property: Property{Expected: base.property.Expected, Proof: todoCloneProof(base.property.Proof)},
	}
}

func todoCloneEntrypoint(in Entrypoint) Entrypoint {
	out := in
	out.Signature.Params = append([]ir.Type(nil), in.Signature.Params...)
	out.Signature.Results = append([]ir.Type(nil), in.Signature.Results...)
	out.Params = append([]ParameterBinding(nil), in.Params...)
	return out
}

func todoCloneFunction(in *ir.Function) *ir.Function {
	if in == nil {
		return nil
	}
	out := *in
	out.Signature.Params = append([]ir.Type(nil), in.Signature.Params...)
	out.Signature.Results = append([]ir.Type(nil), in.Signature.Results...)
	valueMap := make(map[*ir.Value]*ir.Value, len(in.Values))
	out.Values = make([]*ir.Value, len(in.Values))
	for i, value := range in.Values {
		if value == nil {
			continue
		}
		copyValue := *value
		if value.Constant != nil {
			constant := *value.Constant
			copyValue.Constant = &constant
		}
		out.Values[i] = &copyValue
		valueMap[value] = &copyValue
	}
	blockMap := make(map[*ir.Block]*ir.Block, len(in.Blocks))
	out.Blocks = make([]*ir.Block, len(in.Blocks))
	for i, block := range in.Blocks {
		if block == nil {
			continue
		}
		copyBlock := &ir.Block{ID: block.ID, Successors: make([]*ir.Block, len(block.Successors))}
		out.Blocks[i] = copyBlock
		blockMap[block] = copyBlock
	}
	for _, block := range in.Blocks {
		if block == nil {
			continue
		}
		copyBlock := blockMap[block]
		for j, successor := range block.Successors {
			copyBlock.Successors[j] = blockMap[successor]
		}
		copyBlock.Instructions = make([]*ir.Instruction, len(block.Instructions))
		for j, instruction := range block.Instructions {
			if instruction == nil {
				continue
			}
			copyInstruction := *instruction
			copyInstruction.Result = valueMap[instruction.Result]
			copyInstruction.Operands = make([]*ir.Value, len(instruction.Operands))
			for k, operand := range instruction.Operands {
				copyInstruction.Operands[k] = valueMap[operand]
			}
			if instruction.Phi != nil {
				copyPhi := *instruction.Phi
				copyPhi.Result = valueMap[instruction.Phi.Result]
				copyPhi.Inputs = make([]ir.PhiInput, len(instruction.Phi.Inputs))
				for k, input := range instruction.Phi.Inputs {
					copyPhi.Inputs[k] = ir.PhiInput{Value: valueMap[input.Value], Block: blockMap[input.Block]}
				}
				copyInstruction.Phi = &copyPhi
			}
			copyBlock.Instructions[j] = &copyInstruction
		}
	}
	out.Entry = blockMap[in.Entry]
	return &out
}

func todoCloneMapping(in *Mapping) *Mapping {
	if in == nil {
		return nil
	}
	out := &Mapping{Entry: todoCloneEntrypoint(in.Entry), Root: todoCloneBlockMapping(in.Root)}
	return out
}

func todoCloneBlockMapping(in *BlockMapping) *BlockMapping {
	if in == nil {
		return nil
	}
	out := &BlockMapping{
		Block:  in.Block,
		Pred:   in.Pred,
		Term:   in.Term,
		Proof:  todoCloneProof(in.Proof),
		Values: make(map[ir.ValueID]ValueMapping, len(in.Values)),
	}
	for id, value := range in.Values {
		out.Values[id] = ValueMapping{Term: value.Term, Proof: todoCloneProof(value.Proof)}
	}
	out.True = todoCloneBlockMapping(in.True)
	out.False = todoCloneBlockMapping(in.False)
	out.Next = todoCloneBlockMapping(in.Next)
	return out
}

func todoCloneProof(in tt.Proof) tt.Proof {
	out := in
	if in.Cases == nil {
		out.Cases = nil
	} else {
		out.Cases = make([]tt.ProofCase, len(in.Cases))
	}
	for i, testCase := range in.Cases {
		out.Cases[i] = tt.ProofCase{Value: testCase.Value, Proof: todoCloneProof(testCase.Proof)}
	}
	return out
}

func requireTodoError(t *testing.T, err error, want error, contains ...string) {
	t.Helper()
	if err == nil {
		t.Fatal("expected refinement to fail")
	}
	if !errors.Is(err, want) {
		t.Fatalf("error = %v, want errors.Is(%v)", err, want)
	}
	for _, fragment := range contains {
		if !strings.Contains(err.Error(), fragment) {
			t.Fatalf("error = %q, want fragment %q", err, fragment)
		}
	}
}

func TestTodoPinnedRefinementPositive(t *testing.T) {
	for _, target := range []todoTarget{todoTargetNext, todoTargetReset} {
		t.Run(todoSpecName(target), func(t *testing.T) {
			base := loadTodoRefinementFixture(t, target)
			checks := []struct {
				name  string
				check func(*ir.Function, Entrypoint, *Mapping, Property) error
			}{
				{name: "Direct", check: func(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error {
					if target == todoTargetNext {
						return CheckTodoNextRefinement(fn, want, mapping, property)
					}
					return CheckTodoResetRefinement(fn, want, mapping, property)
				}},
				{name: "Common", check: CheckRefinement},
				{name: "SyntheticCommon", check: CheckSyntheticRefinement},
			}
			for _, check := range checks {
				t.Run(check.name, func(t *testing.T) {
					fixture := todoCloneFixture(base)
					if err := check.check(fixture.fn, fixture.want, fixture.mapping, fixture.property); err != nil {
						t.Fatalf("valid pinned refinement failed: %v", err)
					}
				})
			}
		})
	}
}

func todoSpecName(target todoTarget) string {
	spec, ok := todoSpec(target)
	if !ok {
		return fmt.Sprintf("target-%d", target)
	}
	return spec.name
}

func todoDirectChecker(target todoTarget) func(*ir.Function, Entrypoint, *Mapping, Property) error {
	if target == todoTargetNext {
		return CheckTodoNextRefinement
	}
	return CheckTodoResetRefinement
}

func todoCommonCheckers(target todoTarget) []struct {
	name  string
	check func(*ir.Function, Entrypoint, *Mapping, Property) error
} {
	return []struct {
		name  string
		check func(*ir.Function, Entrypoint, *Mapping, Property) error
	}{
		{name: "Direct", check: todoDirectChecker(target)},
		{name: "Common", check: CheckRefinement},
		{name: "SyntheticCommon", check: CheckSyntheticRefinement},
	}
}

func TestTodoRefinementRejectsPropertyAndCertificateTampering(t *testing.T) {
	for _, target := range []todoTarget{todoTargetNext, todoTargetReset} {
		t.Run(todoSpecName(target), func(t *testing.T) {
			base := loadTodoRefinementFixture(t, target)
			tests := []struct {
				name   string
				mutate func(*todoRefinementFixture)
			}{
				{name: "changed expected result", mutate: func(f *todoRefinementFixture) {
					f.property.Expected = tt.BoolConst{Value: true}
				}},
				{name: "altered expected leaf", mutate: func(f *todoRefinementFixture) {
					expected := f.property.Expected.(tt.If)
					nested := expected.Then.(tt.If)
					nested.Then = tt.BoolConst{Value: true}
					expected.Then = nested
					f.property.Expected = expected
				}},
				{name: "missing proof case", mutate: func(f *todoRefinementFixture) {
					f.property.Proof.Cases = f.property.Proof.Cases[:1]
				}},
				{name: "duplicate proof case", mutate: func(f *todoRefinementFixture) {
					f.property.Proof.Cases = append(f.property.Proof.Cases, f.property.Proof.Cases[0])
				}},
				{name: "altered proof leaf", mutate: func(f *todoRefinementFixture) {
					f.property.Proof.Cases[0].Proof = tt.Proof{Kind: tt.ProofRefl}
				}},
				{name: "malformed proof kind", mutate: func(f *todoRefinementFixture) {
					f.property.Proof.Kind = tt.ProofInvalid
				}},
				{name: "malformed proof variable", mutate: func(f *todoRefinementFixture) {
					f.property.Proof.Variable = "not-a-parameter"
				}},
				{name: "self root reflexivity", mutate: func(f *todoRefinementFixture) {
					f.property = Property{Expected: f.mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
				}},
			}
			for _, test := range tests {
				t.Run(test.name, func(t *testing.T) {
					for _, api := range todoCommonCheckers(target) {
						t.Run(api.name, func(t *testing.T) {
							fixture := todoCloneFixture(base)
							test.mutate(&fixture)
							err := api.check(fixture.fn, fixture.want, fixture.mapping, fixture.property)
							requireTodoError(t, err, ErrMapping, "property differs")
						})
					}
				})
			}
		})
	}
}

func TestTodoRefinementRejectsMappingAndMappingProofTampering(t *testing.T) {
	for _, target := range []todoTarget{todoTargetNext, todoTargetReset} {
		t.Run(todoSpecName(target), func(t *testing.T) {
			base := loadTodoRefinementFixture(t, target)
			tests := []struct {
				name     string
				mutate   func(*todoRefinementFixture)
				want     error
				fragment string
			}{
				{name: "nil root", mutate: func(f *todoRefinementFixture) { f.mapping.Root = nil }, want: ErrMapping, fragment: "nil root"},
				{name: "missing root value", mutate: func(f *todoRefinementFixture) {
					for id := range f.mapping.Root.Values {
						delete(f.mapping.Root.Values, id)
						break
					}
				}, want: ErrMapping, fragment: "missing value"},
				{name: "extra root value", mutate: func(f *todoRefinementFixture) {
					f.mapping.Root.Values["injected"] = ValueMapping{Term: tt.BoolConst{Value: true}, Proof: tt.Proof{Kind: tt.ProofRefl}}
				}, want: ErrMapping, fragment: "value coverage"},
				{name: "missing branch path", mutate: func(f *todoRefinementFixture) { f.mapping.Root.True = nil }, want: ErrMapping, fragment: "missing or extra mapping paths"},
				{name: "duplicate branch mapping node", mutate: func(f *todoRefinementFixture) { f.mapping.Root.True = f.mapping.Root.False }, want: ErrMapping, fragment: "block/path identity"},
				{name: "altered root term", mutate: func(f *todoRefinementFixture) { f.mapping.Root.Term = tt.BoolConst{Value: true} }, want: ErrMapping, fragment: "proof"},
				{name: "malformed root proof", mutate: func(f *todoRefinementFixture) { f.mapping.Root.Proof.Kind = tt.ProofInvalid }, want: ErrMapping, fragment: "ProofRefl"},
				{name: "altered value proof", mutate: func(f *todoRefinementFixture) {
					for id, value := range f.mapping.Root.Values {
						value.Proof.Kind = tt.ProofInvalid
						f.mapping.Root.Values[id] = value
						break
					}
				}, want: ErrMapping},
				{name: "altered path identity", mutate: func(f *todoRefinementFixture) { f.mapping.Root.Block = "wrong" }, want: ErrMapping, fragment: "block/path identity"},
				{name: "mapping entry identity", mutate: func(f *todoRefinementFixture) { f.mapping.Entry.Name = "Other" }, want: ErrIdentity, fragment: "mapping entrypoint"},
				{name: "mapping entry signature", mutate: func(f *todoRefinementFixture) { f.mapping.Entry.Signature.Results[0] = ir.TypeInt }, want: ErrIdentity, fragment: "mapping entrypoint"},
				{name: "mapping entry parameter order", mutate: func(f *todoRefinementFixture) {
					f.mapping.Entry.Params[0], f.mapping.Entry.Params[1] = f.mapping.Entry.Params[1], f.mapping.Entry.Params[0]
				}, want: ErrIdentity, fragment: "mapping entrypoint"},
			}
			for _, test := range tests {
				t.Run(test.name, func(t *testing.T) {
					fixture := todoCloneFixture(base)
					test.mutate(&fixture)
					err := todoDirectChecker(target)(fixture.fn, fixture.want, fixture.mapping, fixture.property)
					requireTodoError(t, err, test.want, test.fragment)
				})
			}
		})
	}
}

func TestTodoRefinementRejectsSourceIdentitySignatureParameterAndCFGTampering(t *testing.T) {
	for _, target := range []todoTarget{todoTargetNext, todoTargetReset} {
		t.Run(todoSpecName(target), func(t *testing.T) {
			base := loadTodoRefinementFixture(t, target)
			tests := []struct {
				name     string
				mutate   func(*todoRefinementFixture)
				want     error
				fragment string
			}{
				{name: "source hash", mutate: func(f *todoRefinementFixture) { f.fn.Source.SHA256[0] ^= 0xff }, want: ErrIdentity, fragment: "identity"},
				{name: "source path", mutate: func(f *todoRefinementFixture) { f.fn.Source.Path += ".copy" }, want: ErrIdentity, fragment: "identity"},
				{name: "declaration position", mutate: func(f *todoRefinementFixture) { f.fn.Position.Line++ }, want: ErrIdentity, fragment: "identity"},
				{name: "package identity", mutate: func(f *todoRefinementFixture) { f.fn.PackagePath = "example.com/other" }, want: ErrIdentity, fragment: "identity"},
				{name: "function name identity", mutate: func(f *todoRefinementFixture) { f.fn.Name = "Other" }, want: ErrIdentity, fragment: "identity"},
				{name: "function ID identity", mutate: func(f *todoRefinementFixture) { f.fn.ID = "example.com/other.Other" }, want: ErrIdentity, fragment: "identity"},
				{name: "signature parameter type", mutate: func(f *todoRefinementFixture) { f.fn.Signature.Params[0] = ir.TypeInt }, want: ErrIdentity, fragment: "identity"},
				{name: "signature result type", mutate: func(f *todoRefinementFixture) { f.fn.Signature.Results[0] = ir.TypeInt }, want: ErrIdentity, fragment: "identity"},
				{name: "parameter value type", mutate: func(f *todoRefinementFixture) {
					for _, value := range f.fn.Values {
						if value.Kind == ir.ValueParameter {
							value.Type = ir.TypeInt
							return
						}
					}
				}, want: ErrIdentity, fragment: "declaration parameter"},
				{name: "parameter source position", mutate: func(f *todoRefinementFixture) {
					for _, value := range f.fn.Values {
						if value.Kind == ir.ValueParameter {
							value.Source.Line++
							return
						}
					}
				}, want: ErrMapping, fragment: "parameter"},
				{name: "parameter storage order", mutate: func(f *todoRefinementFixture) {
					first, second := -1, -1
					for i, value := range f.fn.Values {
						if value.Kind == ir.ValueParameter {
							if first == -1 {
								first = i
							} else {
								second = i
							}
						}
					}
					f.fn.Values[first], f.fn.Values[second] = f.fn.Values[second], f.fn.Values[first]
				}, want: ErrMapping, fragment: "signature order"},
				{name: "want parameter order", mutate: func(f *todoRefinementFixture) {
					f.want.Params[0], f.want.Params[1] = f.want.Params[1], f.want.Params[0]
				}, want: ErrIdentity, fragment: "want entrypoint"},
				{name: "branch condition", mutate: func(f *todoRefinementFixture) {
					f.fn.Entry.Instructions[0].Operands[0] = functionParameters(f.fn)[0]
				}, want: ErrMapping, fragment: "branch"},
				{name: "branch successor order", mutate: func(f *todoRefinementFixture) {
					f.fn.Entry.Successors[0], f.fn.Entry.Successors[1] = f.fn.Entry.Successors[1], f.fn.Entry.Successors[0]
				}, want: ErrMapping, fragment: "ordered CFG"},
				{name: "return operand", mutate: func(f *todoRefinementFixture) {
					instructions := f.fn.Blocks[2].Instructions
					instructions[0].Operands[0] = functionParameters(f.fn)[1]
				}, want: ErrMapping, fragment: "return"},
				{name: "extra unreachable block", mutate: func(f *todoRefinementFixture) {
					done := functionParameters(f.fn)[0]
					f.fn.Blocks = append(f.fn.Blocks, &ir.Block{ID: "b3", Instructions: []*ir.Instruction{{Op: ir.OpReturn, Operands: []*ir.Value{done}}}})
				}, want: ErrMapping, fragment: "exactly three"},
				{name: "instruction provenance", mutate: func(f *todoRefinementFixture) {
					for _, block := range f.fn.Blocks {
						for _, instruction := range block.Instructions {
							if instruction.Op == ir.OpNot || instruction.Op == ir.OpReturn {
								instruction.Source.Line++
								return
							}
						}
					}
				}, want: ErrIdentity, fragment: "provenance"},
			}
			for _, test := range tests {
				t.Run(test.name, func(t *testing.T) {
					fixture := todoCloneFixture(base)
					test.mutate(&fixture)
					err := todoDirectChecker(target)(fixture.fn, fixture.want, fixture.mapping, fixture.property)
					requireTodoError(t, err, test.want, test.fragment)
				})
			}
		})
	}
}

func TestTodoRefinementRejectsResolverFailuresAndSourceDrift(t *testing.T) {
	for _, target := range []todoTarget{todoTargetNext, todoTargetReset} {
		t.Run(todoSpecName(target), func(t *testing.T) {
			base := loadTodoRefinementFixture(t, target)
			forced := errors.New("forced Todo resolver failure")
			failing := func() (string, error) { return "", forced }
			for _, allowSynthetic := range []bool{false, true} {
				fixture := todoCloneFixture(base)
				err := checkRefinementWithResolvers(fixture.fn, fixture.want, fixture.mapping, fixture.property, allowSynthetic, resolveFSMSource, resolveGuardSource, resolveBranchSource, failing)
				requireTodoError(t, err, ErrIdentity, "forced Todo resolver failure")
				if !errors.Is(err, forced) {
					t.Fatalf("resolver error was not propagated: %v", err)
				}
			}
			fixture := todoCloneFixture(base)
			err := checkPinnedTodoRefinementWithResolver(fixture.fn, fixture.want, fixture.mapping, fixture.property, target, failing)
			requireTodoError(t, err, ErrIdentity, "forced Todo resolver failure")

			sourcePath, err := resolveTodoSource()
			if err != nil {
				t.Fatalf("resolveTodoSource: %v", err)
			}
			contents, err := os.ReadFile(sourcePath)
			if err != nil {
				t.Fatalf("ReadFile: %v", err)
			}
			driftPath := filepath.Join(t.TempDir(), "core.go")
			drift := append(append([]byte(nil), contents...), []byte("\n// source drift\n")...)
			if err := os.WriteFile(driftPath, drift, 0o600); err != nil {
				t.Fatalf("WriteFile: %v", err)
			}
			driftResolver := func() (string, error) { return driftPath, nil }
			fixture = todoCloneFixture(base)
			err = checkPinnedTodoRefinementWithResolver(fixture.fn, fixture.want, fixture.mapping, fixture.property, target, driftResolver)
			requireTodoError(t, err, ErrIdentity, "SHA-256")

			missingResolver := func() (string, error) { return filepath.Join(t.TempDir(), "missing.go"), nil }
			fixture = todoCloneFixture(base)
			err = checkPinnedTodoRefinementWithResolver(fixture.fn, fixture.want, fixture.mapping, fixture.property, target, missingResolver)
			requireTodoError(t, err, ErrIdentity, "hash production todo source")
		})
	}
}
