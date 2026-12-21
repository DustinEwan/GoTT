package ssaextract_test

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
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/internal/ir"
	branchproof "github.com/DustinEwan/GoTT/internal/proofs/branch"
	fsmproof "github.com/DustinEwan/GoTT/internal/proofs/fsm"
	guardproof "github.com/DustinEwan/GoTT/internal/proofs/guard"
	"github.com/DustinEwan/GoTT/internal/ssaextract"
	"github.com/DustinEwan/GoTT/internal/tt"
)

const (
	refineGuardPackage      = "github.com/DustinEwan/GoTT/examples/guard"
	refineGuardID           = refineGuardPackage + ".Allow"
	refineGuardSourceSHA256 = "57404b6b6c8e6c9b570c66631876a817b72ad858c736c877df14e1569326dc47"
	refineFSMPackage        = "github.com/DustinEwan/GoTT/examples/fsm"
)

// refineGuardFixture contains a freshly extracted production entrypoint and
// its certificate. No fixture is shared between tampering subtests.
type refineGuardFixture struct {
	fn       *ir.Function
	mapping  *ssaextract.Mapping
	want     ssaextract.Entrypoint
	property ssaextract.Property
	active   *ir.Value
	pending  *ir.Value
}

type refineFSMFixture struct {
	fn       *ir.Function
	mapping  *ssaextract.Mapping
	want     ssaextract.Entrypoint
	property ssaextract.Property
}

func TestRefineFSMPinsIndependentProperty(t *testing.T) {
	checks := []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "CheckFSMRefinement", check: ssaextract.CheckFSMRefinement},
		{name: "CheckRefinement", check: ssaextract.CheckRefinement},
		{name: "CheckSyntheticRefinement", check: ssaextract.CheckSyntheticRefinement},
	}
	for _, check := range checks {
		t.Run(check.name, func(t *testing.T) {
			// Use a fresh extraction for each API so this test does not rely on
			// shared mutable mapping or proof state.
			fixture := refineLoadFSMFixture(t)
			if err := check.check(fixture.fn, fixture.want, fixture.mapping, fixture.property); err != nil {
				t.Fatalf("exact independent Step property error = %v", err)
			}

			selfProperty := ssaextract.Property{
				Expected: fixture.mapping.Root.Term,
				Proof:    tt.Proof{Kind: tt.ProofRefl},
			}
			err := check.check(fixture.fn, fixture.want, fixture.mapping, selfProperty)
			refineRequireErrorIs(t, err, ssaextract.ErrMapping)

			alteredProperty := ssaextract.Property{
				Expected: fsmproof.StepTerm(),
				Proof:    tt.Proof{Kind: tt.ProofRefl},
			}
			err = check.check(fixture.fn, fixture.want, fixture.mapping, alteredProperty)
			refineRequireErrorIs(t, err, ssaextract.ErrMapping)
		})
	}
}

func TestRefineLoadAndExtractAllow(t *testing.T) {
	fixture := refineLoadGuardFixture(t)

	if fixture.fn.Entry.ID != "b0" {
		t.Errorf("Allow entry block = %q, want pinned b0", fixture.fn.Entry.ID)
	}
	wantRoot := tt.If{
		Condition: tt.Var{Name: "pending"},
		Then:      tt.BoolConst{Value: false},
		Else:      tt.Var{Name: "active"},
	}
	if !reflect.DeepEqual(fixture.mapping.Root.Term, wantRoot) {
		t.Errorf("Allow root term = %#v, want exact If(pending, false, active) %#v", fixture.mapping.Root.Term, wantRoot)
	}
	refineRequireCanonicalBlock(t, fixture.mapping.Root)

	for _, parameter := range []struct {
		name  string
		value *ir.Value
	}{{"active", fixture.active}, {"pending", fixture.pending}} {
		mapping, ok := fixture.mapping.Root.Values[parameter.value.ID]
		if !ok {
			t.Errorf("root mapping is missing source-bound %s parameter", parameter.name)
			continue
		}
		wantTerm := tt.Var{Name: parameter.name}
		if !reflect.DeepEqual(mapping.Term, wantTerm) {
			t.Errorf("%s parameter term = %#v, want %#v", parameter.name, mapping.Term, wantTerm)
		}
		if !refineCanonicalProof(mapping.Proof) {
			t.Errorf("%s parameter proof = %+v, want canonical ProofRefl", parameter.name, mapping.Proof)
		}
	}
}

func TestRefineBooleanOperations(t *testing.T) {
	// Each expected term is written directly in the test. In particular, this
	// is not obtained by calling Translate or by using a translation helper.
	tests := []struct {
		name     string
		op       ir.Op
		unary    bool
		expected tt.Term
	}{
		{
			name: "And",
			op:   ir.OpAnd,
			expected: tt.If{
				Condition: tt.Var{Name: "left"},
				Then:      tt.Var{Name: "right"},
				Else:      tt.BoolConst{Value: false},
			},
		},
		{
			name: "Or",
			op:   ir.OpOr,
			expected: tt.If{
				Condition: tt.Var{Name: "left"},
				Then:      tt.BoolConst{Value: true},
				Else:      tt.Var{Name: "right"},
			},
		},
		{
			name: "Xor",
			op:   ir.OpXor,
			expected: tt.If{
				Condition: tt.Var{Name: "left"},
				Then: tt.If{
					Condition: tt.Var{Name: "right"},
					Then:      tt.BoolConst{Value: false},
					Else:      tt.BoolConst{Value: true},
				},
				Else: tt.Var{Name: "right"},
			},
		},
		{
			name:  "Not",
			op:    ir.OpNot,
			unary: true,
			expected: tt.If{
				Condition: tt.Var{Name: "left"},
				Then:      tt.BoolConst{Value: false},
				Else:      tt.BoolConst{Value: true},
			},
		},
		{
			name: "Eq",
			op:   ir.OpEq,
			expected: tt.Eq{
				Left:  tt.Var{Name: "left"},
				Right: tt.Var{Name: "right"},
			},
		},
		{
			name: "Ne",
			op:   ir.OpNe,
			expected: tt.If{
				Condition: tt.Eq{
					Left:  tt.Var{Name: "left"},
					Right: tt.Var{Name: "right"},
				},
				Then: tt.BoolConst{Value: false},
				Else: tt.BoolConst{Value: true},
			},
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			simple := refineNewSimpleFunction()
			simple.operation.Op = test.op
			if test.unary {
				simple.operation.Operands = []*ir.Value{simple.left}
			} else {
				simple.operation.Operands = []*ir.Value{simple.left, simple.right}
			}
			bindings := simple.bindings()
			mapping, err := ssaextract.Translate(simple.fn, bindings)
			if err != nil {
				t.Fatalf("Translate(%s) error = %v", test.name, err)
			}
			if !reflect.DeepEqual(mapping.Root.Term, test.expected) {
				t.Errorf("Translate(%s) root = %#v, want independently constructed %#v", test.name, mapping.Root.Term, test.expected)
			}
			refineRequireCanonicalBlock(t, mapping.Root)
			property := ssaextract.Property{Expected: test.expected, Proof: tt.Proof{Kind: tt.ProofRefl}}
			if err := ssaextract.CheckSyntheticRefinement(simple.fn, mapping.Entry, mapping, property); err != nil {
				t.Fatalf("CheckSyntheticRefinement(%s) error = %v", test.name, err)
			}

			t.Run("changed term", func(t *testing.T) {
				changed := refineCloneMapping(mapping)
				value, ok := changed.Root.Values[simple.result.ID]
				if !ok {
					t.Fatalf("root mapping has no result value %q", simple.result.ID)
				}
				value.Term = tt.Var{Name: "right"}
				changed.Root.Values[simple.result.ID] = value
				err := ssaextract.CheckSyntheticRefinement(simple.fn, mapping.Entry, changed, property)
				refineRequireErrorIs(t, err, ssaextract.ErrMapping)
			})

			t.Run("wrong proof", func(t *testing.T) {
				changed := refineCloneMapping(mapping)
				value, ok := changed.Root.Values[simple.result.ID]
				if !ok {
					t.Fatalf("root mapping has no result value %q", simple.result.ID)
				}
				value.Proof = tt.Proof{Kind: tt.ProofRefl, Variable: "left"}
				changed.Root.Values[simple.result.ID] = value
				err := ssaextract.CheckSyntheticRefinement(simple.fn, mapping.Entry, changed, property)
				refineRequireErrorIs(t, err, ssaextract.ErrMapping)
			})
		})
	}
}

func TestRefineBranchJumpPhi(t *testing.T) {
	cfg := refineNewCFG()
	mapping, err := ssaextract.Translate(cfg.fn, cfg.bindings())
	if err != nil {
		t.Fatalf("Translate(branch/jump/phi) error = %v", err)
	}

	notLeft := tt.If{
		Condition: tt.Var{Name: "left"},
		Then:      tt.BoolConst{Value: false},
		Else:      tt.BoolConst{Value: true},
	}
	notRight := tt.If{
		Condition: tt.Var{Name: "right"},
		Then:      tt.BoolConst{Value: false},
		Else:      tt.BoolConst{Value: true},
	}
	wantRoot := tt.If{Condition: tt.Var{Name: "condition"}, Then: notLeft, Else: notRight}
	if !reflect.DeepEqual(mapping.Root.Term, wantRoot) {
		t.Errorf("branch/jump/phi root = %#v, want %#v", mapping.Root.Term, wantRoot)
	}
	if mapping.Root.True == nil || mapping.Root.True.Next == nil || mapping.Root.False == nil || mapping.Root.False.Next == nil {
		t.Fatal("branch/jump/phi mapping does not contain both jump paths")
	}
	trueJoin := mapping.Root.True.Next
	falseJoin := mapping.Root.False.Next
	truePhi, trueOK := trueJoin.Values[cfg.phi.ID]
	falsePhi, falseOK := falseJoin.Values[cfg.phi.ID]
	if !trueOK || !falseOK {
		t.Fatal("path-specific join mappings are missing the phi result")
	}
	if !reflect.DeepEqual(truePhi.Term, notLeft) || !reflect.DeepEqual(falsePhi.Term, notRight) {
		t.Errorf("phi path terms = (%#v, %#v), want (%#v, %#v)", truePhi.Term, falsePhi.Term, notLeft, notRight)
	}
	refineRequireCanonicalBlock(t, mapping.Root)
	property := ssaextract.Property{Expected: wantRoot, Proof: tt.Proof{Kind: tt.ProofRefl}}
	if err := ssaextract.CheckSyntheticRefinement(cfg.fn, mapping.Entry, mapping, property); err != nil {
		t.Fatalf("CheckSyntheticRefinement(branch/jump/phi) error = %v", err)
	}

	t.Run("wrong incoming value", func(t *testing.T) {
		bad := refineCloneFunction(cfg.fn)
		phi := refineOnlyInstruction(t, bad, ir.OpPhi)
		rightValue := refineValueByID(t, bad, cfg.rightResult.ID)
		// The right-result instruction is defined only on the false path. Using
		// it as the true-path incoming value is structurally registered but
		// unavailable on that path.
		phi.Phi.Inputs[0].Value = rightValue
		if err := ir.ValidateFunction(bad); err != nil {
			t.Fatalf("wrong-incoming-value fixture is not structurally valid: %v", err)
		}
		_, err := ssaextract.Translate(bad, cfg.bindings())
		refineRequireErrorIs(t, err, ssaextract.ErrMapping)
	})

	t.Run("wrong path mapping", func(t *testing.T) {
		bad := refineCloneMapping(mapping)
		if bad.Root == nil || bad.Root.True == nil || bad.Root.True.Next == nil {
			t.Fatal("cloned mapping has no true join path")
		}
		value, ok := bad.Root.True.Next.Values[cfg.phi.ID]
		if !ok {
			t.Fatal("cloned true join mapping has no phi result")
		}
		value.Term = tt.Var{Name: "right"}
		bad.Root.True.Next.Values[cfg.phi.ID] = value
		err := ssaextract.CheckSyntheticRefinement(cfg.fn, mapping.Entry, bad, property)
		refineRequireErrorIs(t, err, ssaextract.ErrMapping)
	})

	t.Run("tampered inherited unused parameter", func(t *testing.T) {
		bad := refineCloneMapping(mapping)
		if bad.Root == nil || bad.Root.True == nil || bad.Root.True.Next == nil {
			t.Fatal("cloned mapping has no true join path")
		}
		join := bad.Root.True.Next
		value, ok := join.Values[cfg.right.ID]
		if !ok {
			t.Fatal("true join mapping has no inherited right parameter")
		}
		// The right parameter is available on this path but is not used by
		// the true-path phi or any later instruction. Its copied occurrence
		// must nevertheless be checked against its original parameter rule.
		value.Term = tt.BoolConst{Value: true}
		join.Values[cfg.right.ID] = value
		err := ssaextract.CheckSyntheticRefinement(cfg.fn, mapping.Entry, bad, property)
		refineRequireErrorIs(t, err, ssaextract.ErrMapping)
	})
}

func TestRefineRejectsUnsupportedAndMalformed(t *testing.T) {
	tests := []struct {
		name    string
		want    error
		fixture func() (*ir.Function, []ssaextract.ParameterBinding)
	}{
		{
			name: "arithmetic operation",
			want: ssaextract.ErrUnsupported,
			fixture: func() (*ir.Function, []ssaextract.ParameterBinding) {
				simple := refineNewSimpleFunction()
				simple.operation.Op = ir.OpAdd
				return simple.fn, simple.bindings()
			},
		},
		{
			name: "integer function",
			want: ssaextract.ErrUnsupported,
			fixture: func() (*ir.Function, []ssaextract.ParameterBinding) {
				fn, bindings := refineNewIntFunction()
				return fn, bindings
			},
		},
		{
			name: "non Boolean value",
			want: ssaextract.ErrUnsupported,
			fixture: func() (*ir.Function, []ssaextract.ParameterBinding) {
				simple := refineNewSimpleFunction()
				simple.fn.Values = append(simple.fn.Values, &ir.Value{
					ID: "integer-extra", Type: ir.TypeInt, Kind: ir.ValueConstant,
					Constant: &ir.Constant{Type: ir.TypeInt},
				})
				return simple.fn, simple.bindings()
			},
		},
		{
			name: "call operation",
			want: ssaextract.ErrUnsupported,
			fixture: func() (*ir.Function, []ssaextract.ParameterBinding) {
				simple := refineNewSimpleFunction()
				simple.operation.Op = ir.Op("call")
				simple.operation.Operands = nil
				return simple.fn, simple.bindings()
			},
		},
		{
			name: "unknown operation",
			want: ssaextract.ErrUnsupported,
			fixture: func() (*ir.Function, []ssaextract.ParameterBinding) {
				simple := refineNewSimpleFunction()
				simple.operation.Op = ir.Op("unknown-operation")
				return simple.fn, simple.bindings()
			},
		},
		{
			name: "cycle",
			want: ssaextract.ErrUnsupported,
			fixture: func() (*ir.Function, []ssaextract.ParameterBinding) {
				parameter := &ir.Value{ID: "loop-parameter", Type: ir.TypeBool, Kind: ir.ValueParameter}
				block := &ir.Block{ID: "loop"}
				block.Instructions = []*ir.Instruction{{Op: ir.OpJump}}
				block.Successors = []*ir.Block{block}
				fn := &ir.Function{
					ID: "example.com/refine.Loop", PackagePath: "example.com/refine", Name: "Loop",
					Signature: ir.Signature{Params: []ir.Type{ir.TypeBool}, Results: []ir.Type{ir.TypeBool}},
					Entry:     block, Blocks: []*ir.Block{block}, Values: []*ir.Value{parameter},
				}
				return fn, []ssaextract.ParameterBinding{{Value: parameter.ID, Name: "value"}}
			},
		},
		{
			name: "missing return",
			want: ssaextract.ErrMapping,
			fixture: func() (*ir.Function, []ssaextract.ParameterBinding) {
				simple := refineNewSimpleFunction()
				simple.fn.Values = simple.fn.Values[:2]
				simple.entry.Instructions = nil
				return simple.fn, simple.bindings()
			},
		},
		{
			name: "missing terminator",
			want: ssaextract.ErrMapping,
			fixture: func() (*ir.Function, []ssaextract.ParameterBinding) {
				simple := refineNewSimpleFunction()
				simple.entry.Instructions = []*ir.Instruction{simple.operation}
				return simple.fn, simple.bindings()
			},
		},
		{
			name: "unreachable block",
			want: ssaextract.ErrMapping,
			fixture: func() (*ir.Function, []ssaextract.ParameterBinding) {
				simple := refineNewSimpleFunction()
				extra := &ir.Block{ID: "unreachable", Instructions: []*ir.Instruction{{
					Op: ir.OpReturn, Operands: []*ir.Value{simple.left},
				}}}
				simple.fn.Blocks = append(simple.fn.Blocks, extra)
				return simple.fn, simple.bindings()
			},
		},
		{
			name: "duplicate phi input",
			want: ssaextract.ErrMapping,
			fixture: func() (*ir.Function, []ssaextract.ParameterBinding) {
				cfg := refineNewCFG()
				cfg.phiInstruction.Phi.Inputs = append(cfg.phiInstruction.Phi.Inputs, cfg.phiInstruction.Phi.Inputs[0])
				return cfg.fn, cfg.bindings()
			},
		},
		{
			name: "missing phi input",
			want: ssaextract.ErrMapping,
			fixture: func() (*ir.Function, []ssaextract.ParameterBinding) {
				cfg := refineNewCFG()
				cfg.phiInstruction.Phi.Inputs = cfg.phiInstruction.Phi.Inputs[:1]
				return cfg.fn, cfg.bindings()
			},
		},
		{
			name: "multiple results",
			want: ssaextract.ErrUnsupported,
			fixture: func() (*ir.Function, []ssaextract.ParameterBinding) {
				simple := refineNewSimpleFunction()
				simple.fn.Signature.Results = []ir.Type{ir.TypeBool, ir.TypeBool}
				return simple.fn, simple.bindings()
			},
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fn, bindings := test.fixture()
			if err := ir.ValidateFunction(fn); err != nil {
				t.Fatalf("test fixture is not structurally valid: %v", err)
			}
			_, err := ssaextract.Translate(fn, bindings)
			refineRequireErrorIs(t, err, test.want)
		})
	}
}

func TestRefineCertificateCheckerRejectsInvalidCFG(t *testing.T) {
	tests := []struct {
		name   string
		want   error
		mutate func(*testing.T, *ir.Function)
	}{
		{
			name: "cycle",
			want: ssaextract.ErrUnsupported,
			mutate: func(t *testing.T, fn *ir.Function) {
				terminator := refineOnlyInstruction(t, fn, ir.OpReturn)
				terminator.Op = ir.OpJump
				terminator.Operands = nil
				fn.Entry.Successors = []*ir.Block{fn.Entry}
			},
		},
		{
			name: "unreachable block",
			want: ssaextract.ErrMapping,
			mutate: func(t *testing.T, fn *ir.Function) {
				result := refineOnlyInstruction(t, fn, ir.OpReturn).Operands[0]
				fn.Blocks = append(fn.Blocks, &ir.Block{
					ID: "checker-unreachable",
					Instructions: []*ir.Instruction{{
						Op: ir.OpReturn, Operands: []*ir.Value{result},
					}},
				})
			},
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			refineRequireDirectCheckerRejection(t, test.want, test.mutate)
		})
	}
}

func TestRefineCertificateCheckerRejectsInvalidOperations(t *testing.T) {
	tests := []struct {
		name   string
		want   error
		mutate func(*testing.T, *ir.Function)
	}{
		{
			name: "unsupported arithmetic operation",
			want: ssaextract.ErrUnsupported,
			mutate: func(t *testing.T, fn *ir.Function) {
				refineOnlyInstruction(t, fn, ir.OpReturn).Op = ir.OpAdd
			},
		},
		{
			name: "unknown operation",
			want: ssaextract.ErrUnsupported,
			mutate: func(t *testing.T, fn *ir.Function) {
				refineOnlyInstruction(t, fn, ir.OpReturn).Op = ir.Op("checker-unknown")
			},
		},
		{
			name: "malformed pure operation",
			want: ssaextract.ErrMapping,
			mutate: func(t *testing.T, fn *ir.Function) {
				operation := refineOnlyInstruction(t, fn, ir.OpAnd)
				operation.Operands = operation.Operands[:1]
			},
		},
		{
			name: "malformed return",
			want: ssaextract.ErrMapping,
			mutate: func(t *testing.T, fn *ir.Function) {
				refineOnlyInstruction(t, fn, ir.OpReturn).Operands = nil
			},
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			refineRequireDirectCheckerRejection(t, test.want, test.mutate)
		})
	}
}

func refineRequireDirectCheckerRejection(t *testing.T, want error, mutate func(*testing.T, *ir.Function)) {
	t.Helper()
	simple := refineNewSimpleFunction()
	mapping, err := ssaextract.Translate(simple.fn, simple.bindings())
	if err != nil {
		t.Fatalf("Translate(valid function) error = %v", err)
	}
	property := ssaextract.Property{Expected: mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
	if err := ssaextract.CheckSyntheticRefinement(simple.fn, mapping.Entry, mapping, property); err != nil {
		t.Fatalf("CheckSyntheticRefinement(valid function) error = %v", err)
	}

	mutated := refineCloneFunction(simple.fn)
	mutate(t, mutated)
	if err := ir.ValidateFunction(mutated); err != nil {
		t.Fatalf("mutated test fixture is not structurally valid: %v", err)
	}

	// Deliberately retain the certificate for the original valid IR. In
	// particular, do not Translate the mutated function: these subtests must
	// exercise CheckSyntheticRefinement's own validation and rule checking.
	err = ssaextract.CheckSyntheticRefinement(mutated, mapping.Entry, mapping, property)
	refineRequireErrorIs(t, err, want)
}

func TestRefineAllowTampering(t *testing.T) {
	fixture := refineLoadGuardFixture(t)
	activeID := fixture.active.ID

	tests := []struct {
		name   string
		want   error
		mutate func(*ir.Function, *ssaextract.Entrypoint, *ssaextract.Mapping, *ssaextract.Property)
	}{
		{name: "function source path", want: ssaextract.ErrIdentity, mutate: func(fn *ir.Function, _ *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			fn.Source.Path += ".tampered"
		}},
		{name: "function source hash", want: ssaextract.ErrIdentity, mutate: func(fn *ir.Function, _ *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			fn.Source.SHA256[0] ^= 0xff
		}},
		{name: "want source path", want: ssaextract.ErrIdentity, mutate: func(_ *ir.Function, want *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			want.Source.Path += ".tampered"
		}},
		{name: "want source hash", want: ssaextract.ErrIdentity, mutate: func(_ *ir.Function, want *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			want.Source.SHA256[0] ^= 0xff
		}},
		{name: "mapping entry source path", want: ssaextract.ErrMapping, mutate: func(_ *ir.Function, _ *ssaextract.Entrypoint, mapping *ssaextract.Mapping, _ *ssaextract.Property) {
			mapping.Entry.Source.Path += ".tampered"
		}},
		{name: "mapping entry source hash", want: ssaextract.ErrMapping, mutate: func(_ *ir.Function, _ *ssaextract.Entrypoint, mapping *ssaextract.Mapping, _ *ssaextract.Property) {
			mapping.Entry.Source.SHA256[0] ^= 0xff
		}},
		{name: "entry package", want: ssaextract.ErrIdentity, mutate: func(fn *ir.Function, _ *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			fn.PackagePath = "example.com/tampered"
		}},
		{name: "entry name", want: ssaextract.ErrIdentity, mutate: func(fn *ir.Function, _ *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			fn.Name = "NotAllow"
		}},
		{name: "entry ID", want: ssaextract.ErrIdentity, mutate: func(fn *ir.Function, _ *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			fn.ID = "example.com/tampered.Allow"
		}},
		{name: "entry signature", want: ssaextract.ErrIdentity, mutate: func(fn *ir.Function, _ *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			fn.Signature.Params[0] = ir.TypeInt
		}},
		{name: "entry position", want: ssaextract.ErrIdentity, mutate: func(fn *ir.Function, _ *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			fn.Position.Line++
		}},
		{name: "want entry package", want: ssaextract.ErrIdentity, mutate: func(_ *ir.Function, want *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			want.PackagePath = "example.com/tampered"
		}},
		{name: "want entry name", want: ssaextract.ErrIdentity, mutate: func(_ *ir.Function, want *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			want.Name = "NotAllow"
		}},
		{name: "want entry ID", want: ssaextract.ErrIdentity, mutate: func(_ *ir.Function, want *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			want.ID = "example.com/tampered.Allow"
		}},
		{name: "want entry signature", want: ssaextract.ErrIdentity, mutate: func(_ *ir.Function, want *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			want.Signature.Results = []ir.Type{ir.TypeBool, ir.TypeBool}
		}},
		{name: "want entry position", want: ssaextract.ErrIdentity, mutate: func(_ *ir.Function, want *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			want.Position.Column++
		}},
		{name: "entry b0", want: ssaextract.ErrMapping, mutate: func(fn *ir.Function, _ *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			fn.Entry.ID = "tampered-entry"
		}},
		{name: "want parameter order", want: ssaextract.ErrIdentity, mutate: func(_ *ir.Function, want *ssaextract.Entrypoint, _ *ssaextract.Mapping, _ *ssaextract.Property) {
			want.Params[0], want.Params[1] = want.Params[1], want.Params[0]
		}},
		{name: "mapping parameter order", want: ssaextract.ErrMapping, mutate: func(_ *ir.Function, _ *ssaextract.Entrypoint, mapping *ssaextract.Mapping, _ *ssaextract.Property) {
			mapping.Entry.Params[0], mapping.Entry.Params[1] = mapping.Entry.Params[1], mapping.Entry.Params[0]
		}},
		{name: "mapping entry", want: ssaextract.ErrMapping, mutate: func(_ *ir.Function, _ *ssaextract.Entrypoint, mapping *ssaextract.Mapping, _ *ssaextract.Property) {
			mapping.Entry.Name = "NotAllow"
		}},
		{name: "mapping value", want: ssaextract.ErrMapping, mutate: func(_ *ir.Function, _ *ssaextract.Entrypoint, mapping *ssaextract.Mapping, _ *ssaextract.Property) {
			value := mapping.Root.Values[activeID]
			value.Term = tt.BoolConst{Value: true}
			mapping.Root.Values[activeID] = value
		}},
		{name: "mapping value proof", want: ssaextract.ErrMapping, mutate: func(_ *ir.Function, _ *ssaextract.Entrypoint, mapping *ssaextract.Mapping, _ *ssaextract.Property) {
			value := mapping.Root.Values[activeID]
			value.Proof = tt.Proof{Kind: tt.ProofInvalid}
			mapping.Root.Values[activeID] = value
		}},
		{name: "mapping root", want: ssaextract.ErrMapping, mutate: func(_ *ir.Function, _ *ssaextract.Entrypoint, mapping *ssaextract.Mapping, _ *ssaextract.Property) {
			mapping.Root.Term = tt.Var{Name: "active"}
		}},
		{name: "mapping terminator", want: ssaextract.ErrMapping, mutate: func(_ *ir.Function, _ *ssaextract.Entrypoint, mapping *ssaextract.Mapping, _ *ssaextract.Property) {
			mapping.Root.False.Term = tt.BoolConst{Value: false}
		}},
		{name: "mapping root proof", want: ssaextract.ErrMapping, mutate: func(_ *ir.Function, _ *ssaextract.Entrypoint, mapping *ssaextract.Mapping, _ *ssaextract.Property) {
			mapping.Root.Proof = tt.Proof{Kind: tt.ProofInvalid}
		}},
		{name: "mapping successor", want: ssaextract.ErrMapping, mutate: func(_ *ir.Function, _ *ssaextract.Entrypoint, mapping *ssaextract.Mapping, _ *ssaextract.Property) {
			mapping.Root.True, mapping.Root.False = mapping.Root.False, mapping.Root.True
		}},
		{name: "wrong expected term", want: ssaextract.ErrMapping, mutate: func(_ *ir.Function, _ *ssaextract.Entrypoint, _ *ssaextract.Mapping, property *ssaextract.Property) {
			property.Expected = tt.BoolConst{Value: true}
			property.Proof = tt.Proof{Kind: tt.ProofRefl}
		}},
		{name: "wrong expected proof", want: ssaextract.ErrMapping, mutate: func(_ *ir.Function, _ *ssaextract.Entrypoint, _ *ssaextract.Mapping, property *ssaextract.Property) {
			property.Proof = tt.Proof{Kind: tt.ProofRefl}
		}},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fn := refineCloneFunction(fixture.fn)
			want := refineCloneEntrypoint(fixture.want)
			mapping := refineCloneMapping(fixture.mapping)
			property := refineCloneProperty(fixture.property)
			test.mutate(fn, &want, mapping, &property)
			err := ssaextract.CheckRefinement(fn, want, mapping, property)
			refineRequireErrorIs(t, err, test.want)
		})
	}
}

func TestRefineRejectsConsistentNonGuardIdentity(t *testing.T) {
	fixture := refineLoadGuardFixture(t)

	// Change only the in-memory identity metadata. The function, want, and
	// mapping entrypoint must all move together to a non-guard identity while
	// retaining the original production source and position.
	refineRequireBothReject(t, fixture, func(cloned *refineGuardFixture) {
		const (
			packagePath = "example.com/tampered"
			name        = "NotAllow"
			id          = packagePath + "." + name
		)
		cloned.fn.PackagePath = packagePath
		cloned.fn.Name = name
		cloned.fn.ID = id
		cloned.want.PackagePath = packagePath
		cloned.want.Name = name
		cloned.want.ID = id
		cloned.mapping.Entry.PackagePath = packagePath
		cloned.mapping.Entry.Name = name
		cloned.mapping.Entry.ID = id
	})
}

func TestRefineRejectsCoordinatedNonGuardIdentityWithErasedSource(t *testing.T) {
	fixture := refineLoadGuardFixture(t)
	erasedPath := filepath.Join(t.TempDir(), "erased", "guard.go")

	// Move every entrypoint representation to the same non-guard identity and
	// erased source path. Nonempty metadata naming a missing file is invalid,
	// not synthetic IR, and both refinement entrypoints must reject it.
	refineRequireBothReject(t, fixture, func(cloned *refineGuardFixture) {
		const (
			packagePath = "example.com/tampered"
			name        = "NotAllow"
			id          = packagePath + "." + name
		)
		cloned.fn.PackagePath = packagePath
		cloned.fn.Name = name
		cloned.fn.ID = id
		cloned.fn.Source.Path = erasedPath
		cloned.fn.Position.File = erasedPath
		cloned.want.PackagePath = packagePath
		cloned.want.Name = name
		cloned.want.ID = id
		cloned.want.Source.Path = erasedPath
		cloned.want.Position.File = erasedPath
		cloned.mapping.Entry.PackagePath = packagePath
		cloned.mapping.Entry.Name = name
		cloned.mapping.Entry.ID = id
		cloned.mapping.Entry.Source.Path = erasedPath
		cloned.mapping.Entry.Position.File = erasedPath
	})
}

func TestRefineRejectsCoordinatedFullyErasedIdentity(t *testing.T) {
	fixture := refineLoadGuardFixture(t)

	// Fully erased source and position metadata describe synthetic IR, not a
	// production proof claim. The standard APIs must still reject the
	// coordinated identity erasure rather than retaining a synthetic exception.
	refineRequireBothReject(t, fixture, func(cloned *refineGuardFixture) {
		cloned.fn.PackagePath = ""
		cloned.fn.Name = ""
		cloned.fn.ID = ""
		cloned.fn.Source = ir.SourceFile{}
		cloned.fn.Position = ir.SourcePos{}
		cloned.want.PackagePath = ""
		cloned.want.Name = ""
		cloned.want.ID = ""
		cloned.want.Source = ir.SourceFile{}
		cloned.want.Position = ir.SourcePos{}
		cloned.mapping.Entry.PackagePath = ""
		cloned.mapping.Entry.Name = ""
		cloned.mapping.Entry.ID = ""
		cloned.mapping.Entry.Source = ir.SourceFile{}
		cloned.mapping.Entry.Position = ir.SourcePos{}
	})
}

type refineProductionRegression struct {
	fn          *ir.Function
	want        ssaextract.Entrypoint
	mapping     *ssaextract.Mapping
	bindings    []ssaextract.ParameterBinding
	independent ssaextract.Property
	direct      func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
}

func refineProductionRegressionFixtures(t *testing.T) []refineProductionRegression {
	t.Helper()
	fsm := refineLoadFSMFixture(t)
	guard := refineLoadGuardFixture(t)
	branchFn, err := ssaextract.LoadAndExtract("github.com/DustinEwan/GoTT/examples/branch", "Toggle")
	if err != nil {
		t.Fatalf("LoadAndExtract(Toggle): %v", err)
	}
	var parameters []*ir.Value
	for _, value := range branchFn.Values {
		if value.Kind == ir.ValueParameter {
			parameters = append(parameters, value)
		}
	}
	if len(parameters) != 2 {
		t.Fatalf("Toggle parameter count = %d, want 2", len(parameters))
	}
	branchBindings := []ssaextract.ParameterBinding{
		{Value: parameters[0].ID, Name: "condition"},
		{Value: parameters[1].ID, Name: "value"},
	}
	branchMapping, err := ssaextract.Translate(branchFn, branchBindings)
	if err != nil {
		t.Fatalf("Translate(Toggle): %v", err)
	}
	branchIndependent := ssaextract.Property{Expected: branchproof.ExpectedTerm(), Proof: branchproof.ToggleCertificate()}
	if err := ssaextract.CheckBranchRefinement(branchFn, branchMapping.Entry, branchMapping, branchIndependent); err != nil {
		t.Fatalf("initial pinned Toggle refinement: %v", err)
	}
	return []refineProductionRegression{
		{
			fn: fsm.fn, want: fsm.want, mapping: fsm.mapping,
			bindings: append([]ssaextract.ParameterBinding(nil), fsm.want.Params...), independent: fsm.property,
			direct: ssaextract.CheckFSMRefinement,
		},
		{
			fn: branchFn, want: branchMapping.Entry, mapping: branchMapping, bindings: branchBindings,
			independent: branchIndependent, direct: ssaextract.CheckBranchRefinement,
		},
		{
			fn: guard.fn, want: guard.want, mapping: guard.mapping,
			bindings: append([]ssaextract.ParameterBinding(nil), guard.want.Params...), independent: guard.property,
			direct: ssaextract.CheckAllowRefinement,
		},
	}
}

func refineFreshProductionRegression(base refineProductionRegression) refineProductionRegression {
	return refineProductionRegression{
		fn: refineCloneFunction(base.fn), want: refineCloneEntrypoint(base.want),
		mapping:     refineCloneMapping(base.mapping),
		bindings:    append([]ssaextract.ParameterBinding(nil), base.bindings...),
		independent: refineCloneProperty(base.independent), direct: base.direct,
	}
}

func refineRenameProductionRegressionIDs(fn *ir.Function, bindings []ssaextract.ParameterBinding) {
	valueIDs := make(map[ir.ValueID]ir.ValueID, len(fn.Values))
	for _, value := range fn.Values {
		oldID := value.ID
		value.ID = ir.ValueID("renamed-" + string(oldID))
		valueIDs[oldID] = value.ID
	}
	for i := range bindings {
		if renamed, ok := valueIDs[bindings[i].Value]; ok {
			bindings[i].Value = renamed
		}
	}
	for _, block := range fn.Blocks {
		block.ID = ir.BlockID("renamed-" + string(block.ID))
	}
}

func refineRenameProductionRegressionValueIDs(fn *ir.Function, bindings []ssaextract.ParameterBinding) {
	valueIDs := make(map[ir.ValueID]ir.ValueID, len(fn.Values))
	for _, value := range fn.Values {
		oldID := value.ID
		value.ID = ir.ValueID("source-retained-renamed-" + string(oldID))
		valueIDs[oldID] = value.ID
	}
	for i := range bindings {
		bindings[i].Value = valueIDs[bindings[i].Value]
	}
}

func TestRefineSourceRetainedPinnedStoredSequences(t *testing.T) {
	type mutation struct {
		name    string
		detail  string
		applies func(string) bool
		mutate  func(*testing.T, *refineProductionRegression)
	}
	mutations := []mutation{
		{
			name:   "reversed phi inputs",
			detail: "phi input order differs from fresh extraction",
			applies: func(shape string) bool {
				return shape == "Step" || shape == "Toggle"
			},
			mutate: func(t *testing.T, cloned *refineProductionRegression) {
				reversed := 0
				for _, block := range cloned.fn.Blocks {
					for _, instruction := range block.Instructions {
						if instruction.Op != ir.OpPhi {
							continue
						}
						if len(instruction.Phi.Inputs) != 2 {
							t.Fatalf("%s phi has %d inputs, want 2", cloned.fn.Name, len(instruction.Phi.Inputs))
						}
						instruction.Phi.Inputs[0], instruction.Phi.Inputs[1] = instruction.Phi.Inputs[1], instruction.Phi.Inputs[0]
						reversed++
					}
				}
				if reversed != 1 {
					t.Fatalf("%s reversed %d phis, want exactly 1", cloned.fn.Name, reversed)
				}
			},
		},
		{
			name:   "non-parameter value reorder",
			detail: "fn.Values sequence differs from fresh extraction",
			mutate: func(t *testing.T, cloned *refineProductionRegression) {
				index := -1
				for i, value := range cloned.fn.Values {
					if value.Kind != ir.ValueParameter {
						index = i
						break
					}
				}
				if index != 2 {
					t.Fatalf("%s first non-parameter index = %d, want fresh-extraction index 2", cloned.fn.Name, index)
				}
				value := cloned.fn.Values[index]
				for i := index; i > 1; i-- {
					cloned.fn.Values[i] = cloned.fn.Values[i-1]
				}
				cloned.fn.Values[1] = value
			},
		},
		{
			name:   "consistent value-only ID renaming",
			detail: "fn.Values sequence differs from fresh extraction",
			mutate: func(_ *testing.T, cloned *refineProductionRegression) {
				refineRenameProductionRegressionValueIDs(cloned.fn, cloned.bindings)
			},
		},
		{
			name:   "reversed Guard block storage",
			detail: "Allow stored block sequence differs from fresh extraction",
			applies: func(shape string) bool {
				return shape == "Allow"
			},
			mutate: func(t *testing.T, cloned *refineProductionRegression) {
				for left, right := 0, len(cloned.fn.Blocks)-1; left < right; left, right = left+1, right-1 {
					cloned.fn.Blocks[left], cloned.fn.Blocks[right] = cloned.fn.Blocks[right], cloned.fn.Blocks[left]
				}
				if cloned.fn.Blocks[0] == cloned.fn.Entry {
					t.Fatal("Guard block reversal did not move the entry out of stored index zero")
				}
			},
		},
		{
			name:   "renamed Guard non-entry block IDs",
			detail: "Allow stored block sequence differs from fresh extraction",
			applies: func(shape string) bool {
				return shape == "Allow"
			},
			mutate: func(t *testing.T, cloned *refineProductionRegression) {
				renamed := 0
				for _, block := range cloned.fn.Blocks {
					if block == cloned.fn.Entry {
						continue
					}
					block.ID = ir.BlockID("source-retained-renamed-" + string(block.ID))
					renamed++
				}
				if renamed != 2 {
					t.Fatalf("Guard renamed %d non-entry blocks, want 2", renamed)
				}
			},
		},
	}

	type check struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}
	for _, base := range refineProductionRegressionFixtures(t) {
		checks := []check{
			{name: "CheckRefinement", check: ssaextract.CheckRefinement},
			{name: "CheckSyntheticRefinement", check: ssaextract.CheckSyntheticRefinement},
			{name: "direct", check: base.direct},
		}
		for _, check := range checks {
			t.Run(base.fn.Name+"/exact/"+check.name, func(t *testing.T) {
				cloned := refineFreshProductionRegression(base)
				mapping, err := ssaextract.Translate(cloned.fn, cloned.bindings)
				if err != nil {
					t.Fatalf("Translate(exact deep copy): %v", err)
				}
				cloned.mapping, cloned.want = mapping, mapping.Entry
				if err := check.check(cloned.fn, cloned.want, cloned.mapping, cloned.independent); err != nil {
					t.Fatalf("source-retained exact pinned refinement: %v", err)
				}
			})
		}
		for _, mutation := range mutations {
			if mutation.applies != nil && !mutation.applies(base.fn.Name) {
				continue
			}
			for _, check := range checks {
				t.Run(base.fn.Name+"/"+mutation.name+"/"+check.name, func(t *testing.T) {
					cloned := refineFreshProductionRegression(base)
					mutation.mutate(t, &cloned)
					if err := ir.ValidateFunction(cloned.fn); err != nil {
						t.Fatalf("mutated function is not structurally valid: %v", err)
					}
					parameters := refineParameterValues(cloned.fn)
					if len(parameters) != len(cloned.bindings) {
						t.Fatalf("parameter count = %d, want %d", len(parameters), len(cloned.bindings))
					}
					for i := range parameters {
						if parameters[i].ID != cloned.bindings[i].Value {
							t.Fatalf("source-bound parameter order changed at index %d", i)
						}
					}

					// Retranslate after every semantic permutation/renaming. The
					// fresh mapping and entrypoint therefore cannot fail earlier
					// because they describe the original stored IDs or paths.
					mapping, err := ssaextract.Translate(cloned.fn, cloned.bindings)
					if err != nil {
						t.Fatalf("Translate(mutated equivalent function): %v", err)
					}
					cloned.mapping, cloned.want = mapping, mapping.Entry
					err = check.check(cloned.fn, cloned.want, cloned.mapping, cloned.independent)
					refineRequireErrorIs(t, err, ssaextract.ErrMapping)
					if !strings.Contains(err.Error(), mutation.detail) {
						t.Fatalf("error = %v, want pinned sequence detail %q", err, mutation.detail)
					}
				})
			}
		}
	}
}

func TestRefineErasedProductionShapesStayPinnedAcrossRetranslation(t *testing.T) {
	mutations := []struct {
		name        string
		mutate      func(*ir.Function, []ssaextract.ParameterBinding)
		independent bool
	}{
		{name: "exact", independent: true},
		{name: "block swap", independent: true, mutate: func(fn *ir.Function, _ []ssaextract.ParameterBinding) {
			fn.Blocks[0], fn.Blocks[len(fn.Blocks)-1] = fn.Blocks[len(fn.Blocks)-1], fn.Blocks[0]
		}},
		{name: "parameter reversal and bindings", independent: true, mutate: func(fn *ir.Function, bindings []ssaextract.ParameterBinding) {
			for left, right := 0, len(fn.Values)-1; left < right; left, right = left+1, right-1 {
				fn.Values[left], fn.Values[right] = fn.Values[right], fn.Values[left]
			}
			for left, right := 0, len(bindings)-1; left < right; left, right = left+1, right-1 {
				bindings[left], bindings[right] = bindings[right], bindings[left]
			}
		}},
		{name: "ID renaming and block swap", independent: true, mutate: func(fn *ir.Function, bindings []ssaextract.ParameterBinding) {
			refineRenameProductionRegressionIDs(fn, bindings)
			fn.Blocks[0], fn.Blocks[len(fn.Blocks)-1] = fn.Blocks[len(fn.Blocks)-1], fn.Blocks[0]
		}},
		{name: "successor permutation", mutate: func(fn *ir.Function, _ []ssaextract.ParameterBinding) {
			fn.Entry.Successors[0], fn.Entry.Successors[1] = fn.Entry.Successors[1], fn.Entry.Successors[0]
		}},
		{name: "phi input permutation", independent: true, mutate: func(fn *ir.Function, _ []ssaextract.ParameterBinding) {
			for _, block := range fn.Blocks {
				for _, instruction := range block.Instructions {
					if instruction.Op == ir.OpPhi {
						instruction.Phi.Inputs[0], instruction.Phi.Inputs[1] = instruction.Phi.Inputs[1], instruction.Phi.Inputs[0]
					}
				}
			}
		}},
	}

	for _, base := range refineProductionRegressionFixtures(t) {
		for _, mutation := range mutations {
			for _, propertyKind := range []string{"self", "independent"} {
				if propertyKind == "independent" && !mutation.independent {
					continue
				}
				for _, api := range []struct {
					name  string
					check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
				}{
					{name: "generic", check: ssaextract.CheckRefinement},
					{name: "synthetic", check: ssaextract.CheckSyntheticRefinement},
					{name: "direct", check: base.direct},
				} {
					t.Run(base.fn.Name+"/"+mutation.name+"/"+propertyKind+"/"+api.name, func(t *testing.T) {
						cloned := refineFreshProductionRegression(base)
						if mutation.mutate != nil {
							mutation.mutate(cloned.fn, cloned.bindings)
						}
						mapping, err := ssaextract.Translate(cloned.fn, cloned.bindings)
						if err != nil {
							t.Fatalf("retranslate permuted production function: %v", err)
						}
						cloned.mapping = mapping
						cloned.want = mapping.Entry

						// Erase every source/position/identity claim after the
						// deep copy and coordinated retranslation.
						cloned.fn.PackagePath, cloned.fn.Name, cloned.fn.ID = "", "", ""
						cloned.fn.Source, cloned.fn.Position = ir.SourceFile{}, ir.SourcePos{}
						refineClearNestedSourceMetadata(cloned.fn)
						for _, entry := range []*ssaextract.Entrypoint{&cloned.want, &cloned.mapping.Entry} {
							entry.PackagePath, entry.Name, entry.ID = "", "", ""
							entry.Source, entry.Position = ir.SourceFile{}, ir.SourcePos{}
						}
						property := ssaextract.Property{Expected: cloned.mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
						if propertyKind == "independent" {
							property = cloned.independent
						}
						refineRequireErrorIs(t, api.check(cloned.fn, cloned.want, cloned.mapping, property), ssaextract.ErrIdentity)
					})
				}
			}
		}
	}
}

func TestRefineSyntheticPartialGuardIdentityFailsClosed(t *testing.T) {
	fixture := refineLoadGuardFixture(t)
	eraseProvenance := func(cloned *refineGuardFixture) {
		cloned.fn.Source = ir.SourceFile{}
		cloned.fn.Position = ir.SourcePos{}
		refineClearNestedSourceMetadata(cloned.fn)
		for _, entry := range []*ssaextract.Entrypoint{&cloned.want, &cloned.mapping.Entry} {
			entry.Source = ir.SourceFile{}
			entry.Position = ir.SourcePos{}
		}
	}
	setIdentity := func(cloned *refineGuardFixture, packagePath, name, id string) {
		cloned.fn.PackagePath, cloned.fn.Name, cloned.fn.ID = packagePath, name, id
		for _, entry := range []*ssaextract.Entrypoint{&cloned.want, &cloned.mapping.Entry} {
			entry.PackagePath, entry.Name, entry.ID = packagePath, name, id
		}
	}

	tests := []struct {
		name     string
		identity ssaextract.Entrypoint
	}{
		{name: "package path only", identity: ssaextract.Entrypoint{PackagePath: refineGuardPackage}},
		{name: "name only", identity: ssaextract.Entrypoint{Name: "Allow"}},
		{name: "function ID only", identity: ssaextract.Entrypoint{ID: refineGuardID}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			cloned := refineFreshGuardFixture(t, fixture)
			eraseProvenance(&cloned)
			// Coordinate the same incomplete production claim across fn, want,
			// and mapping.Entry. A generic synthetic fallback would otherwise
			// accept the root-term self-property below.
			setIdentity(&cloned, test.identity.PackagePath, test.identity.Name, test.identity.ID)
			property := ssaextract.Property{
				Expected: cloned.mapping.Root.Term,
				Proof:    tt.Proof{Kind: tt.ProofRefl},
			}
			err := ssaextract.CheckSyntheticRefinement(cloned.fn, cloned.want, cloned.mapping, property)
			refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
		})
	}

	t.Run("non-production metadata-free control", func(t *testing.T) {
		cloned := refineFreshGuardFixture(t, fixture)
		eraseProvenance(&cloned)
		setIdentity(&cloned, "example.com/synthetic", "NotAllow", "example.com/synthetic.NotAllow")
		refineRetranslateGuardNonProduction(t, &cloned)
		property := ssaextract.Property{
			Expected: cloned.mapping.Root.Term,
			Proof:    tt.Proof{Kind: tt.ProofRefl},
		}
		if err := ssaextract.CheckSyntheticRefinement(cloned.fn, cloned.want, cloned.mapping, property); err != nil {
			t.Fatalf("non-production metadata-free synthetic refinement error = %v", err)
		}
	})
}

func TestRefineSyntheticExceptionUsesWholeInputMetadata(t *testing.T) {
	fixture := refineLoadGuardFixture(t)
	tests := []struct {
		name   string
		retain func(*refineGuardFixture)
		want   error
	}{
		{
			name: "value only",
			retain: func(cloned *refineGuardFixture) {
				refineClearNestedSourceMetadata(cloned.fn)
				cloned.fn.Values[0].Source = ir.SourcePos{File: "retained-value.go", Line: 1, Column: 1}
			},
			want: ssaextract.ErrIdentity,
		},
		{
			name: "instruction only",
			retain: func(cloned *refineGuardFixture) {
				refineClearNestedSourceMetadata(cloned.fn)
				cloned.fn.Entry.Instructions[0].Source = ir.SourcePos{File: "retained-instruction.go", Line: 2, Column: 1}
			},
			want: ssaextract.ErrIdentity,
		},
		{
			name: "fully erased positive control",
			retain: func(cloned *refineGuardFixture) {
				refineClearNestedSourceMetadata(cloned.fn)
			},
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			cloned := refineFreshGuardFixture(t, fixture)
			const (
				packagePath = "example.com/refine/erased"
				name        = "NotAllow"
				id          = packagePath + "." + name
			)
			cloned.fn.PackagePath = packagePath
			cloned.fn.Name = name
			cloned.fn.ID = id
			cloned.fn.Source = ir.SourceFile{}
			cloned.fn.Position = ir.SourcePos{}
			for _, entry := range []*ssaextract.Entrypoint{&cloned.want, &cloned.mapping.Entry} {
				entry.PackagePath = packagePath
				entry.Name = name
				entry.ID = id
				entry.Source = ir.SourceFile{}
				entry.Position = ir.SourcePos{}
			}
			test.retain(&cloned)
			if test.want == nil {
				// Keep the positive control genuinely non-production. An exact
				// Allow CFG is now deliberately pinned even after erasure.
				refineRetranslateGuardNonProduction(t, &cloned)
			}

			// A self-property is acceptable only after successful non-pinned
			// source-backed generic validation or the metadata-free synthetic
			// exception. Retained incomplete provenance is rejected.
			property := ssaextract.Property{
				Expected: cloned.mapping.Root.Term,
				Proof:    tt.Proof{Kind: tt.ProofRefl},
			}
			err := ssaextract.CheckSyntheticRefinement(cloned.fn, cloned.want, cloned.mapping, property)
			if test.want == nil {
				if err != nil {
					t.Fatalf("fully erased synthetic refinement error = %v", err)
				}
				return
			}
			refineRequireErrorIs(t, err, test.want)
		})
	}
}

func TestRefineSyntheticNestedProvenanceRequiresSourceIdentity(t *testing.T) {
	simple := refineNewSimpleFunction()
	mapping, err := ssaextract.Translate(simple.fn, simple.bindings())
	if err != nil {
		t.Fatalf("Translate(metadata-free function) error = %v", err)
	}
	property := ssaextract.Property{Expected: mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
	if err := ssaextract.CheckSyntheticRefinement(simple.fn, mapping.Entry, mapping, property); err != nil {
		t.Fatalf("fully erased non-FSM positive control error = %v", err)
	}

	// The entrypoint remains completely erased, but one retained instruction
	// position must prevent the synthetic exception from bypassing validation.
	simple.operation.Source = ir.SourcePos{File: "retained-nested.go", Line: 2, Column: 1}
	err = ssaextract.CheckSyntheticRefinement(simple.fn, mapping.Entry, mapping, property)
	refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
}

func TestRefineSyntheticMetadataFreeAmbiguousGraphRemainsPermitted(t *testing.T) {
	// Two identical, unused Not instructions have no operand or result edge
	// that can distinguish them. With completely erased metadata they are a
	// genuinely ambiguous structural bijection, which is precisely the
	// documented metadata-free synthetic exception.
	parameter := &ir.Value{ID: "ambiguous-parameter", Type: ir.TypeBool, Kind: ir.ValueParameter}
	firstResult := &ir.Value{ID: "ambiguous-first", Type: ir.TypeBool, Kind: ir.ValueInstruction}
	secondResult := &ir.Value{ID: "ambiguous-second", Type: ir.TypeBool, Kind: ir.ValueInstruction}
	firstNot := &ir.Instruction{Op: ir.OpNot, Result: firstResult, Operands: []*ir.Value{parameter}}
	secondNot := &ir.Instruction{Op: ir.OpNot, Result: secondResult, Operands: []*ir.Value{parameter}}
	returnInstruction := &ir.Instruction{Op: ir.OpReturn, Operands: []*ir.Value{parameter}}
	entry := &ir.Block{ID: "ambiguous-entry", Instructions: []*ir.Instruction{firstNot, secondNot, returnInstruction}}
	fn := &ir.Function{
		ID: "example.com/refine.Ambiguous", PackagePath: "example.com/refine", Name: "Ambiguous",
		Signature: ir.Signature{Params: []ir.Type{ir.TypeBool}, Results: []ir.Type{ir.TypeBool}},
		Source:    ir.SourceFile{}, Position: ir.SourcePos{},
		Entry: entry, Blocks: []*ir.Block{entry},
		Values: []*ir.Value{parameter, firstResult, secondResult},
	}
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatalf("ValidateFunction(ambiguous synthetic control): %v", err)
	}
	bindings := []ssaextract.ParameterBinding{{Value: parameter.ID, Name: "flag"}}
	mapping, err := ssaextract.Translate(fn, bindings)
	if err != nil {
		t.Fatalf("Translate(ambiguous synthetic control): %v", err)
	}
	property := ssaextract.Property{Expected: mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
	if err := ssaextract.CheckSyntheticRefinement(fn, mapping.Entry, mapping, property); err != nil {
		t.Fatalf("metadata-free synthetic ambiguity was not permitted: %v", err)
	}
	// The same graph is not source-backed: generic validation must not use
	// the synthetic exception to bypass source identity.
	err = ssaextract.CheckRefinement(fn, mapping.Entry, mapping, property)
	refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
}

func TestRefineRejectsCoordinatedNonGuardIdentityWithPartialPosition(t *testing.T) {
	fixture := refineLoadGuardFixture(t)
	if fixture.fn.Position.Line == 0 || fixture.fn.Position.Column == 0 {
		t.Fatalf("guard fixture position = %+v, want nonzero line and column", fixture.fn.Position)
	}

	// Erase the file identities while deliberately retaining Line and Column.
	// Partial position metadata must not make this look like fully-zero
	// synthetic IR and bypass source identity validation.
	refineRequireBothReject(t, fixture, func(cloned *refineGuardFixture) {
		const (
			packagePath = "example.com/tampered"
			name        = "NotAllow"
			id          = packagePath + "." + name
		)
		cloned.fn.PackagePath = packagePath
		cloned.fn.Name = name
		cloned.fn.ID = id
		cloned.fn.Source = ir.SourceFile{}
		cloned.fn.Position.File = ""
		cloned.want.PackagePath = packagePath
		cloned.want.Name = name
		cloned.want.ID = id
		cloned.want.Source = ir.SourceFile{}
		cloned.want.Position.File = ""
		cloned.mapping.Entry.PackagePath = packagePath
		cloned.mapping.Entry.Name = name
		cloned.mapping.Entry.ID = id
		cloned.mapping.Entry.Source = ir.SourceFile{}
		cloned.mapping.Entry.Position.File = ""
	})
}

func TestRefineRejectsMalformedGuardInputs(t *testing.T) {
	fixture := refineLoadGuardFixture(t)
	tests := []struct {
		name   string
		mutate func(*refineGuardFixture)
	}{
		{
			name: "nil entry instruction",
			mutate: func(cloned *refineGuardFixture) {
				cloned.fn.Entry.Instructions[0] = nil
			},
		},
		{
			name: "nil function value",
			mutate: func(cloned *refineGuardFixture) {
				cloned.fn.Values[0] = nil
			},
		},
		{
			name: "nil mapping",
			mutate: func(cloned *refineGuardFixture) {
				cloned.mapping = nil
			},
		},
		{
			name: "nil entry block",
			mutate: func(cloned *refineGuardFixture) {
				cloned.fn.Entry = nil
			},
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			refineRequireBothReject(t, fixture, test.mutate)
		})
	}
}

func refineRequireBothReject(t *testing.T, fixture refineGuardFixture, mutate func(*refineGuardFixture)) {
	t.Helper()
	checks := []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "CheckRefinement", check: ssaextract.CheckRefinement},
		{name: "CheckAllowRefinement", check: ssaextract.CheckAllowRefinement},
	}
	for _, check := range checks {
		t.Run(check.name, func(t *testing.T) {
			cloned := refineFreshGuardFixture(t, fixture)
			mutate(&cloned)
			refineRequireRejection(t, func() error {
				return check.check(cloned.fn, cloned.want, cloned.mapping, cloned.property)
			})
		})
	}
}

func refineMakeGuardNonProduction(fn *ir.Function, active *ir.Value) {
	// Returning active from both arms removes the false-return role and makes
	// this a valid, genuinely different synthetic control.
	for _, block := range fn.Entry.Successors {
		for _, instruction := range block.Instructions {
			if instruction.Op == ir.OpReturn {
				instruction.Operands = []*ir.Value{active}
			}
		}
	}
}

func refineRetranslateGuardNonProduction(t *testing.T, fixture *refineGuardFixture) {
	t.Helper()
	refineMakeGuardNonProduction(fixture.fn, fixture.active)
	mapping, err := ssaextract.Translate(fixture.fn, fixture.want.Params)
	if err != nil {
		t.Fatalf("Translate(non-production Guard control): %v", err)
	}
	fixture.mapping = mapping
	fixture.want = mapping.Entry
}

func refineFreshGuardFixture(t *testing.T, fixture refineGuardFixture) refineGuardFixture {
	t.Helper()
	fn := refineCloneFunction(fixture.fn)
	return refineGuardFixture{
		fn:       fn,
		mapping:  refineCloneMapping(fixture.mapping),
		want:     refineCloneEntrypoint(fixture.want),
		property: refineCloneProperty(fixture.property),
		active:   refineValueByID(t, fn, fixture.active.ID),
		pending:  refineValueByID(t, fn, fixture.pending.ID),
	}
}

func refineRequireRejection(t *testing.T, check func() error) {
	t.Helper()
	defer func() {
		if recovered := recover(); recovered != nil {
			t.Fatalf("refinement check panicked: %v", recovered)
		}
	}()
	if err := check(); err == nil {
		t.Fatal("refinement check returned nil error, want rejection")
	}
}

func TestRefineAllowPinsProperty(t *testing.T) {
	fixture := refineLoadGuardFixture(t)
	checks := []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "CheckRefinement", check: ssaextract.CheckRefinement},
		{name: "CheckSyntheticRefinement", check: ssaextract.CheckSyntheticRefinement},
		{name: "CheckAllowRefinement", check: ssaextract.CheckAllowRefinement},
	}

	for _, check := range checks {
		t.Run(check.name+"/valid", func(t *testing.T) {
			cloned := refineFreshGuardFixture(t, fixture)
			if err := check.check(cloned.fn, cloned.want, cloned.mapping, cloned.property); err != nil {
				t.Fatalf("pinned refinement with the exact Allow property error = %v", err)
			}
		})
	}

	substitutions := []struct {
		name     string
		property ssaextract.Property
	}{
		{
			name: "root term",
			property: ssaextract.Property{
				Expected: fixture.mapping.Root.Term,
				Proof:    tt.Proof{Kind: tt.ProofRefl},
			},
		},
		{
			name: "Allow term",
			property: ssaextract.Property{
				Expected: guardproof.AllowTerm(),
				Proof:    tt.Proof{Kind: tt.ProofRefl},
			},
		},
	}
	for _, check := range checks {
		for _, substitution := range substitutions {
			t.Run(check.name+"/"+substitution.name, func(t *testing.T) {
				cloned := refineFreshGuardFixture(t, fixture)
				property := refineCloneProperty(substitution.property)
				err := check.check(cloned.fn, cloned.want, cloned.mapping, property)
				refineRequireErrorIs(t, err, ssaextract.ErrMapping)
			})
		}
	}
}

func TestRefineSourceBackedNonproductionPropertyControls(t *testing.T) {
	fixture := refineCopiedGuardFixture(t)
	checks := []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "CheckRefinement", check: ssaextract.CheckRefinement},
		{name: "CheckSyntheticRefinement", check: ssaextract.CheckSyntheticRefinement},
	}
	for _, check := range checks {
		t.Run(check.name+"/self root", func(t *testing.T) {
			cloned := refineFreshGuardFixture(t, fixture)
			if err := check.check(cloned.fn, cloned.want, cloned.mapping, cloned.property); err != nil {
				t.Fatalf("source-backed nonproduction self-root property error = %v", err)
			}
		})
		t.Run(check.name+"/altered property", func(t *testing.T) {
			cloned := refineFreshGuardFixture(t, fixture)
			property := ssaextract.Property{
				Expected: guardproof.AllowTerm(),
				Proof:    tt.Proof{Kind: tt.ProofRefl},
			}
			err := check.check(cloned.fn, cloned.want, cloned.mapping, property)
			refineRequireErrorIs(t, err, ssaextract.ErrMapping)
		})
	}
}

func TestRefineRejectsCoordinatedSourcePositionErasureOnCopiedSource(t *testing.T) {
	fixture := refineCopiedGuardFixture(t)
	tests := []struct {
		name  string
		erase func(*ir.SourcePos)
	}{
		{name: "line", erase: func(position *ir.SourcePos) { position.Line = 0 }},
		{name: "column", erase: func(position *ir.SourcePos) { position.Column = 0 }},
		{name: "line and column", erase: func(position *ir.SourcePos) {
			position.Line = 0
			position.Column = 0
		}},
	}
	checks := []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "CheckRefinement", check: ssaextract.CheckRefinement},
		{name: "CheckSyntheticRefinement", check: ssaextract.CheckSyntheticRefinement},
	}
	for _, test := range tests {
		for _, check := range checks {
			t.Run(test.name+"/"+check.name, func(t *testing.T) {
				cloned := refineFreshGuardFixture(t, fixture)
				test.erase(&cloned.fn.Position)
				test.erase(&cloned.want.Position)
				test.erase(&cloned.mapping.Entry.Position)
				err := check.check(cloned.fn, cloned.want, cloned.mapping, cloned.property)
				refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
			})
		}
	}
}

func refineNonproductionGuardSource(t *testing.T, production []byte) []byte {
	t.Helper()
	source := string(production)
	const (
		originalDeclaration = "func Allow("
		originalReturn      = "return false"
	)
	if strings.Count(source, originalDeclaration) != 1 {
		t.Fatalf("production guard source contains %d occurrences of %q, want 1", strings.Count(source, originalDeclaration), originalDeclaration)
	}
	if strings.Count(source, originalReturn) != 1 {
		t.Fatalf("production guard source contains %d occurrences of %q, want 1", strings.Count(source, originalReturn), originalReturn)
	}
	source = strings.Replace(source, originalDeclaration, "func NotAllow(", 1)
	return []byte(strings.Replace(source, originalReturn, "return active", 1))
}

func TestRefineSourceChangeInvalidatesEntrypoint(t *testing.T) {
	// Use a real temporary module and source file so this exercises the file
	// loader and hash computation, rather than manufacturing a stale hash in
	// an IR value. The production guard.go is never touched.
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.com/refinestale\n\ngo 1.23\n"), 0o600); err != nil {
		t.Fatalf("write temporary go.mod: %v", err)
	}
	production, err := os.ReadFile(refineGuardSourcePath(t))
	if err != nil {
		t.Fatalf("read production guard source: %v", err)
	}
	sourcePath := filepath.Join(dir, "guard.go")
	nonproduction := refineNonproductionGuardSource(t, production)
	if err := os.WriteFile(sourcePath, nonproduction, 0o600); err != nil {
		t.Fatalf("write copied guard source: %v", err)
	}

	oldFn, err := ssaextract.LoadAndExtract("file="+sourcePath, "NotAllow")
	if err != nil {
		t.Fatalf("LoadAndExtract(copied NotAllow) error = %v", err)
	}
	oldDeclaration, oldFset := refineNamedGuardDeclaration(t, sourcePath, "NotAllow")
	oldActive, _ := refineGuardParameter(t, oldFn, oldDeclaration, oldFset, "active")
	oldPending, _ := refineGuardParameter(t, oldFn, oldDeclaration, oldFset, "pending")
	oldBindings := []ssaextract.ParameterBinding{{Value: oldActive.ID, Name: "active"}, {Value: oldPending.ID, Name: "pending"}}
	// The source itself is nonproduction, so its freshly extracted structure
	// and the translated self-property remain consistent.
	oldMapping, err := ssaextract.Translate(oldFn, oldBindings)
	if err != nil {
		t.Fatalf("Translate(copied NotAllow) error = %v", err)
	}
	property := ssaextract.Property{Expected: oldMapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
	if err := ssaextract.CheckRefinement(oldFn, oldMapping.Entry, oldMapping, property); err != nil {
		t.Fatalf("initial copied NotAllow refinement error = %v", err)
	}
	oldHash := oldFn.Source.SHA256

	changed := append(append([]byte(nil), nonproduction...), []byte("\n// changed after the first extraction\n")...)
	if err := os.WriteFile(sourcePath, changed, 0o600); err != nil {
		t.Fatalf("change copied guard source: %v", err)
	}
	newFn, err := ssaextract.LoadAndExtract("file="+sourcePath, "NotAllow")
	if err != nil {
		t.Fatalf("LoadAndExtract(changed copied NotAllow) error = %v", err)
	}
	if newFn.Source.SHA256 == oldHash {
		t.Fatal("re-extraction after a source change retained the old source hash")
	}
	newDeclaration, newFset := refineNamedGuardDeclaration(t, sourcePath, "NotAllow")
	newActive, _ := refineGuardParameter(t, newFn, newDeclaration, newFset, "active")
	newPending, _ := refineGuardParameter(t, newFn, newDeclaration, newFset, "pending")
	freshWant := ssaextract.Entrypoint{
		PackagePath: newFn.PackagePath,
		Name:        newFn.Name,
		ID:          newFn.ID,
		Signature:   newFn.Signature,
		Source:      newFn.Source,
		Position:    newFn.Position,
		Params: []ssaextract.ParameterBinding{
			{Value: newActive.ID, Name: "active"},
			{Value: newPending.ID, Name: "pending"},
		},
	}
	// A certificate extracted before the edit must not be certified against
	// the fresh source identity. This is an entrypoint/staleness check, not an
	// evaluation of either version of the Go function.
	err = ssaextract.CheckRefinement(oldFn, freshWant, oldMapping, property)
	refineRequireErrorIs(t, err, ssaextract.ErrIdentity)
}

func refineCopiedGuardFixture(t *testing.T) refineGuardFixture {
	t.Helper()
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.com/refineposition\n\ngo 1.23\n"), 0o600); err != nil {
		t.Fatalf("write temporary go.mod: %v", err)
	}
	production, err := os.ReadFile(refineGuardSourcePath(t))
	if err != nil {
		t.Fatalf("read production guard source: %v", err)
	}
	sourcePath := filepath.Join(dir, "guard.go")
	nonproduction := refineNonproductionGuardSource(t, production)
	if err := os.WriteFile(sourcePath, nonproduction, 0o600); err != nil {
		t.Fatalf("write copied guard source: %v", err)
	}

	fn, err := ssaextract.LoadAndExtract("file="+sourcePath, "NotAllow")
	if err != nil {
		t.Fatalf("LoadAndExtract(copied NotAllow) error = %v", err)
	}
	if fn.Position.Line <= 0 || fn.Position.Column <= 0 {
		t.Fatalf("copied NotAllow position = %+v, want positive line and column", fn.Position)
	}
	declaration, fset := refineNamedGuardDeclaration(t, sourcePath, "NotAllow")
	active, _ := refineGuardParameter(t, fn, declaration, fset, "active")
	pending, _ := refineGuardParameter(t, fn, declaration, fset, "pending")
	bindings := []ssaextract.ParameterBinding{{Value: active.ID, Name: "active"}, {Value: pending.ID, Name: "pending"}}
	// The copied source itself makes both return arms return active. Keep
	// the IR and its source identity consistent for generic provenance checks.
	mapping, err := ssaextract.Translate(fn, bindings)
	if err != nil {
		t.Fatalf("Translate(copied NotAllow) error = %v", err)
	}
	property := ssaextract.Property{Expected: mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
	want := mapping.Entry
	if err := ssaextract.CheckRefinement(fn, want, mapping, property); err != nil {
		t.Fatalf("initial copied NotAllow refinement error = %v", err)
	}
	return refineGuardFixture{fn: fn, mapping: mapping, want: want, property: property, active: active, pending: pending}
}

func refineLoadGuardFixture(t *testing.T) refineGuardFixture {
	t.Helper()
	sourcePath := refineGuardSourcePath(t)
	declaration, fset := refineGuardDeclaration(t, sourcePath)
	contents, err := os.ReadFile(sourcePath)
	if err != nil {
		t.Fatalf("read production guard source: %v", err)
	}
	contentsHash := sha256.Sum256(contents)
	if got := refineHashString(contentsHash); got != refineGuardSourceSHA256 {
		t.Fatalf("production guard SHA-256 = %s, want pinned %s", got, refineGuardSourceSHA256)
	}

	fn, err := ssaextract.LoadAndExtract(refineGuardPackage, "Allow")
	if err != nil {
		t.Fatalf("LoadAndExtract(%q, Allow) error = %v", refineGuardPackage, err)
	}
	if fn == nil {
		t.Fatal("LoadAndExtract returned a nil function")
	}
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatalf("extracted Allow is invalid: %v", err)
	}
	if fn.PackagePath != refineGuardPackage || fn.Name != "Allow" || fn.ID != refineGuardID {
		t.Errorf("Allow identity = (%q, %q, %q), want (%q, Allow, %q)", fn.PackagePath, fn.Name, fn.ID, refineGuardPackage, refineGuardID)
	}
	wantSignature := ir.Signature{Params: []ir.Type{ir.TypeBool, ir.TypeBool}, Results: []ir.Type{ir.TypeBool}}
	if !reflect.DeepEqual(fn.Signature, wantSignature) {
		t.Errorf("Allow signature = %+v, want %+v", fn.Signature, wantSignature)
	}
	declarationPosition := fset.PositionFor(declaration.Name.Pos(), false)
	wantPosition := ir.SourcePos{File: declarationPosition.Filename, Line: declarationPosition.Line, Column: declarationPosition.Column}
	if fn.Position != wantPosition {
		t.Errorf("Allow declaration position = %+v, want %+v", fn.Position, wantPosition)
	}
	if !refineSamePath(fn.Source.Path, sourcePath) || !refineSamePath(fn.Position.File, sourcePath) {
		t.Errorf("Allow source paths = (%q, %q), want %q", fn.Source.Path, fn.Position.File, sourcePath)
	}
	if fn.Source.SHA256 != contentsHash {
		t.Errorf("Allow source hash = %x, want %x", fn.Source.SHA256, contentsHash)
	}
	if fn.Entry == nil || fn.Entry.ID != "b0" || len(fn.Blocks) != 3 {
		t.Errorf("Allow entry/blocks = (%v, %d), want b0 and 3 blocks", fn.Entry, len(fn.Blocks))
	}

	active, _ := refineGuardParameter(t, fn, declaration, fset, "active")
	pending, _ := refineGuardParameter(t, fn, declaration, fset, "pending")
	ordered := refineParameterValues(fn)
	if len(ordered) != 2 || ordered[0] != active || ordered[1] != pending {
		t.Errorf("Allow parameter order does not match active,pending source declaration")
	}
	bindings := []ssaextract.ParameterBinding{
		{Value: active.ID, Name: "active"},
		{Value: pending.ID, Name: "pending"},
	}
	for i, binding := range bindings {
		value := refineValueByID(t, fn, binding.Value)
		if value.Kind != ir.ValueParameter || value.Type != ir.TypeBool || value != ordered[i] {
			t.Errorf("binding %d is not the source-bound signature parameter %s", i, binding.Name)
		}
	}

	want := ssaextract.Entrypoint{
		PackagePath: refineGuardPackage,
		Name:        "Allow",
		ID:          refineGuardID,
		Signature:   wantSignature,
		Source:      ir.SourceFile{Path: sourcePath, SHA256: contentsHash},
		Position:    wantPosition,
		Params:      bindings,
	}
	mapping, err := ssaextract.Translate(fn, bindings)
	if err != nil {
		t.Fatalf("Translate(Allow) error = %v", err)
	}
	if !reflect.DeepEqual(mapping.Entry, want) {
		t.Errorf("mapping entrypoint = %+v, want %+v", mapping.Entry, want)
	}
	property := ssaextract.Property{Expected: guardproof.ExpectedTerm(), Proof: guardproof.AllowCertificate()}
	if err := ssaextract.CheckAllowRefinement(fn, want, mapping, property); err != nil {
		t.Fatalf("CheckAllowRefinement(Allow) error = %v", err)
	}

	// Check the actual extracted CFG by value identity and source-bound
	// parameters, not by SSA-generated value or block names.
	if len(fn.Entry.Instructions) != 1 || fn.Entry.Instructions[0].Op != ir.OpBranch || len(fn.Entry.Successors) != 2 {
		t.Fatalf("Allow entry is not the expected single branch")
	}
	branch := fn.Entry.Instructions[0]
	if len(branch.Operands) != 1 || branch.Operands[0] != pending {
		t.Errorf("Allow branch condition is not source-bound pending")
	}
	trueBlock, falseBlock := fn.Entry.Successors[0], fn.Entry.Successors[1]
	if len(trueBlock.Instructions) != 1 || trueBlock.Instructions[0].Op != ir.OpReturn || len(trueBlock.Instructions[0].Operands) != 1 {
		t.Fatalf("Allow true successor is not a single return")
	}
	trueValue := trueBlock.Instructions[0].Operands[0]
	if trueValue.Kind != ir.ValueConstant || trueValue.Type != ir.TypeBool || trueValue.Constant == nil || trueValue.Constant.Bool {
		t.Errorf("Allow true successor does not return Boolean false")
	}
	if len(falseBlock.Instructions) != 1 || falseBlock.Instructions[0].Op != ir.OpReturn || len(falseBlock.Instructions[0].Operands) != 1 || falseBlock.Instructions[0].Operands[0] != active {
		t.Errorf("Allow false successor does not return source-bound active")
	}

	return refineGuardFixture{fn: fn, mapping: mapping, want: want, property: property, active: active, pending: pending}
}

func refineLoadFSMFixture(t *testing.T) refineFSMFixture {
	t.Helper()
	sourcePath := refineFSMSourcePath(t)
	declaration, fset := refineFSMDeclaration(t, sourcePath)
	fn, err := ssaextract.LoadAndExtract(refineFSMPackage, "Step")
	if err != nil {
		t.Fatalf("LoadAndExtract(%q, Step) error = %v", refineFSMPackage, err)
	}
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatalf("extracted Step is invalid: %v", err)
	}
	state, _ := refineGuardParameter(t, fn, declaration, fset, "state")
	event, _ := refineGuardParameter(t, fn, declaration, fset, "event")
	bindings := []ssaextract.ParameterBinding{{Value: state.ID, Name: "state"}, {Value: event.ID, Name: "event"}}
	mapping, err := ssaextract.Translate(fn, bindings)
	if err != nil {
		t.Fatalf("Translate(Step) error = %v", err)
	}
	property := ssaextract.Property{Expected: fsmproof.StepTerm(), Proof: fsmproof.TransitionProof()}
	want := mapping.Entry
	if err := ssaextract.CheckFSMRefinement(fn, want, mapping, property); err != nil {
		t.Fatalf("CheckFSMRefinement(Step) error = %v", err)
	}
	return refineFSMFixture{fn: fn, want: want, mapping: mapping, property: property}
}

func refineFSMSourcePath(t *testing.T) string {
	t.Helper()
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok || thisFile == "" {
		t.Fatal("could not locate refine_test.go")
	}
	root := filepath.Clean(filepath.Join(filepath.Dir(thisFile), "..", ".."))
	path, err := filepath.Abs(filepath.Join(root, "examples", "fsm", "fsm.go"))
	if err != nil {
		t.Fatalf("resolve production FSM source: %v", err)
	}
	return filepath.Clean(path)
}

func refineFSMDeclaration(t *testing.T, sourcePath string) (*ast.FuncDecl, *token.FileSet) {
	t.Helper()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, sourcePath, nil, 0)
	if err != nil {
		t.Fatalf("parse production FSM source: %v", err)
	}
	for _, declaration := range file.Decls {
		if candidate, ok := declaration.(*ast.FuncDecl); ok && candidate.Recv == nil && candidate.Name.Name == "Step" {
			return candidate, fset
		}
	}
	t.Fatalf("production FSM source %s has no Step declaration", sourcePath)
	return nil, nil
}

func refineGuardSourcePath(t *testing.T) string {
	t.Helper()
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok || thisFile == "" {
		t.Fatal("could not locate refine_test.go")
	}
	root := filepath.Clean(filepath.Join(filepath.Dir(thisFile), "..", ".."))
	path, err := filepath.Abs(filepath.Join(root, "examples", "guard", "guard.go"))
	if err != nil {
		t.Fatalf("resolve production guard source: %v", err)
	}
	return filepath.Clean(path)
}

func refineGuardDeclaration(t *testing.T, sourcePath string) (*ast.FuncDecl, *token.FileSet) {
	t.Helper()
	return refineNamedGuardDeclaration(t, sourcePath, "Allow")
}

func refineNamedGuardDeclaration(t *testing.T, sourcePath, functionName string) (*ast.FuncDecl, *token.FileSet) {
	t.Helper()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, sourcePath, nil, 0)
	if err != nil {
		t.Fatalf("parse guard source: %v", err)
	}
	for _, declaration := range file.Decls {
		if candidate, ok := declaration.(*ast.FuncDecl); ok && candidate.Recv == nil && candidate.Name.Name == functionName {
			return candidate, fset
		}
	}
	t.Fatalf("guard source %s has no %s declaration", sourcePath, functionName)
	return nil, nil
}

func refineGuardParameter(t *testing.T, fn *ir.Function, declaration *ast.FuncDecl, fset *token.FileSet, name string) (*ir.Value, ir.SourcePos) {
	t.Helper()
	var identifier *ast.Ident
	for _, field := range declaration.Type.Params.List {
		for _, candidate := range field.Names {
			if candidate.Name == name {
				if identifier != nil {
					t.Fatalf("%s declaration has duplicate %s parameter", declaration.Name.Name, name)
				}
				identifier = candidate
			}
		}
	}
	if identifier == nil {
		t.Fatalf("%s declaration has no %s parameter", declaration.Name.Name, name)
	}
	physical := fset.PositionFor(identifier.Pos(), false)
	want := ir.SourcePos{File: physical.Filename, Line: physical.Line, Column: physical.Column}
	var found *ir.Value
	for _, value := range fn.Values {
		if value.Kind != ir.ValueParameter || value.Type != ir.TypeBool || value.Source.Line != want.Line || value.Source.Column != want.Column || !refineSamePath(value.Source.File, want.File) {
			continue
		}
		if found != nil {
			t.Fatalf("multiple IR parameters have the source position of %s", name)
		}
		found = value
	}
	if found == nil {
		t.Fatalf("no extracted Boolean parameter has the source position of %s", name)
	}
	return found, want
}

func refineHashString(hash [sha256.Size]byte) string {
	const digits = "0123456789abcdef"
	encoded := make([]byte, sha256.Size*2)
	for i, b := range hash {
		encoded[i*2] = digits[b>>4]
		encoded[i*2+1] = digits[b&0x0f]
	}
	return string(encoded)
}

func refineSamePath(left, right string) bool {
	if left == "" || right == "" {
		return false
	}
	if filepath.Clean(left) == filepath.Clean(right) {
		return true
	}
	leftInfo, leftErr := os.Stat(left)
	rightInfo, rightErr := os.Stat(right)
	return leftErr == nil && rightErr == nil && os.SameFile(leftInfo, rightInfo)
}

func refineParameterValues(fn *ir.Function) []*ir.Value {
	var result []*ir.Value
	for _, value := range fn.Values {
		if value.Kind == ir.ValueParameter {
			result = append(result, value)
		}
	}
	return result
}

func refineValueByID(t *testing.T, fn *ir.Function, id ir.ValueID) *ir.Value {
	t.Helper()
	for _, value := range fn.Values {
		if value.ID == id {
			return value
		}
	}
	t.Fatalf("function has no value with ID %q", id)
	return nil
}

func refineOnlyInstruction(t *testing.T, fn *ir.Function, op ir.Op) *ir.Instruction {
	t.Helper()
	var found *ir.Instruction
	for _, block := range fn.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Op != op {
				continue
			}
			if found != nil {
				t.Fatalf("function has multiple %q instructions", op)
			}
			found = instruction
		}
	}
	if found == nil {
		t.Fatalf("function has no %q instruction", op)
	}
	return found
}

func refineRequireErrorIs(t *testing.T, err, want error) {
	t.Helper()
	if err == nil {
		t.Fatalf("operation returned nil error, want %v", want)
	}
	if !errors.Is(err, want) {
		t.Fatalf("operation error = %v, want errors.Is(%v)", err, want)
	}
}

func refineCanonicalProof(proof tt.Proof) bool {
	return proof.Kind == tt.ProofRefl && proof.Variable == "" && len(proof.Cases) == 0
}

func refineRequireCanonicalBlock(t *testing.T, block *ssaextract.BlockMapping) {
	t.Helper()
	if block == nil {
		t.Fatal("nil block mapping")
	}
	if !refineCanonicalProof(block.Proof) {
		t.Errorf("block %q proof = %+v, want canonical ProofRefl", block.Block, block.Proof)
	}
	for id, value := range block.Values {
		if value.Term == nil {
			t.Errorf("block %q value %q has a nil term", block.Block, id)
		}
		if !refineCanonicalProof(value.Proof) {
			t.Errorf("block %q value %q proof = %+v, want canonical ProofRefl", block.Block, id, value.Proof)
		}
	}
	for _, child := range []*ssaextract.BlockMapping{block.True, block.False, block.Next} {
		if child != nil {
			refineRequireCanonicalBlock(t, child)
		}
	}
}

// The following builders use pointers rather than SSA names and start with
// completely zero source metadata for the synthetic exception. IDs are present
// only to satisfy the IR's structural requirements; tests that need provenance
// explicitly add it to a value or instruction.
type refineSimpleFunction struct {
	fn        *ir.Function
	left      *ir.Value
	right     *ir.Value
	result    *ir.Value
	entry     *ir.Block
	operation *ir.Instruction
}

func refineNewSimpleFunction() *refineSimpleFunction {
	left := &ir.Value{ID: "simple-left", Type: ir.TypeBool, Kind: ir.ValueParameter}
	right := &ir.Value{ID: "simple-right", Type: ir.TypeBool, Kind: ir.ValueParameter}
	result := &ir.Value{ID: "simple-result", Type: ir.TypeBool, Kind: ir.ValueInstruction}
	operation := &ir.Instruction{Op: ir.OpAnd, Result: result, Operands: []*ir.Value{left, right}}
	returnInstruction := &ir.Instruction{Op: ir.OpReturn, Operands: []*ir.Value{result}}
	entry := &ir.Block{ID: "simple-entry", Instructions: []*ir.Instruction{operation, returnInstruction}}
	fn := &ir.Function{
		ID: "example.com/refine.Simple", PackagePath: "example.com/refine", Name: "Simple",
		Signature: ir.Signature{Params: []ir.Type{ir.TypeBool, ir.TypeBool}, Results: []ir.Type{ir.TypeBool}},
		Source:    ir.SourceFile{},
		Position:  ir.SourcePos{},
		Entry:     entry, Blocks: []*ir.Block{entry}, Values: []*ir.Value{left, right, result},
	}
	return &refineSimpleFunction{fn: fn, left: left, right: right, result: result, entry: entry, operation: operation}
}

func (simple *refineSimpleFunction) bindings() []ssaextract.ParameterBinding {
	return []ssaextract.ParameterBinding{{Value: simple.left.ID, Name: "left"}, {Value: simple.right.ID, Name: "right"}}
}

func refineNewIntFunction() (*ir.Function, []ssaextract.ParameterBinding) {
	parameter := &ir.Value{ID: "integer-parameter", Type: ir.TypeInt, Kind: ir.ValueParameter}
	result := &ir.Value{ID: "integer-result", Type: ir.TypeInt, Kind: ir.ValueInstruction}
	add := &ir.Instruction{Op: ir.OpAdd, Result: result, Operands: []*ir.Value{parameter, parameter}}
	returnInstruction := &ir.Instruction{Op: ir.OpReturn, Operands: []*ir.Value{result}}
	entry := &ir.Block{ID: "integer-entry", Instructions: []*ir.Instruction{add, returnInstruction}}
	fn := &ir.Function{
		ID: "example.com/refine.Integer", PackagePath: "example.com/refine", Name: "Integer",
		Signature: ir.Signature{Params: []ir.Type{ir.TypeInt}, Results: []ir.Type{ir.TypeInt}},
		Entry:     entry, Blocks: []*ir.Block{entry}, Values: []*ir.Value{parameter, result},
	}
	return fn, []ssaextract.ParameterBinding{{Value: parameter.ID, Name: "value"}}
}

type refineCFG struct {
	fn             *ir.Function
	condition      *ir.Value
	left           *ir.Value
	right          *ir.Value
	leftResult     *ir.Value
	rightResult    *ir.Value
	phi            *ir.Value
	phiInstruction *ir.Instruction
}

func refineNewCFG() *refineCFG {
	condition := &ir.Value{ID: "cfg-condition", Type: ir.TypeBool, Kind: ir.ValueParameter}
	left := &ir.Value{ID: "cfg-left", Type: ir.TypeBool, Kind: ir.ValueParameter}
	right := &ir.Value{ID: "cfg-right", Type: ir.TypeBool, Kind: ir.ValueParameter}
	leftResult := &ir.Value{ID: "cfg-left-result", Type: ir.TypeBool, Kind: ir.ValueInstruction}
	rightResult := &ir.Value{ID: "cfg-right-result", Type: ir.TypeBool, Kind: ir.ValueInstruction}
	phi := &ir.Value{ID: "cfg-phi", Type: ir.TypeBool, Kind: ir.ValuePhi}

	entry := &ir.Block{ID: "cfg-entry"}
	leftBlock := &ir.Block{ID: "cfg-left-block"}
	rightBlock := &ir.Block{ID: "cfg-right-block"}
	join := &ir.Block{ID: "cfg-join"}
	entry.Instructions = []*ir.Instruction{{Op: ir.OpBranch, Operands: []*ir.Value{condition}}}
	entry.Successors = []*ir.Block{leftBlock, rightBlock}
	leftNot := &ir.Instruction{Op: ir.OpNot, Result: leftResult, Operands: []*ir.Value{left}}
	leftBlock.Instructions = []*ir.Instruction{leftNot, {Op: ir.OpJump}}
	leftBlock.Successors = []*ir.Block{join}
	rightNot := &ir.Instruction{Op: ir.OpNot, Result: rightResult, Operands: []*ir.Value{right}}
	rightBlock.Instructions = []*ir.Instruction{rightNot, {Op: ir.OpJump}}
	rightBlock.Successors = []*ir.Block{join}
	phiInstruction := &ir.Instruction{Op: ir.OpPhi, Result: phi, Phi: &ir.Phi{Result: phi, Inputs: []ir.PhiInput{
		{Value: leftResult, Block: leftBlock},
		{Value: rightResult, Block: rightBlock},
	}}}
	join.Instructions = []*ir.Instruction{phiInstruction, {Op: ir.OpReturn, Operands: []*ir.Value{phi}}}

	fn := &ir.Function{
		ID: "example.com/refine.CFG", PackagePath: "example.com/refine", Name: "CFG",
		Signature: ir.Signature{Params: []ir.Type{ir.TypeBool, ir.TypeBool, ir.TypeBool}, Results: []ir.Type{ir.TypeBool}},
		Source:    ir.SourceFile{},
		Position:  ir.SourcePos{},
		Entry:     entry, Blocks: []*ir.Block{entry, leftBlock, rightBlock, join},
		Values: []*ir.Value{condition, left, right, leftResult, rightResult, phi},
	}
	return &refineCFG{fn: fn, condition: condition, left: left, right: right, leftResult: leftResult, rightResult: rightResult, phi: phi, phiInstruction: phiInstruction}
}

func (cfg *refineCFG) bindings() []ssaextract.ParameterBinding {
	return []ssaextract.ParameterBinding{
		{Value: cfg.condition.ID, Name: "condition"},
		{Value: cfg.left.ID, Name: "left"},
		{Value: cfg.right.ID, Name: "right"},
	}
}

func refineClearNestedSourceMetadata(fn *ir.Function) {
	for _, value := range fn.Values {
		if value != nil {
			value.Source = ir.SourcePos{}
		}
	}
	for _, block := range fn.Blocks {
		if block == nil {
			continue
		}
		for _, instruction := range block.Instructions {
			if instruction != nil {
				instruction.Source = ir.SourcePos{}
			}
		}
	}
}

func refineCloneFunction(in *ir.Function) *ir.Function {
	if in == nil {
		return nil
	}
	out := &ir.Function{
		ID: in.ID, PackagePath: in.PackagePath, Name: in.Name,
		Signature: ir.Signature{Params: refineCloneTypes(in.Signature.Params), Results: refineCloneTypes(in.Signature.Results)},
		Source:    in.Source, Position: in.Position,
	}
	values := make(map[*ir.Value]*ir.Value, len(in.Values))
	for _, value := range in.Values {
		if value == nil {
			out.Values = append(out.Values, nil)
			continue
		}
		clone := *value
		if value.Constant != nil {
			constant := *value.Constant
			clone.Constant = &constant
		}
		values[value] = &clone
		out.Values = append(out.Values, &clone)
	}
	blocks := make(map[*ir.Block]*ir.Block, len(in.Blocks))
	for _, block := range in.Blocks {
		if block == nil {
			out.Blocks = append(out.Blocks, nil)
			continue
		}
		clone := &ir.Block{ID: block.ID}
		blocks[block] = clone
		out.Blocks = append(out.Blocks, clone)
	}
	for i, block := range in.Blocks {
		if block == nil {
			continue
		}
		clone := out.Blocks[i]
		for _, instruction := range block.Instructions {
			if instruction == nil {
				clone.Instructions = append(clone.Instructions, nil)
				continue
			}
			instructionClone := *instruction
			instructionClone.Result = values[instruction.Result]
			if instruction.Operands != nil {
				instructionClone.Operands = make([]*ir.Value, len(instruction.Operands))
				for j, operand := range instruction.Operands {
					instructionClone.Operands[j] = values[operand]
				}
			}
			if instruction.Phi != nil {
				phiClone := *instruction.Phi
				phiClone.Result = values[instruction.Phi.Result]
				if instruction.Phi.Inputs != nil {
					phiClone.Inputs = make([]ir.PhiInput, len(instruction.Phi.Inputs))
					for j, input := range instruction.Phi.Inputs {
						phiClone.Inputs[j] = ir.PhiInput{Value: values[input.Value], Block: blocks[input.Block]}
					}
				}
				instructionClone.Phi = &phiClone
			}
			clone.Instructions = append(clone.Instructions, &instructionClone)
		}
		if block.Successors != nil {
			clone.Successors = make([]*ir.Block, len(block.Successors))
			for j, successor := range block.Successors {
				clone.Successors[j] = blocks[successor]
			}
		}
	}
	out.Entry = blocks[in.Entry]
	return out
}

func refineCloneTypes(in []ir.Type) []ir.Type {
	if in == nil {
		return nil
	}
	out := make([]ir.Type, len(in))
	copy(out, in)
	return out
}

func refineCloneEntrypoint(in ssaextract.Entrypoint) ssaextract.Entrypoint {
	out := in
	out.Signature = ir.Signature{Params: refineCloneTypes(in.Signature.Params), Results: refineCloneTypes(in.Signature.Results)}
	if in.Params != nil {
		out.Params = make([]ssaextract.ParameterBinding, len(in.Params))
		copy(out.Params, in.Params)
	}
	return out
}

func refineCloneProperty(in ssaextract.Property) ssaextract.Property {
	return ssaextract.Property{Expected: refineCloneTerm(in.Expected), Proof: refineCloneProof(in.Proof)}
}

func refineCloneMapping(in *ssaextract.Mapping) *ssaextract.Mapping {
	if in == nil {
		return nil
	}
	out := &ssaextract.Mapping{Entry: refineCloneEntrypoint(in.Entry)}
	var cloneBlock func(*ssaextract.BlockMapping) *ssaextract.BlockMapping
	cloneBlock = func(block *ssaextract.BlockMapping) *ssaextract.BlockMapping {
		if block == nil {
			return nil
		}
		clone := &ssaextract.BlockMapping{Block: block.Block, Pred: block.Pred, Term: refineCloneTerm(block.Term), Proof: refineCloneProof(block.Proof)}
		if block.Values != nil {
			clone.Values = make(map[ir.ValueID]ssaextract.ValueMapping, len(block.Values))
			for id, value := range block.Values {
				value.Term = refineCloneTerm(value.Term)
				value.Proof = refineCloneProof(value.Proof)
				clone.Values[id] = value
			}
		}
		clone.True = cloneBlock(block.True)
		clone.False = cloneBlock(block.False)
		clone.Next = cloneBlock(block.Next)
		return clone
	}
	out.Root = cloneBlock(in.Root)
	return out
}

func refineCloneProof(in tt.Proof) tt.Proof {
	out := in
	if in.Cases != nil {
		out.Cases = make([]tt.ProofCase, len(in.Cases))
		for i, proofCase := range in.Cases {
			out.Cases[i] = tt.ProofCase{Value: proofCase.Value, Proof: refineCloneProof(proofCase.Proof)}
		}
	}
	return out
}

func refineCloneTerm(in tt.Term) tt.Term {
	switch term := in.(type) {
	case tt.BoolConst:
		return term
	case *tt.BoolConst:
		if term == nil {
			return (*tt.BoolConst)(nil)
		}
		clone := *term
		return &clone
	case tt.UnitConst:
		return term
	case *tt.UnitConst:
		if term == nil {
			return (*tt.UnitConst)(nil)
		}
		clone := *term
		return &clone
	case tt.Var:
		return term
	case *tt.Var:
		if term == nil {
			return (*tt.Var)(nil)
		}
		clone := *term
		return &clone
	case tt.Fun:
		clone := term
		clone.Body = refineCloneTerm(term.Body)
		return clone
	case *tt.Fun:
		if term == nil {
			return (*tt.Fun)(nil)
		}
		clone := *term
		clone.Body = refineCloneTerm(term.Body)
		return &clone
	case tt.App:
		clone := term
		clone.Function = refineCloneTerm(term.Function)
		clone.Argument = refineCloneTerm(term.Argument)
		return clone
	case *tt.App:
		if term == nil {
			return (*tt.App)(nil)
		}
		clone := *term
		clone.Function = refineCloneTerm(term.Function)
		clone.Argument = refineCloneTerm(term.Argument)
		return &clone
	case tt.If:
		clone := term
		clone.Condition = refineCloneTerm(term.Condition)
		clone.Then = refineCloneTerm(term.Then)
		clone.Else = refineCloneTerm(term.Else)
		return clone
	case *tt.If:
		if term == nil {
			return (*tt.If)(nil)
		}
		clone := *term
		clone.Condition = refineCloneTerm(term.Condition)
		clone.Then = refineCloneTerm(term.Then)
		clone.Else = refineCloneTerm(term.Else)
		return &clone
	case tt.Eq:
		clone := term
		clone.Left = refineCloneTerm(term.Left)
		clone.Right = refineCloneTerm(term.Right)
		return clone
	case *tt.Eq:
		if term == nil {
			return (*tt.Eq)(nil)
		}
		clone := *term
		clone.Left = refineCloneTerm(term.Left)
		clone.Right = refineCloneTerm(term.Right)
		return &clone
	default:
		return in
	}
}
