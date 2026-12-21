// Package loop provides a checked TT model for Run with explicit one-bit fuel.
// It proves only the bounded fuel-transition invariant and result model. It is
// not an implementation-level cyclic CFG refinement and claims no general or
// unbounded-loop verification.
package loop

import (
	"fmt"

	"github.com/DustinEwan/GoTT/internal/tt"
)

// ProofID identifies this explicit one-bit fuel, model-only proof slice.
const ProofID = "GoTT-LOOP-FUEL-001"

// NotTerm is the TT model of Boolean negation.
func NotTerm(x tt.Term) tt.Term {
	return tt.If{
		Condition: x,
		Then:      tt.BoolConst{Value: false},
		Else:      tt.BoolConst{Value: true},
	}
}

// XorTerm is the TT model of Boolean exclusive-or.
func XorTerm(x, y tt.Term) tt.Term {
	return tt.If{
		Condition: x,
		Then: tt.If{
			Condition: y,
			Then:      tt.BoolConst{Value: false},
			Else:      tt.BoolConst{Value: true},
		},
		Else: tt.If{
			Condition: y,
			Then:      tt.BoolConst{Value: true},
			Else:      tt.BoolConst{Value: false},
		},
	}
}

// NextStateTerm is the state transition performed by one fueled iteration.
func NextStateTerm(s tt.Term) tt.Term {
	return NotTerm(s)
}

// NextFuelTerm clears a true one-bit fuel value and preserves false.
func NextFuelTerm(f tt.Term) tt.Term {
	return tt.If{
		Condition: f,
		Then:      tt.BoolConst{Value: false},
		Else:      f,
	}
}

// InvariantTerm relates entry snapshots s0/f0 to header values s/f. While fuel
// is present, the first iteration still has s=s0; after fuel is cleared, the
// state is exactly s0 XOR f0.
func InvariantTerm(s0, f0, s, f tt.Term) tt.Term {
	return tt.If{
		Condition: f,
		Then: tt.If{
			Condition: f0,
			Then:      tt.Eq{Left: s, Right: s0},
			Else:      tt.BoolConst{Value: false},
		},
		Else: tt.Eq{Left: s, Right: XorTerm(s0, f0)},
	}
}

// BaseObligation is the invariant at the initial header snapshot.
func BaseObligation() tt.Term {
	s0, f0 := tt.Var{Name: "s0"}, tt.Var{Name: "f0"}
	return InvariantTerm(s0, f0, s0, f0)
}

// StepObligation preserves the invariant across one fuel-consuming transition.
func StepObligation() tt.Term {
	s0, f0 := tt.Var{Name: "s0"}, tt.Var{Name: "f0"}
	s, f := tt.Var{Name: "s"}, tt.Var{Name: "f"}
	invariant := InvariantTerm(s0, f0, s, f)
	return tt.If{
		Condition: f,
		Then: tt.If{
			Condition: invariant,
			Then: InvariantTerm(
				s0,
				f0,
				NextStateTerm(s),
				NextFuelTerm(f),
			),
			Else: tt.BoolConst{Value: true},
		},
		Else: tt.BoolConst{Value: true},
	}
}

// FuelObligation proves that every modeled transition clears true fuel.
func FuelObligation() tt.Term {
	f := tt.Var{Name: "f"}
	return tt.If{
		Condition: f,
		Then:      tt.Eq{Left: NextFuelTerm(f), Right: tt.BoolConst{Value: false}},
		Else:      tt.BoolConst{Value: true},
	}
}

// SafetyObligation proves the exited-header state relation.
func SafetyObligation() tt.Term {
	s0, f0 := tt.Var{Name: "s0"}, tt.Var{Name: "f0"}
	s, f := tt.Var{Name: "s"}, tt.Var{Name: "f"}
	return tt.If{
		Condition: InvariantTerm(s0, f0, s, f),
		Then: tt.If{
			Condition: f,
			Then:      tt.BoolConst{Value: true},
			Else: tt.Eq{
				Left:  s,
				Right: XorTerm(s0, f0),
			},
		},
		Else: tt.BoolConst{Value: true},
	}
}

// ResultObligation proves the one-bit fuel result model as an equality.
func ResultObligation() tt.Term {
	s0, f0 := tt.Var{Name: "s0"}, tt.Var{Name: "f0"}
	return tt.Eq{
		Left: tt.If{
			Condition: f0,
			Then:      NextStateTerm(s0),
			Else:      s0,
		},
		Right: XorTerm(s0, f0),
	}
}

func loopReflProof() tt.Proof {
	return tt.Proof{Kind: tt.ProofRefl}
}

func loopBooleanCases(variable string, cases ...tt.ProofCase) tt.Proof {
	return tt.Proof{Kind: tt.ProofCases, Variable: variable, Cases: cases}
}

func loopSplitCases(variable string, falseCase, trueCase tt.Proof) tt.Proof {
	return loopBooleanCases(variable,
		tt.ProofCase{Value: false, Proof: falseCase},
		tt.ProofCase{Value: true, Proof: trueCase},
	)
}

// loopExhaustiveCases constructs a fresh proof tree with one proof case for
// both values of every listed free variable. Substitution makes every leaf a
// plain reflexivity proof without using the evaluator.
func loopExhaustiveCases(variables ...string) tt.Proof {
	if len(variables) == 0 {
		return loopReflProof()
	}
	nested := loopExhaustiveCases(variables[1:]...)
	return loopSplitCases(variables[0], nested, loopExhaustiveCases(variables[1:]...))
}

// BaseProof splits on the two free variables left in BaseObligation.
func BaseProof() tt.Proof {
	return loopExhaustiveCases("f0", "s0")
}

// StepProof splits on all four free variables of StepObligation.
func StepProof() tt.Proof {
	return loopExhaustiveCases("f", "f0", "s0", "s")
}

// FuelProof splits on the sole free variable of FuelObligation.
func FuelProof() tt.Proof {
	return loopExhaustiveCases("f")
}

// SafetyProof splits on all four free variables of SafetyObligation.
func SafetyProof() tt.Proof {
	return loopExhaustiveCases("f", "f0", "s0", "s")
}

// ResultProof splits on the two free variables of ResultObligation.
func ResultProof() tt.Proof {
	return loopExhaustiveCases("f0", "s0")
}

func loopTypeEnv() tt.TypeEnv {
	return tt.TypeEnv{
		"s0": tt.BoolType(),
		"f0": tt.BoolType(),
		"s":  tt.BoolType(),
		"f":  tt.BoolType(),
	}
}

// CheckProof checks left == right in the four-Boolean loop environment using
// only tt.CheckProof. It does not evaluate either term.
func CheckProof(left, right tt.Term, certificate tt.Proof) error {
	return tt.CheckProof(loopTypeEnv(), left, right, certificate)
}

// CheckLoopProof checks Base, Step, Fuel, Safety, and Result against true.
// These are model obligations only, not cyclic SSA refinement obligations.
func CheckLoopProof() error {
	obligations := []struct {
		name        string
		term        tt.Term
		certificate tt.Proof
	}{
		{name: "Base", term: BaseObligation(), certificate: BaseProof()},
		{name: "Step", term: StepObligation(), certificate: StepProof()},
		{name: "Fuel", term: FuelObligation(), certificate: FuelProof()},
		{name: "Safety", term: SafetyObligation(), certificate: SafetyProof()},
		{name: "Result", term: ResultObligation(), certificate: ResultProof()},
	}
	for _, obligation := range obligations {
		if err := CheckProof(obligation.term, tt.BoolConst{Value: true}, obligation.certificate); err != nil {
			return fmt.Errorf("loop %s obligation: %w", obligation.name, err)
		}
	}
	return nil
}
