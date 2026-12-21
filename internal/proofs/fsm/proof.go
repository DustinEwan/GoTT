// Package fsm provides checked TT certificates for the one-bit FSM.
package fsm

import "github.com/DustinEwan/GoTT/internal/tt"

// StepTerm is the TT model of Step(state, event): if state then event else
// false. It is deliberately expressed with conditionals, not a separate And
// operation.
func StepTerm() tt.Term {
	return tt.If{
		Condition: tt.Var{Name: "state"},
		Then:      tt.Var{Name: "event"},
		Else:      tt.BoolConst{Value: false},
	}
}

// InvariantTerm returns !s as a conditional TT term.
func InvariantTerm(s tt.Term) tt.Term {
	return tt.If{
		Condition: s,
		Then:      tt.BoolConst{Value: false},
		Else:      tt.BoolConst{Value: true},
	}
}

// SafetyPredicate returns s == false as a TT equality term.
func SafetyPredicate(s tt.Term) tt.Term {
	return tt.Eq{
		Left:  s,
		Right: tt.BoolConst{Value: false},
	}
}

// baseObligation is I(false), whose equality with true is the base case.
func baseObligation() tt.Term {
	return InvariantTerm(tt.BoolConst{Value: false})
}

// stepObligation is If(I(state), I(StepTerm()), true). It is true exactly
// when the invariant is preserved by one transition.
func stepObligation() tt.Term {
	return tt.If{
		Condition: InvariantTerm(tt.Var{Name: "state"}),
		Then:      InvariantTerm(StepTerm()),
		Else:      tt.BoolConst{Value: true},
	}
}

// safetyObligation is If(I(state), SafetyPredicate(state), true). It is true
// exactly when every state satisfying the invariant is safe.
func safetyObligation() tt.Term {
	return tt.If{
		Condition: InvariantTerm(tt.Var{Name: "state"}),
		Then:      SafetyPredicate(tt.Var{Name: "state"}),
		Else:      tt.BoolConst{Value: true},
	}
}

// conjoin encodes Boolean conjunction with If and false on failure.
func conjoin(left, right tt.Term) tt.Term {
	return tt.If{
		Condition: left,
		Then:      right,
		Else:      tt.BoolConst{Value: false},
	}
}

// CertificateTerm conjoins the base, step, and safety obligation terms. Each
// obligation term is true precisely when its corresponding equality with true
// holds, so CertificateTerm == true is the combined certificate.
func CertificateTerm() tt.Term {
	return conjoin(
		baseObligation(),
		conjoin(stepObligation(), safetyObligation()),
	)
}

func reflProof() tt.Proof {
	return tt.Proof{Kind: tt.ProofRefl}
}

func booleanCases(variable string, falseProof, trueProof tt.Proof) tt.Proof {
	return tt.Proof{
		Kind:     tt.ProofCases,
		Variable: variable,
		Cases: []tt.ProofCase{
			{Value: false, Proof: falseProof},
			{Value: true, Proof: trueProof},
		},
	}
}

func eventCases() tt.Proof {
	return booleanCases("event", reflProof(), reflProof())
}

// CertificateProof splits on state and then event. After substitution every
// leaf is a plain reflexivity proof; no evaluator is used by the checker.
func CertificateProof() tt.Proof {
	return booleanCases("state", eventCases(), eventCases())
}

// TransitionProof is an independent finite case proof for StepTerm. It is
// suitable for an SSA property whose expected term is StepTerm and whose actual
// root is the extracted transition, rather than a self-referential Root.Term /
// Refl property.
func TransitionProof() tt.Proof {
	return booleanCases("state", eventCases(), eventCases())
}

func safetyProof() tt.Proof {
	return booleanCases("state", reflProof(), reflProof())
}

func fsmTypeEnv() tt.TypeEnv {
	return tt.TypeEnv{
		"state": tt.BoolType(),
		"event": tt.BoolType(),
	}
}

// CheckProof checks left == right in the FSM Boolean environment using the
// supplied proof. It deliberately uses only the TT proof checker.
func CheckProof(left, right tt.Term, proof tt.Proof) error {
	return tt.CheckProof(fsmTypeEnv(), left, right, proof)
}

// CheckFSMProof checks the base, step, and safety obligations and then checks
// their combined certificate. The safety claim is for the fixed InitialState;
// it does not assert safety from an arbitrary initial state.
func CheckFSMProof() error {
	env := fsmTypeEnv()
	trueTerm := tt.BoolConst{Value: true}
	if err := tt.CheckProof(env, baseObligation(), trueTerm, reflProof()); err != nil {
		return err
	}
	if err := tt.CheckProof(env, stepObligation(), trueTerm, TransitionProof()); err != nil {
		return err
	}
	if err := tt.CheckProof(env, safetyObligation(), trueTerm, safetyProof()); err != nil {
		return err
	}
	return tt.CheckProof(env, CertificateTerm(), trueTerm, CertificateProof())
}
