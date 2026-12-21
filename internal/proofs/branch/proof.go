// Package branch provides checked TT certificates for the branch/phi example.
package branch

import "github.com/DustinEwan/GoTT/internal/tt"

// ProofID identifies the pinned branch Toggle proof slice.
const ProofID = "GoTT-BRANCH-TOGGLE-001"

// ToggleTerm is the TT model of Toggle(condition, value). The true arm is
// !value and the false arm is value.
func ToggleTerm() tt.Term {
	return tt.If{
		Condition: tt.Var{Name: "condition"},
		Then: tt.If{
			Condition: tt.Var{Name: "value"},
			Then:      tt.BoolConst{Value: false},
			Else:      tt.BoolConst{Value: true},
		},
		Else: tt.Var{Name: "value"},
	}
}

// ExpectedTerm is an independently constructed TT model of the same four-row
// Boolean function. Its top-level conditional is on value rather than on the
// extracted root's condition, so top-level reflexivity is not a valid proof.
func ExpectedTerm() tt.Term {
	return tt.If{
		Condition: tt.Var{Name: "value"},
		Then: tt.If{
			Condition: tt.Var{Name: "condition"},
			Then:      tt.BoolConst{Value: false},
			Else:      tt.BoolConst{Value: true},
		},
		Else: tt.Var{Name: "condition"},
	}
}

func reflProof() tt.Proof {
	return tt.Proof{Kind: tt.ProofRefl}
}

func valueCases() tt.Proof {
	return tt.Proof{
		Kind:     tt.ProofCases,
		Variable: "value",
		Cases: []tt.ProofCase{
			{Value: false, Proof: reflProof()},
			{Value: true, Proof: reflProof()},
		},
	}
}

// ToggleCertificate proves ToggleTerm == ExpectedTerm by splitting on
// condition and then value. Every leaf is plain reflexivity after substitution
// and normalization; the certificate does not use the evaluator.
func ToggleCertificate() tt.Proof {
	return tt.Proof{
		Kind:     tt.ProofCases,
		Variable: "condition",
		Cases: []tt.ProofCase{
			{Value: false, Proof: valueCases()},
			{Value: true, Proof: valueCases()},
		},
	}
}

func toggleTypeEnv() tt.TypeEnv {
	return tt.TypeEnv{
		"condition": tt.BoolType(),
		"value":     tt.BoolType(),
	}
}

// CheckProof checks left == right in the Toggle Boolean environment using the
// supplied certificate. It deliberately uses only the TT proof checker.
func CheckProof(left, right tt.Term, certificate tt.Proof) error {
	return tt.CheckProof(toggleTypeEnv(), left, right, certificate)
}

// CheckToggleProof checks the independent Toggle model equality for all four
// Boolean input pairs. It does not check extraction or SSA refinement.
func CheckToggleProof() error {
	return CheckProof(ToggleTerm(), ExpectedTerm(), ToggleCertificate())
}
