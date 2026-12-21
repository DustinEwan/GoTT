// Package arith provides a model-only TT certificate for the Clamp lower bound.
package arith

import "github.com/DustinEwan/GoTT/internal/tt"

// ProofID identifies the pinned Clamp sign-decision proof slice.
const ProofID = "GoTT-ARITH-CLAMP-001"

// ClampTerm is the TT model of Clamp(n int) int. The condition is exactly
// n < 0, the negative arm returns zero, and the other arm returns n.
func ClampTerm() tt.Term {
	return tt.If{
		Condition: tt.Lss{Left: tt.Var{Name: "n"}, Right: tt.IntConst{Value: 0}},
		Then:      tt.IntConst{Value: 0},
		Else:      tt.Var{Name: "n"},
	}
}

// NonNegativeTerm(x) is the TT model of not(x < 0), expressed with the
// existing conditional and comparison terms rather than a new Boolean operator.
func NonNegativeTerm(x tt.Term) tt.Term {
	return tt.If{
		Condition: tt.Lss{Left: x, Right: tt.IntConst{Value: 0}},
		Then:      tt.BoolConst{Value: false},
		Else:      tt.BoolConst{Value: true},
	}
}

// ClampCertificate splits on the two exhaustive sign regions of n. The two
// leaves are deliberately plain reflexivity proofs; no integer values are
// enumerated or substituted.
func ClampCertificate() tt.Proof {
	return tt.Proof{
		Kind:     tt.ProofIntCases,
		Variable: "n",
		Cases: []tt.ProofCase{
			{Value: false, Proof: tt.Proof{Kind: tt.ProofRefl}},
			{Value: true, Proof: tt.Proof{Kind: tt.ProofRefl}},
		},
	}
}

func arithTypeEnv() tt.TypeEnv {
	return tt.TypeEnv{"n": tt.IntType()}
}

// CheckProof checks left == right in the Clamp integer environment using only
// the TT proof checker. It does not use production evaluation.
func CheckProof(left, right tt.Term, certificate tt.Proof) error {
	return tt.CheckProof(arithTypeEnv(), left, right, certificate)
}

// CheckClampProof checks the one-sided property 0 <= Clamp(n), for every Int
// n, as NonNegativeTerm(ClampTerm()) == true. This is a TT model-only symbolic
// decision proof over two sign regions, not an SSA-to-TT refinement claim.
func CheckClampProof() error {
	return CheckProof(NonNegativeTerm(ClampTerm()), tt.BoolConst{Value: true}, ClampCertificate())
}
