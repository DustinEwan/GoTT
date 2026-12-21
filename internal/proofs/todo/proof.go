// Package todo provides independently constructed TT terms and checked
// Boolean certificates for the pure todo Next and Reset transitions.
package todo

import "github.com/DustinEwan/GoTT/internal/tt"

const (
	// NextProofID identifies the independent Next transition proof.
	NextProofID = "GoTT-TODO-NEXT-001"
	// ResetProofID identifies the independent Reset transition proof.
	ResetProofID = "GoTT-TODO-RESET-001"
)

// NextTerm is the straightforward TT model of Next(done, toggle): when
// toggle is true return !done, and otherwise return done.
func NextTerm() tt.Term {
	return tt.If{
		Condition: tt.Var{Name: "toggle"},
		Then: tt.If{
			Condition: tt.Var{Name: "done"},
			Then:      tt.BoolConst{Value: false},
			Else:      tt.BoolConst{Value: true},
		},
		Else: tt.Var{Name: "done"},
	}
}

// ExpectedNextTerm is an independently constructed TT model of Next. Its
// top-level conditional is on done rather than toggle, so it is not a
// self-referential Root.Term plus reflexivity property.
func ExpectedNextTerm() tt.Term {
	return tt.If{
		Condition: tt.Var{Name: "done"},
		Then: tt.If{
			Condition: tt.Var{Name: "toggle"},
			Then:      tt.BoolConst{Value: false},
			Else:      tt.BoolConst{Value: true},
		},
		Else: tt.Var{Name: "toggle"},
	}
}

// ResetTerm is the straightforward TT model of Reset(done, reset): reset
// clears the completion flag, while a false reset preserves done.
func ResetTerm() tt.Term {
	return tt.If{
		Condition: tt.Var{Name: "reset"},
		Then:      tt.BoolConst{Value: false},
		Else:      tt.Var{Name: "done"},
	}
}

// ExpectedResetTerm is an independently constructed TT model of Reset. Its
// top-level conditional is on done rather than reset, so it is not a
// self-referential Root.Term plus reflexivity property.
func ExpectedResetTerm() tt.Term {
	return tt.If{
		Condition: tt.Var{Name: "done"},
		Then: tt.If{
			Condition: tt.Var{Name: "reset"},
			Then:      tt.BoolConst{Value: false},
			Else:      tt.BoolConst{Value: true},
		},
		Else: tt.BoolConst{Value: false},
	}
}

func reflProof() tt.Proof {
	return tt.Proof{Kind: tt.ProofRefl}
}

// booleanCases splits on variable and gives both Boolean values a canonical
// reflexivity leaf. The caller supplies a fresh proof for each outer branch.
func booleanCases(variable string) tt.Proof {
	return tt.Proof{
		Kind:     tt.ProofCases,
		Variable: variable,
		Cases: []tt.ProofCase{
			{Value: false, Proof: reflProof()},
			{Value: true, Proof: reflProof()},
		},
	}
}

// NextCertificate proves NextTerm == ExpectedNextTerm by splitting on done
// and then toggle. Substitution and normalization make all four leaves plain
// reflexivity obligations; the certificate does not use the evaluator.
func NextCertificate() tt.Proof {
	return tt.Proof{
		Kind:     tt.ProofCases,
		Variable: "done",
		Cases: []tt.ProofCase{
			{Value: false, Proof: booleanCases("toggle")},
			{Value: true, Proof: booleanCases("toggle")},
		},
	}
}

// ResetCertificate proves ResetTerm == ExpectedResetTerm by splitting on done
// and then reset. Substitution and normalization make all four leaves plain
// reflexivity obligations; the certificate does not use the evaluator.
func ResetCertificate() tt.Proof {
	return tt.Proof{
		Kind:     tt.ProofCases,
		Variable: "done",
		Cases: []tt.ProofCase{
			{Value: false, Proof: booleanCases("reset")},
			{Value: true, Proof: booleanCases("reset")},
		},
	}
}

func nextTypeEnv() tt.TypeEnv {
	return tt.TypeEnv{
		"done":   tt.BoolType(),
		"toggle": tt.BoolType(),
	}
}

func resetTypeEnv() tt.TypeEnv {
	return tt.TypeEnv{
		"done":  tt.BoolType(),
		"reset": tt.BoolType(),
	}
}

// CheckNextProperty statically checks left == expected in the Next Boolean
// environment using the supplied certificate. It is suitable for checking an
// extracted root against ExpectedNextTerm without using tt.Eval.
func CheckNextProperty(left, expected tt.Term, certificate tt.Proof) error {
	return tt.CheckProof(nextTypeEnv(), left, expected, certificate)
}

// CheckResetProperty statically checks left == expected in the Reset Boolean
// environment using the supplied certificate. It is suitable for checking an
// extracted root against ExpectedResetTerm without using tt.Eval.
func CheckResetProperty(left, expected tt.Term, certificate tt.Proof) error {
	return tt.CheckProof(resetTypeEnv(), left, expected, certificate)
}

// CheckNextProof checks the independent Next model equality for all four
// Boolean input pairs. This is a TT-model proof, not an SSA refinement claim.
func CheckNextProof() error {
	return tt.CheckProof(nextTypeEnv(), NextTerm(), ExpectedNextTerm(), NextCertificate())
}

// CheckResetProof checks the independent Reset model equality for all four
// Boolean input pairs. This is a TT-model proof, not an SSA refinement claim.
func CheckResetProof() error {
	return tt.CheckProof(resetTypeEnv(), ResetTerm(), ExpectedResetTerm(), ResetCertificate())
}
