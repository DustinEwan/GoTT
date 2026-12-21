// Package guard provides a model-only TT proof for the Boolean guard.
package guard

import "github.com/DustinEwan/GoTT/internal/tt"

// AllowTerm is the TT model of Allow(active, pending): if pending then false
// else active.
func AllowTerm() tt.Term {
	return tt.If{
		Condition: tt.Var{Name: "pending"},
		Then:      tt.BoolConst{Value: false},
		Else:      tt.Var{Name: "active"},
	}
}

// ExpectedTerm is the TT model of active && !pending, expressed using
// conditionals rather than a separate Boolean operation.
func ExpectedTerm() tt.Term {
	return tt.If{
		Condition: tt.Var{Name: "active"},
		Then: tt.If{
			Condition: tt.Var{Name: "pending"},
			Then:      tt.BoolConst{Value: false},
			Else:      tt.BoolConst{Value: true},
		},
		Else: tt.BoolConst{Value: false},
	}
}

// AllowCertificate proves AllowTerm == ExpectedTerm by splitting on active
// and then pending. Every branch ends in reflexivity after substitution and
// normalization, so the four Boolean input pairs are covered.
func AllowCertificate() tt.Proof {
	return tt.Proof{
		Kind:     tt.ProofCases,
		Variable: "active",
		Cases: []tt.ProofCase{
			{Value: false, Proof: pendingCertificate()},
			{Value: true, Proof: pendingCertificate()},
		},
	}
}

func pendingCertificate() tt.Proof {
	return tt.Proof{
		Kind:     tt.ProofCases,
		Variable: "pending",
		Cases: []tt.ProofCase{
			{Value: false, Proof: tt.Proof{Kind: tt.ProofRefl}},
			{Value: true, Proof: tt.Proof{Kind: tt.ProofRefl}},
		},
	}
}

// CheckProof checks left == expected using the guard's Boolean type
// environment and the supplied certificate. It deliberately uses the TT
// proof checker, not evaluation, as the proof mechanism.
func CheckProof(left, expected tt.Term, certificate tt.Proof) error {
	env := tt.TypeEnv{
		"active":  tt.BoolType(),
		"pending": tt.BoolType(),
	}
	return tt.CheckProof(env, left, expected, certificate)
}

// CheckAllowProof checks the model equality for all four active/pending
// Boolean input pairs. This is a TT-model result only; it does not check SSA
// translation, refinement, or the Go implementation.
func CheckAllowProof() error {
	return CheckProof(AllowTerm(), ExpectedTerm(), AllowCertificate())
}
