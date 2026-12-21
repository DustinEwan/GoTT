package arith

import (
	"reflect"
	"testing"

	"github.com/DustinEwan/GoTT/internal/tt"
)

func TestT14ClampProof(t *testing.T) {
	if ProofID != "GoTT-ARITH-CLAMP-001" {
		t.Fatalf("ProofID = %q", ProofID)
	}
	certificate := ClampCertificate()
	if certificate.Kind != tt.ProofIntCases || certificate.Variable != "n" || len(certificate.Cases) != 2 {
		t.Fatalf("certificate = %+v, want Int sign cases on n", certificate)
	}
	for index, proofCase := range certificate.Cases {
		if proofCase.Value != (index == 1) || !reflect.DeepEqual(proofCase.Proof, tt.Proof{Kind: tt.ProofRefl}) {
			t.Fatalf("case %d = %+v, want canonical plain Refl leaf", index, proofCase)
		}
	}
	if err := CheckClampProof(); err != nil {
		t.Fatalf("CheckClampProof() error = %v", err)
	}
	if err := CheckProof(NonNegativeTerm(ClampTerm()), tt.BoolConst{Value: true}, certificate); err != nil {
		t.Fatalf("CheckProof() error = %v", err)
	}
}

func TestT14ClampProofRejectsAlteredProofsAndProperties(t *testing.T) {
	trueTerm := tt.BoolConst{Value: true}
	valid := ClampCertificate()
	tests := []struct {
		name        string
		left, right tt.Term
		certificate tt.Proof
	}{
		{name: "top-level reflexivity", left: NonNegativeTerm(ClampTerm()), right: trueTerm, certificate: tt.Proof{Kind: tt.ProofRefl}},
		{name: "missing case", left: NonNegativeTerm(ClampTerm()), right: trueTerm, certificate: tt.Proof{Kind: tt.ProofIntCases, Variable: "n", Cases: valid.Cases[:1]}},
		{name: "duplicate case", left: NonNegativeTerm(ClampTerm()), right: trueTerm, certificate: tt.Proof{Kind: tt.ProofIntCases, Variable: "n", Cases: []tt.ProofCase{valid.Cases[0], valid.Cases[0]}}},
		{name: "wrong case order", left: NonNegativeTerm(ClampTerm()), right: trueTerm, certificate: tt.Proof{Kind: tt.ProofIntCases, Variable: "n", Cases: []tt.ProofCase{valid.Cases[1], valid.Cases[0]}}},
		{name: "wrong variable", left: NonNegativeTerm(ClampTerm()), right: trueTerm, certificate: tt.Proof{Kind: tt.ProofIntCases, Variable: "m", Cases: valid.Cases}},
		{name: "nested leaf", left: NonNegativeTerm(ClampTerm()), right: trueTerm, certificate: tt.Proof{Kind: tt.ProofIntCases, Variable: "n", Cases: []tt.ProofCase{{Value: false, Proof: valid}, {Value: true, Proof: tt.Proof{Kind: tt.ProofRefl}}}}},
		{name: "malformed leaf", left: NonNegativeTerm(ClampTerm()), right: trueTerm, certificate: tt.Proof{Kind: tt.ProofIntCases, Variable: "n", Cases: []tt.ProofCase{{Value: false, Proof: tt.Proof{Kind: tt.ProofRefl, Variable: "n"}}, {Value: true, Proof: tt.Proof{Kind: tt.ProofRefl}}}}},
		{name: "altered clamp", left: NonNegativeTerm(tt.If{Condition: tt.Lss{Left: tt.Var{Name: "n"}, Right: tt.IntConst{Value: 0}}, Then: tt.IntConst{Value: -1}, Else: tt.Var{Name: "n"}}), right: trueTerm, certificate: valid},
		{name: "altered property", left: tt.Lss{Left: ClampTerm(), Right: tt.IntConst{Value: 0}}, right: trueTerm, certificate: valid},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if err := CheckProof(test.left, test.right, test.certificate); err == nil {
				t.Fatal("CheckProof() unexpectedly succeeded")
			}
		})
	}

	if err := tt.CheckProof(tt.TypeEnv{"n": tt.BoolType()}, trueTerm, trueTerm, valid); err == nil {
		t.Fatal("CheckProof() accepted a non-Int case variable")
	}
}

func TestT14ClampProofStopsAtShadowingBinders(t *testing.T) {
	predicate := func() tt.Term {
		return tt.Lss{Left: tt.Var{Name: "n"}, Right: tt.IntConst{Value: 0}}
	}
	shadowed := tt.App{
		Function: tt.Fun{
			Param: "n", ParamType: tt.IntType(), ResultType: tt.BoolType(), Body: predicate(),
		},
		Argument: tt.IntConst{Value: 1},
	}

	// This equality is false for negative n. Rewriting through the shadowing
	// function would incorrectly make both sides equal in both branches.
	if err := CheckProof(shadowed, predicate(), ClampCertificate()); err == nil {
		t.Fatal("CheckProof() rewrote through a shadowing binder")
	}

	// The same shadowed term is unconditionally false after beta reduction;
	// stopping at the binder must not reject a valid proof of false == false.
	if err := CheckProof(shadowed, tt.BoolConst{Value: false}, ClampCertificate()); err != nil {
		t.Fatalf("valid shadowed proof was rejected: %v", err)
	}
}

func TestT14ClampProofNormalizesToFixpoint(t *testing.T) {
	// Beta reduction exposes Lss(n, 0) only after the first rewrite pass.
	// The checker must revisit the result instead of stopping before the
	// branch-local rewrite sees that newly exposed free predicate.
	applied := tt.App{
		Function: tt.Fun{
			Param: "x", ParamType: tt.IntType(), ResultType: tt.BoolType(),
			Body: tt.Lss{Left: tt.Var{Name: "x"}, Right: tt.IntConst{Value: 0}},
		},
		Argument: tt.Var{Name: "n"},
	}
	predicate := tt.Lss{Left: tt.Var{Name: "n"}, Right: tt.IntConst{Value: 0}}
	if err := CheckProof(applied, predicate, ClampCertificate()); err != nil {
		t.Fatalf("fixpoint proof failed: %v", err)
	}
}

func TestT14ClampProofUsesSharedPredicateDAG(t *testing.T) {
	predicate := &tt.Lss{Left: &tt.Var{Name: "n"}, Right: &tt.IntConst{Value: 0}}
	clamp := &tt.If{
		Condition: predicate,
		Then:      &tt.IntConst{Value: 0},
		Else:      &tt.Var{Name: "n"},
	}
	property := NonNegativeTerm(clamp)
	if err := CheckProof(property, tt.BoolConst{Value: true}, ClampCertificate()); err != nil {
		t.Fatalf("shared-DAG proof failed: %v", err)
	}
}
