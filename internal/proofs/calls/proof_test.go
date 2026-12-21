package calls

import (
	"errors"
	"reflect"
	"testing"

	"github.com/DustinEwan/GoTT/internal/tt"
)

func TestPinnedMetadata(t *testing.T) {
	metadata := Metadata()
	if metadata.ID != "GoTT-CALLCHAIN-DOUBLENOT-001" || metadata.PackagePath != "github.com/DustinEwan/GoTT/examples/calls" {
		t.Fatalf("metadata identity = %+v", metadata)
	}
	if metadata.Root != "Outer" || metadata.Callee != "Inner" || metadata.Source != "examples/calls/calls.go" {
		t.Fatalf("metadata declarations/source = %+v", metadata)
	}
	if metadata.SourceSHA256 != "e195e770a662d77ac1cd222bae03b7a8b5dfda961dea697f3c0715e3e35f0ff5" {
		t.Fatalf("metadata source SHA-256 = %q", metadata.SourceSHA256)
	}
	if metadata.Classification != "model-only" || DeclaredFunctions()[0] != "Outer" || DeclaredFunctions()[1] != "Inner" {
		t.Fatalf("metadata scope/declarations = %+v, %v", metadata, DeclaredFunctions())
	}
}

func TestExplicitFunAppModels(t *testing.T) {
	inner := InnerFun()
	if inner.Param != "value" || inner.ParamType != tt.BoolType() || inner.ResultType != tt.BoolType() {
		t.Fatalf("InnerFun signature = %+v", inner)
	}
	innerApplication, ok := inner.Body.(tt.App)
	if !ok {
		t.Fatalf("InnerFun body = %T, want tt.App", inner.Body)
	}
	if _, ok := innerApplication.Function.(tt.Fun); !ok {
		t.Fatalf("InnerFun application function = %T, want explicit tt.Fun", innerApplication.Function)
	}

	outer := OuterFun()
	outerApplication, ok := outer.Body.(tt.App)
	if !ok {
		t.Fatalf("OuterFun body = %T, want tt.App", outer.Body)
	}
	if !reflect.DeepEqual(outerApplication.Function, InnerFun()) {
		t.Fatalf("OuterFun callee = %#v, want InnerFun", outerApplication.Function)
	}
	if _, ok := outerApplication.Argument.(tt.App); !ok {
		t.Fatalf("OuterFun argument = %T, want explicit NotTerm application", outerApplication.Argument)
	}
}

func TestCheckCallChainProof(t *testing.T) {
	if err := CheckCallChainProof(); err != nil {
		t.Fatalf("CheckCallChainProof() error = %v", err)
	}
	if err := CheckInnerPostcondition(InnerTerm(), InnerExpectedTerm(), InnerCertificate()); err != nil {
		t.Fatalf("inner postcondition error = %v", err)
	}
	if err := CheckComposedPostcondition(OuterTerm(), OuterExpectedTerm(), OuterCertificate()); err != nil {
		t.Fatalf("composed postcondition error = %v", err)
	}
}

func TestWrongPostconditionsAreRejected(t *testing.T) {
	if err := CheckInnerPostcondition(InnerTerm(), OuterExpectedTerm(), InnerCertificate()); err == nil {
		t.Fatal("inner check accepted Inner(value) == value")
	}
	if err := CheckComposedPostcondition(OuterTerm(), InnerExpectedTerm(), OuterCertificate()); err == nil {
		t.Fatal("composed check accepted Outer(value) == !value")
	}
}

func TestAlteredCalleeIsRejected(t *testing.T) {
	identity := tt.Fun{
		Param:      "value",
		ParamType:  tt.BoolType(),
		ResultType: tt.BoolType(),
		Body:       tt.Var{Name: "value"},
	}
	altered := OuterFun()
	application := altered.Body.(tt.App)
	application.Function = identity
	altered.Body = application
	left := tt.App{Function: altered, Argument: tt.Var{Name: "value"}}
	if err := CheckComposedPostcondition(left, OuterExpectedTerm(), OuterCertificate()); err == nil {
		t.Fatal("composed check accepted an altered callee")
	}
}

func TestMalformedProofsAreRejected(t *testing.T) {
	tests := []struct {
		name   string
		mutate func(*tt.Proof)
	}{
		{name: "missing case", mutate: func(proof *tt.Proof) { proof.Cases = proof.Cases[:1] }},
		{name: "duplicate case", mutate: func(proof *tt.Proof) { proof.Cases[1].Value = false }},
		{name: "wrong variable", mutate: func(proof *tt.Proof) { proof.Variable = "other" }},
		{name: "bad leaf", mutate: func(proof *tt.Proof) { proof.Cases[0].Proof = tt.Proof{} }},
		{name: "wrong leaf kind", mutate: func(proof *tt.Proof) { proof.Cases[1].Proof.Kind = tt.ProofCases }},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			proof := InnerCertificate()
			test.mutate(&proof)
			if err := CheckInnerPostcondition(InnerTerm(), InnerExpectedTerm(), proof); err == nil {
				t.Fatal("inner check accepted malformed certificate")
			}
			proof = OuterCertificate()
			test.mutate(&proof)
			if err := CheckComposedPostcondition(OuterTerm(), OuterExpectedTerm(), proof); err == nil {
				t.Fatal("composed check accepted malformed certificate")
			}
		})
	}
}

func TestCheckProofPropagatesTTErrors(t *testing.T) {
	if err := CheckProof(InnerTerm(), InnerExpectedTerm(), InnerCertificate()); err != nil {
		t.Fatalf("valid proof error = %v", err)
	}
	if err := CheckProof(InnerTerm(), tt.BoolConst{Value: true}, InnerCertificate()); !errors.Is(err, tt.ErrTypeMismatch) {
		t.Fatalf("wrong postcondition error = %v, want tt.ErrTypeMismatch", err)
	}
}
