package fsm

import (
	"errors"
	"reflect"
	"testing"

	fsmexample "github.com/DustinEwan/GoTT/examples/fsm"
	"github.com/DustinEwan/GoTT/internal/tt"
)

func TestStepAndPredicateStructures(t *testing.T) {
	wantStep := tt.If{
		Condition: tt.Var{Name: "state"},
		Then:      tt.Var{Name: "event"},
		Else:      tt.BoolConst{Value: false},
	}
	if got := StepTerm(); !reflect.DeepEqual(got, wantStep) {
		t.Fatalf("StepTerm() = %#v, want %#v", got, wantStep)
	}

	state := tt.Var{Name: "state"}
	wantInvariant := tt.If{
		Condition: state,
		Then:      tt.BoolConst{Value: false},
		Else:      tt.BoolConst{Value: true},
	}
	if got := InvariantTerm(state); !reflect.DeepEqual(got, wantInvariant) {
		t.Fatalf("InvariantTerm(state) = %#v, want %#v", got, wantInvariant)
	}
	wantSafety := tt.Eq{Left: state, Right: tt.BoolConst{Value: false}}
	if got := SafetyPredicate(state); !reflect.DeepEqual(got, wantSafety) {
		t.Fatalf("SafetyPredicate(state) = %#v, want %#v", got, wantSafety)
	}
}

func TestCertificateTermStructure(t *testing.T) {
	state := tt.Var{Name: "state"}
	event := tt.Var{Name: "event"}
	base := tt.If{
		Condition: tt.BoolConst{Value: false},
		Then:      tt.BoolConst{Value: false},
		Else:      tt.BoolConst{Value: true},
	}
	invariantState := tt.If{
		Condition: state,
		Then:      tt.BoolConst{Value: false},
		Else:      tt.BoolConst{Value: true},
	}
	step := tt.If{
		Condition: invariantState,
		Then: tt.If{
			Condition: tt.If{
				Condition: state,
				Then:      event,
				Else:      tt.BoolConst{Value: false},
			},
			Then: tt.BoolConst{Value: false},
			Else: tt.BoolConst{Value: true},
		},
		Else: tt.BoolConst{Value: true},
	}
	safety := tt.If{
		Condition: invariantState,
		Then:      tt.Eq{Left: state, Right: tt.BoolConst{Value: false}},
		Else:      tt.BoolConst{Value: true},
	}
	want := tt.If{
		Condition: base,
		Then: tt.If{
			Condition: step,
			Then:      safety,
			Else:      tt.BoolConst{Value: false},
		},
		Else: tt.BoolConst{Value: false},
	}
	if got := CertificateTerm(); !reflect.DeepEqual(got, want) {
		t.Fatalf("CertificateTerm() = %#v, want independently constructed %#v", got, want)
	}
}

func TestCertificateAndTransitionProofStructures(t *testing.T) {
	for _, test := range []struct {
		name  string
		proof tt.Proof
	}{
		{name: "certificate", proof: CertificateProof()},
		{name: "transition", proof: TransitionProof()},
	} {
		t.Run(test.name, func(t *testing.T) {
			requireNestedBooleanProof(t, test.proof, "state", "event")
		})
	}
}

func requireNestedBooleanProof(t *testing.T, proof tt.Proof, outer, inner string) {
	t.Helper()
	if proof.Kind != tt.ProofCases || proof.Variable != outer || len(proof.Cases) != 2 {
		t.Fatalf("outer proof = %+v, want two %s cases", proof, outer)
	}
	for i, value := range []bool{false, true} {
		proofCase := proof.Cases[i]
		if proofCase.Value != value {
			t.Errorf("outer case %d value = %t, want %t", i, proofCase.Value, value)
		}
		nested := proofCase.Proof
		if nested.Kind != tt.ProofCases || nested.Variable != inner || len(nested.Cases) != 2 {
			t.Errorf("outer case %d nested proof = %+v, want two %s cases", i, nested, inner)
			continue
		}
		for j, nestedValue := range []bool{false, true} {
			nestedCase := nested.Cases[j]
			if nestedCase.Value != nestedValue {
				t.Errorf("outer case %d inner case %d value = %t, want %t", i, j, nestedCase.Value, nestedValue)
			}
			leaf := nestedCase.Proof
			if leaf.Kind != tt.ProofRefl || leaf.Variable != "" || len(leaf.Cases) != 0 {
				t.Errorf("outer case %d inner case %d leaf = %+v, want plain ProofRefl", i, j, leaf)
			}
		}
	}
}

func TestCheckFSMProofAndIndividualObligations(t *testing.T) {
	if err := CheckFSMProof(); err != nil {
		t.Fatalf("CheckFSMProof() error = %v", err)
	}
	trueTerm := tt.BoolConst{Value: true}
	if err := CheckProof(baseObligation(), trueTerm, reflProof()); err != nil {
		t.Errorf("base obligation proof error = %v", err)
	}
	if err := CheckProof(stepObligation(), trueTerm, TransitionProof()); err != nil {
		t.Errorf("step obligation proof error = %v", err)
	}
	if err := CheckProof(safetyObligation(), trueTerm, safetyProof()); err != nil {
		t.Errorf("safety obligation proof error = %v", err)
	}
	if err := CheckProof(CertificateTerm(), trueTerm, CertificateProof()); err != nil {
		t.Errorf("combined certificate proof error = %v", err)
	}
	if err := CheckProof(StepTerm(), StepTerm(), TransitionProof()); err != nil {
		t.Errorf("transition property proof error = %v", err)
	}
}

func TestCheckProofRejectsChangedResults(t *testing.T) {
	changedStep := StepTerm().(tt.If)
	changedStep.Then = tt.BoolConst{Value: false}
	if err := CheckProof(StepTerm(), changedStep, TransitionProof()); !errors.Is(err, tt.ErrTypeMismatch) {
		t.Fatalf("changed StepTerm result error = %v, want tt.ErrTypeMismatch", err)
	}
	if err := CheckProof(CertificateTerm(), tt.BoolConst{Value: false}, CertificateProof()); !errors.Is(err, tt.ErrTypeMismatch) {
		t.Fatalf("changed certificate result error = %v, want tt.ErrTypeMismatch", err)
	}
}

func TestCheckProofRejectsTamperedCertificates(t *testing.T) {
	tests := []struct {
		name   string
		mutate func(*tt.Proof)
		want   error
	}{
		{
			name: "outer missing case",
			mutate: func(proof *tt.Proof) {
				proof.Cases = proof.Cases[:1]
			},
			want: tt.ErrIllFormed,
		},
		{
			name: "outer duplicate case",
			mutate: func(proof *tt.Proof) {
				proof.Cases[1].Value = false
			},
			want: tt.ErrIllFormed,
		},
		{
			name: "inner missing case",
			mutate: func(proof *tt.Proof) {
				inner := proof.Cases[0].Proof
				inner.Cases = inner.Cases[:1]
				proof.Cases[0].Proof = inner
			},
			want: tt.ErrIllFormed,
		},
		{
			name: "inner duplicate case",
			mutate: func(proof *tt.Proof) {
				inner := proof.Cases[0].Proof
				inner.Cases[1].Value = false
				proof.Cases[0].Proof = inner
			},
			want: tt.ErrIllFormed,
		},
		{
			name: "bad leaf",
			mutate: func(proof *tt.Proof) {
				inner := proof.Cases[0].Proof
				inner.Cases[0].Proof = tt.Proof{}
				proof.Cases[0].Proof = inner
			},
			want: tt.ErrIllFormed,
		},
		{
			name: "wrong outer variable",
			mutate: func(proof *tt.Proof) {
				proof.Variable = "missing"
			},
			want: tt.ErrUnboundVariable,
		},
		{
			name: "wrong inner variable",
			mutate: func(proof *tt.Proof) {
				inner := proof.Cases[0].Proof
				inner.Variable = "missing"
				proof.Cases[0].Proof = inner
			},
			want: tt.ErrUnboundVariable,
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			proof := CertificateProof()
			test.mutate(&proof)
			err := CheckProof(CertificateTerm(), tt.BoolConst{Value: true}, proof)
			if !errors.Is(err, test.want) {
				t.Fatalf("CheckProof() error = %v, want errors.Is(_, %v)", err, test.want)
			}
		})
	}
}

func TestTamperedCertificateTermIsRejected(t *testing.T) {
	certificate := CertificateTerm().(tt.If)
	inner := certificate.Then.(tt.If)
	safety := inner.Then.(tt.If)
	safety.Else = tt.BoolConst{Value: false}
	inner.Then = safety
	certificate.Then = inner
	if err := CheckProof(certificate, tt.BoolConst{Value: true}, CertificateProof()); !errors.Is(err, tt.ErrTypeMismatch) {
		t.Fatalf("tampered CertificateTerm error = %v, want tt.ErrTypeMismatch", err)
	}
}

func TestTruthTableDifferentialWithEvalOracle(t *testing.T) {
	// Eval is used only as a test oracle. Production proof checking above uses
	// tt.CheckProof and never calls Eval.
	tests := []struct {
		state, event bool
		step         bool
	}{
		{state: false, event: false, step: false},
		{state: false, event: true, step: false},
		{state: true, event: false, step: false},
		{state: true, event: true, step: true},
	}
	for _, test := range tests {
		t.Run(testName(test.state, test.event), func(t *testing.T) {
			env := tt.Environment{
				"state": tt.BoolValue(test.state),
				"event": tt.BoolValue(test.event),
			}
			evalBoolean := func(term tt.Term) bool {
				value, err := tt.Eval(term, env)
				if err != nil {
					t.Fatalf("tt.Eval() error = %v", err)
				}
				result, ok := value.Bool()
				if !ok {
					t.Fatalf("tt.Eval() returned %s, want Bool", value.Type())
				}
				return result
			}
			if got := fsmexample.Step(test.state, test.event); got != test.step {
				t.Errorf("examples/fsm.Step() = %t, want %t", got, test.step)
			}
			if got := evalBoolean(StepTerm()); got != test.step {
				t.Errorf("StepTerm Eval = %t, want %t", got, test.step)
			}
			if got := evalBoolean(InvariantTerm(tt.Var{Name: "state"})); got != !test.state {
				t.Errorf("InvariantTerm Eval = %t, want %t", got, !test.state)
			}
			if got := evalBoolean(SafetyPredicate(tt.Var{Name: "state"})); got != !test.state {
				t.Errorf("SafetyPredicate Eval = %t, want %t", got, !test.state)
			}
			if got := evalBoolean(CertificateTerm()); !got {
				t.Error("CertificateTerm Eval = false, want true for every input")
			}
		})
	}
}

func testName(state, event bool) string {
	if state {
		if event {
			return "state=true,event=true"
		}
		return "state=true,event=false"
	}
	if event {
		return "state=false,event=true"
	}
	return "state=false,event=false"
}
