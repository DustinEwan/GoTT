package branch

import (
	"errors"
	"reflect"
	"testing"

	"github.com/DustinEwan/GoTT/internal/tt"
)

func TestToggleCertificateStructure(t *testing.T) {
	certificate := ToggleCertificate()
	if certificate.Kind != tt.ProofCases || certificate.Variable != "condition" {
		t.Fatalf("outer proof = %+v, want condition case split", certificate)
	}
	if len(certificate.Cases) != 2 {
		t.Fatalf("outer case count = %d, want 2", len(certificate.Cases))
	}
	for outerIndex, outerValue := range []bool{false, true} {
		outerCase := certificate.Cases[outerIndex]
		if outerCase.Value != outerValue {
			t.Errorf("outer case %d value = %t, want %t", outerIndex, outerCase.Value, outerValue)
		}
		inner := outerCase.Proof
		if inner.Kind != tt.ProofCases || inner.Variable != "value" {
			t.Errorf("outer case %d inner proof = %+v, want value case split", outerIndex, inner)
		}
		if len(inner.Cases) != 2 {
			t.Errorf("outer case %d inner case count = %d, want 2", outerIndex, len(inner.Cases))
			continue
		}
		for innerIndex, innerValue := range []bool{false, true} {
			innerCase := inner.Cases[innerIndex]
			if innerCase.Value != innerValue {
				t.Errorf("outer case %d inner case %d value = %t, want %t", outerIndex, innerIndex, innerCase.Value, innerValue)
			}
			if innerCase.Proof.Kind != tt.ProofRefl || innerCase.Proof.Variable != "" || len(innerCase.Proof.Cases) != 0 {
				t.Errorf("outer case %d inner case %d leaf = %+v, want plain reflexivity", outerIndex, innerIndex, innerCase.Proof)
			}
		}
	}
}

func TestToggleTermsMatchLiteralTruthTable(t *testing.T) {
	tests := []struct {
		condition, value bool
		want             bool
	}{
		{condition: false, value: false, want: false},
		{condition: false, value: true, want: true},
		{condition: true, value: false, want: true},
		{condition: true, value: true, want: false},
	}
	for _, test := range tests {
		env := tt.Environment{
			"condition": tt.BoolValue(test.condition),
			"value":     tt.BoolValue(test.value),
		}
		for _, term := range []struct {
			name string
			term tt.Term
		}{{"ToggleTerm", ToggleTerm()}, {"ExpectedTerm", ExpectedTerm()}} {
			value, err := tt.Eval(term.term, env)
			if err != nil {
				t.Fatalf("tt.Eval(%s) error = %v", term.name, err)
			}
			got, ok := value.Bool()
			if !ok || got != test.want {
				t.Errorf("%s(%t, %t) = %t, want %t", term.name, test.condition, test.value, got, test.want)
			}
		}
	}
}

func TestToggleTermStructuresAreIndependent(t *testing.T) {
	wantToggle := tt.If{
		Condition: tt.Var{Name: "condition"},
		Then: tt.If{
			Condition: tt.Var{Name: "value"},
			Then:      tt.BoolConst{Value: false},
			Else:      tt.BoolConst{Value: true},
		},
		Else: tt.Var{Name: "value"},
	}
	wantExpected := tt.If{
		Condition: tt.Var{Name: "value"},
		Then: tt.If{
			Condition: tt.Var{Name: "condition"},
			Then:      tt.BoolConst{Value: false},
			Else:      tt.BoolConst{Value: true},
		},
		Else: tt.Var{Name: "condition"},
	}
	if got := ToggleTerm(); !reflect.DeepEqual(got, wantToggle) {
		t.Fatalf("ToggleTerm() = %#v, want %#v", got, wantToggle)
	}
	if got := ExpectedTerm(); !reflect.DeepEqual(got, wantExpected) {
		t.Fatalf("ExpectedTerm() = %#v, want %#v", got, wantExpected)
	}
	if reflect.DeepEqual(ToggleTerm(), ExpectedTerm()) {
		t.Fatal("ToggleTerm and ExpectedTerm must remain structurally independent")
	}
}

func TestCheckToggleProof(t *testing.T) {
	if ProofID != "GoTT-BRANCH-TOGGLE-001" {
		t.Fatalf("ProofID = %q", ProofID)
	}
	if err := CheckToggleProof(); err != nil {
		t.Fatalf("CheckToggleProof() error = %v", err)
	}
}

func TestCheckProofRejectsChangedResultAndTopLevelRefl(t *testing.T) {
	expected := ExpectedTerm().(tt.If)
	expected.Else = tt.BoolConst{Value: true}
	if err := CheckProof(ToggleTerm(), expected, ToggleCertificate()); !errors.Is(err, tt.ErrTypeMismatch) {
		t.Fatalf("changed result error = %v, want tt.ErrTypeMismatch", err)
	}
	if err := CheckProof(ToggleTerm(), ExpectedTerm(), tt.Proof{Kind: tt.ProofRefl}); !errors.Is(err, tt.ErrTypeMismatch) {
		t.Fatalf("top-level Refl error = %v, want tt.ErrTypeMismatch", err)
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
			mutate: func(certificate *tt.Proof) {
				certificate.Cases = certificate.Cases[:1]
			},
			want: tt.ErrIllFormed,
		},
		{
			name: "outer duplicate case",
			mutate: func(certificate *tt.Proof) {
				certificate.Cases[1].Value = false
			},
			want: tt.ErrIllFormed,
		},
		{
			name: "inner missing case",
			mutate: func(certificate *tt.Proof) {
				inner := certificate.Cases[0].Proof
				inner.Cases = inner.Cases[:1]
				certificate.Cases[0].Proof = inner
			},
			want: tt.ErrIllFormed,
		},
		{
			name: "inner duplicate case",
			mutate: func(certificate *tt.Proof) {
				inner := certificate.Cases[0].Proof
				inner.Cases[1].Value = false
				certificate.Cases[0].Proof = inner
			},
			want: tt.ErrIllFormed,
		},
		{
			name: "bad leaf",
			mutate: func(certificate *tt.Proof) {
				inner := certificate.Cases[0].Proof
				inner.Cases[0].Proof = tt.Proof{}
				certificate.Cases[0].Proof = inner
			},
			want: tt.ErrIllFormed,
		},
		{
			name: "unknown outer variable",
			mutate: func(certificate *tt.Proof) {
				certificate.Variable = "missing"
			},
			want: tt.ErrUnboundVariable,
		},
		{
			name: "unknown inner variable",
			mutate: func(certificate *tt.Proof) {
				inner := certificate.Cases[0].Proof
				inner.Variable = "missing"
				certificate.Cases[0].Proof = inner
			},
			want: tt.ErrUnboundVariable,
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			certificate := ToggleCertificate()
			test.mutate(&certificate)
			err := CheckProof(ToggleTerm(), ExpectedTerm(), certificate)
			if !errors.Is(err, test.want) {
				t.Fatalf("CheckProof() error = %v, want errors.Is(_, %v)", err, test.want)
			}
		})
	}
}
