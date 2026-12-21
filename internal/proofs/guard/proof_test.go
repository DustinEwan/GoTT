package guard

import (
	"errors"
	"reflect"
	"testing"

	guardexample "github.com/DustinEwan/GoTT/examples/guard"
	"github.com/DustinEwan/GoTT/internal/tt"
)

func TestAllowCertificateStructure(t *testing.T) {
	certificate := AllowCertificate()
	if certificate.Kind != tt.ProofCases || certificate.Variable != "active" {
		t.Fatalf("outer proof = %+v, want active case split", certificate)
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
		if inner.Kind != tt.ProofCases || inner.Variable != "pending" {
			t.Errorf("outer case %d inner proof = %+v, want pending case split", outerIndex, inner)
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

func TestAllowTermsMatchIndependentTruthTable(t *testing.T) {
	tests := []struct {
		name            string
		active, pending bool
	}{
		{name: "both false"},
		{name: "active only", active: true},
		{name: "pending only", pending: true},
		{name: "both true", active: true, pending: true},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			env := tt.Environment{
				"active":  tt.BoolValue(test.active),
				"pending": tt.BoolValue(test.pending),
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

			want := test.active && !test.pending
			production := guardexample.Allow(test.active, test.pending)
			terms := []struct {
				name string
				term tt.Term
			}{
				{name: "AllowTerm", term: AllowTerm()},
				{name: "ExpectedTerm", term: ExpectedTerm()},
			}
			for _, term := range terms {
				got := evalBoolean(term.term)
				if got != want {
					t.Errorf("%s evaluated to %t, want active && !pending = %t", term.name, got, want)
				}
				if got != production {
					t.Errorf("%s evaluated to %t, want examples/guard.Allow = %t", term.name, got, production)
				}
			}
		})
	}
}

func TestExpectedTermStructure(t *testing.T) {
	// The truth table cannot distinguish AllowTerm from ExpectedTerm because
	// they are logically equivalent. This separately constructed AST fixture
	// independently pins the intended conditional structure of ExpectedTerm.
	want := tt.If{
		Condition: tt.Var{Name: "active"},
		Then: tt.If{
			Condition: tt.Var{Name: "pending"},
			Then:      tt.BoolConst{Value: false},
			Else:      tt.BoolConst{Value: true},
		},
		Else: tt.BoolConst{Value: false},
	}

	if got := ExpectedTerm(); !reflect.DeepEqual(got, want) {
		t.Fatalf("ExpectedTerm() = %#v, want independently constructed %#v", got, want)
	}
}

func TestCheckAllowProof(t *testing.T) {
	if err := CheckAllowProof(); err != nil {
		t.Fatalf("CheckAllowProof() error = %v", err)
	}
}

func TestCheckProofRejectsChangedExpectedResult(t *testing.T) {
	expected := ExpectedTerm().(tt.If)
	expected.Else = tt.BoolConst{Value: true}

	err := CheckProof(AllowTerm(), expected, AllowCertificate())
	if !errors.Is(err, tt.ErrTypeMismatch) {
		t.Fatalf("CheckProof() error = %v, want errors.Is(_, tt.ErrTypeMismatch)", err)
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
			name: "tampered leaf",
			mutate: func(certificate *tt.Proof) {
				inner := certificate.Cases[0].Proof
				inner.Cases[0].Proof = tt.Proof{}
				certificate.Cases[0].Proof = inner
			},
			want: tt.ErrIllFormed,
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			certificate := AllowCertificate()
			test.mutate(&certificate)
			err := CheckProof(AllowTerm(), ExpectedTerm(), certificate)
			if !errors.Is(err, test.want) {
				t.Fatalf("CheckProof() error = %v, want errors.Is(_, %v)", err, test.want)
			}
		})
	}
}
