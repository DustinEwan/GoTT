package todo

import (
	"errors"
	"fmt"
	"reflect"
	"testing"

	"github.com/DustinEwan/GoTT/internal/tt"
)

type todoProofSpec struct {
	name          string
	model         func() tt.Term
	expected      func() tt.Term
	certificate   func() tt.Proof
	checkProperty func(tt.Term, tt.Term, tt.Proof) error
	checkPinned   func() error
	outer         string
	inner         string
}

func todoProofSpecs() []todoProofSpec {
	return []todoProofSpec{
		{
			name:          "Next",
			model:         NextTerm,
			expected:      ExpectedNextTerm,
			certificate:   NextCertificate,
			checkProperty: CheckNextProperty,
			checkPinned:   CheckNextProof,
			outer:         "done",
			inner:         "toggle",
		},
		{
			name:          "Reset",
			model:         ResetTerm,
			expected:      ExpectedResetTerm,
			certificate:   ResetCertificate,
			checkProperty: CheckResetProperty,
			checkPinned:   CheckResetProof,
			outer:         "done",
			inner:         "reset",
		},
	}
}

func TestTodoTermStructuresAreIndependent(t *testing.T) {
	done := tt.Var{Name: "done"}
	toggle := tt.Var{Name: "toggle"}
	reset := tt.Var{Name: "reset"}
	wantNext := tt.If{
		Condition: toggle,
		Then: tt.If{
			Condition: done,
			Then:      tt.BoolConst{Value: false},
			Else:      tt.BoolConst{Value: true},
		},
		Else: done,
	}
	wantExpectedNext := tt.If{
		Condition: done,
		Then: tt.If{
			Condition: toggle,
			Then:      tt.BoolConst{Value: false},
			Else:      tt.BoolConst{Value: true},
		},
		Else: toggle,
	}
	wantReset := tt.If{
		Condition: reset,
		Then:      tt.BoolConst{Value: false},
		Else:      done,
	}
	wantExpectedReset := tt.If{
		Condition: done,
		Then: tt.If{
			Condition: reset,
			Then:      tt.BoolConst{Value: false},
			Else:      tt.BoolConst{Value: true},
		},
		Else: tt.BoolConst{Value: false},
	}

	assertTerm := func(name string, got, want tt.Term) {
		t.Helper()
		if !reflect.DeepEqual(got, want) {
			t.Errorf("%s = %#v, want independently constructed %#v", name, got, want)
		}
	}
	assertTerm("NextTerm", NextTerm(), wantNext)
	assertTerm("ExpectedNextTerm", ExpectedNextTerm(), wantExpectedNext)
	assertTerm("ResetTerm", ResetTerm(), wantReset)
	assertTerm("ExpectedResetTerm", ExpectedResetTerm(), wantExpectedReset)
	if reflect.DeepEqual(NextTerm(), ExpectedNextTerm()) {
		t.Error("NextTerm and ExpectedNextTerm must be structurally independent")
	}
	if reflect.DeepEqual(ResetTerm(), ExpectedResetTerm()) {
		t.Error("ResetTerm and ExpectedResetTerm must be structurally independent")
	}
}

func requireTodoBooleanCertificate(t *testing.T, certificate tt.Proof, outer, inner string) {
	t.Helper()
	if certificate.Kind != tt.ProofCases || certificate.Variable != outer || len(certificate.Cases) != 2 {
		t.Fatalf("outer proof = %+v, want two %s cases", certificate, outer)
	}
	for outerIndex, outerValue := range []bool{false, true} {
		outerCase := certificate.Cases[outerIndex]
		if outerCase.Value != outerValue {
			t.Errorf("outer case %d value = %t, want %t", outerIndex, outerCase.Value, outerValue)
		}
		nested := outerCase.Proof
		if nested.Kind != tt.ProofCases || nested.Variable != inner || len(nested.Cases) != 2 {
			t.Errorf("outer case %d inner proof = %+v, want two %s cases", outerIndex, nested, inner)
			continue
		}
		for innerIndex, innerValue := range []bool{false, true} {
			innerCase := nested.Cases[innerIndex]
			if innerCase.Value != innerValue {
				t.Errorf("outer case %d inner case %d value = %t, want %t", outerIndex, innerIndex, innerCase.Value, innerValue)
			}
			leaf := innerCase.Proof
			if leaf.Kind != tt.ProofRefl || leaf.Variable != "" || len(leaf.Cases) != 0 {
				t.Errorf("outer case %d inner case %d leaf = %+v, want plain ProofRefl", outerIndex, innerIndex, leaf)
			}
		}
	}
}

func TestTodoCertificatesHaveFourCanonicalCases(t *testing.T) {
	for _, spec := range todoProofSpecs() {
		t.Run(spec.name, func(t *testing.T) {
			requireTodoBooleanCertificate(t, spec.certificate(), spec.outer, spec.inner)
		})
	}
}

func TestTodoProofIDsAndStaticChecks(t *testing.T) {
	if NextProofID != "GoTT-TODO-NEXT-001" {
		t.Fatalf("NextProofID = %q, want GoTT-TODO-NEXT-001", NextProofID)
	}
	if ResetProofID != "GoTT-TODO-RESET-001" {
		t.Fatalf("ResetProofID = %q, want GoTT-TODO-RESET-001", ResetProofID)
	}
	for _, spec := range todoProofSpecs() {
		t.Run(spec.name, func(t *testing.T) {
			if err := spec.checkPinned(); err != nil {
				t.Fatalf("static proof check error = %v", err)
			}
		})
	}
}

func TestTodoTermsMatchLiteralTruthTablesAfterStaticChecks(t *testing.T) {
	// Evaluation is deliberately after both production static proof checks and
	// is only a test oracle for the independently pinned literal tables.
	if err := CheckNextProof(); err != nil {
		t.Fatalf("CheckNextProof() error = %v", err)
	}
	if err := CheckResetProof(); err != nil {
		t.Fatalf("CheckResetProof() error = %v", err)
	}

	evalBoolean := func(t *testing.T, term tt.Term, env tt.Environment) bool {
		t.Helper()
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

	nextRows := []struct {
		done, toggle bool
		want         bool
	}{
		{done: false, toggle: false, want: false},
		{done: false, toggle: true, want: true},
		{done: true, toggle: false, want: true},
		{done: true, toggle: true, want: false},
	}
	for _, row := range nextRows {
		t.Run(fmt.Sprintf("Next/done=%t/toggle=%t", row.done, row.toggle), func(t *testing.T) {
			env := tt.Environment{
				"done":   tt.BoolValue(row.done),
				"toggle": tt.BoolValue(row.toggle),
			}
			for _, term := range []struct {
				name string
				term tt.Term
			}{{"NextTerm", NextTerm()}, {"ExpectedNextTerm", ExpectedNextTerm()}} {
				if got := evalBoolean(t, term.term, env); got != row.want {
					t.Errorf("%s = %t, want %t", term.name, got, row.want)
				}
			}
		})
	}

	resetRows := []struct {
		done, reset bool
		want        bool
	}{
		{done: false, reset: false, want: false},
		{done: false, reset: true, want: false},
		{done: true, reset: false, want: true},
		{done: true, reset: true, want: false},
	}
	for _, row := range resetRows {
		t.Run(fmt.Sprintf("Reset/done=%t/reset=%t", row.done, row.reset), func(t *testing.T) {
			env := tt.Environment{
				"done":  tt.BoolValue(row.done),
				"reset": tt.BoolValue(row.reset),
			}
			for _, term := range []struct {
				name string
				term tt.Term
			}{{"ResetTerm", ResetTerm()}, {"ExpectedResetTerm", ExpectedResetTerm()}} {
				if got := evalBoolean(t, term.term, env); got != row.want {
					t.Errorf("%s = %t, want %t", term.name, got, row.want)
				}
			}
		})
	}
}

func TestTodoCheckProofRejectsChangedExpectedResults(t *testing.T) {
	for _, spec := range todoProofSpecs() {
		t.Run(spec.name, func(t *testing.T) {
			expected := spec.expected().(tt.If)
			expected.Else = tt.BoolConst{Value: true}
			if err := spec.checkProperty(spec.model(), expected, spec.certificate()); !errors.Is(err, tt.ErrTypeMismatch) {
				t.Fatalf("changed expected result error = %v, want errors.Is(_, tt.ErrTypeMismatch)", err)
			}
			if err := spec.checkProperty(spec.model(), spec.expected(), tt.Proof{Kind: tt.ProofRefl}); !errors.Is(err, tt.ErrTypeMismatch) {
				t.Fatalf("top-level reflexivity error = %v, want errors.Is(_, tt.ErrTypeMismatch)", err)
			}
		})
	}
}

func TestTodoCheckProofRejectsTamperedCertificates(t *testing.T) {
	mutations := []struct {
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
			name: "altered leaf is invalid",
			mutate: func(certificate *tt.Proof) {
				inner := certificate.Cases[0].Proof
				inner.Cases[0].Proof = tt.Proof{}
				certificate.Cases[0].Proof = inner
			},
			want: tt.ErrIllFormed,
		},
		{
			name: "altered leaf has reflexivity case data",
			mutate: func(certificate *tt.Proof) {
				inner := certificate.Cases[0].Proof
				inner.Cases[0].Proof = tt.Proof{Kind: tt.ProofRefl, Variable: "done"}
				certificate.Cases[0].Proof = inner
			},
			want: tt.ErrIllFormed,
		},
		{
			name: "empty outer variable",
			mutate: func(certificate *tt.Proof) {
				certificate.Variable = ""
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
		{
			name: "invalid outer proof kind",
			mutate: func(certificate *tt.Proof) {
				certificate.Kind = tt.ProofInvalid
			},
			want: tt.ErrIllFormed,
		},
		{
			name: "wrong outer case count",
			mutate: func(certificate *tt.Proof) {
				certificate.Cases = certificate.Cases[:0]
			},
			want: tt.ErrIllFormed,
		},
		{
			name: "invalid inner proof kind",
			mutate: func(certificate *tt.Proof) {
				inner := certificate.Cases[0].Proof
				inner.Kind = tt.ProofInvalid
				certificate.Cases[0].Proof = inner
			},
			want: tt.ErrIllFormed,
		},
	}

	for _, spec := range todoProofSpecs() {
		for _, mutation := range mutations {
			t.Run(spec.name+"/"+mutation.name, func(t *testing.T) {
				certificate := spec.certificate()
				mutation.mutate(&certificate)
				err := spec.checkProperty(spec.model(), spec.expected(), certificate)
				if !errors.Is(err, mutation.want) {
					t.Fatalf("CheckProperty() error = %v, want errors.Is(_, %v)", err, mutation.want)
				}
			})
		}
	}
}
