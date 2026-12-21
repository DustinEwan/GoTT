package tt

import (
	"errors"
	"testing"
)

type checkerTestUnsupportedTerm struct{}

func (checkerTestUnsupportedTerm) isTerm() {}

func checkerTestRefl() Proof {
	return Proof{Kind: ProofRefl}
}

func checkerTestCase(value bool, proof Proof) ProofCase {
	return ProofCase{Value: value, Proof: proof}
}

func checkerTestCases(variable string, cases ...ProofCase) Proof {
	return Proof{Kind: ProofCases, Variable: variable, Cases: cases}
}

func checkerTestGuardProof() Proof {
	return checkerTestCases("x",
		checkerTestCase(false, checkerTestRefl()),
		checkerTestCase(true, checkerTestRefl()),
	)
}

func checkerTestGuardTerms() (Term, Term) {
	return If{
		Condition: Var{Name: "x"},
		Then:      BoolConst{Value: true},
		Else:      BoolConst{Value: false},
	}, Var{Name: "x"}
}

func TestCheckAcceptsWellTypedTerms(t *testing.T) {
	identity := Fun{
		Param:      "x",
		ParamType:  BoolType(),
		ResultType: BoolType(),
		Body:       Var{Name: "x"},
	}
	env := TypeEnv{"x": BoolType(), "u": UnitType()}

	tests := []struct {
		name string
		term Term
		env  TypeEnv
		want Type
	}{
		{name: "Boolean constant", term: BoolConst{Value: true}, want: BoolType()},
		{name: "Boolean constant pointer", term: &BoolConst{Value: false}, want: BoolType()},
		{name: "Unit constant", term: UnitConst{}, want: UnitType()},
		{name: "Unit constant pointer", term: &UnitConst{}, want: UnitType()},
		{name: "Int constant", term: IntConst{Value: -1}, want: IntType()},
		{name: "Int constant pointer", term: &IntConst{Value: 1}, want: IntType()},
		{name: "Int variable", term: Var{Name: "n"}, env: TypeEnv{"n": IntType()}, want: IntType()},
		{name: "less than", term: Lss{Left: Var{Name: "n"}, Right: &IntConst{Value: 0}}, env: TypeEnv{"n": IntType()}, want: BoolType()},
		{name: "less than pointer", term: &Lss{Left: &IntConst{Value: -1}, Right: IntConst{Value: 0}}, want: BoolType()},
		{name: "Boolean variable", term: Var{Name: "x"}, env: env, want: BoolType()},
		{name: "Unit variable pointer", term: &Var{Name: "u"}, env: env, want: UnitType()},
		{name: "function", term: identity, want: Arrow(BoolType(), BoolType())},
		{name: "function pointer", term: &identity, want: Arrow(BoolType(), BoolType())},
		{
			name: "application",
			term: App{Function: identity, Argument: BoolConst{Value: true}},
			want: BoolType(),
		},
		{
			name: "conditional",
			term: If{
				Condition: Var{Name: "x"},
				Then:      UnitConst{},
				Else:      &UnitConst{},
			},
			env:  env,
			want: UnitType(),
		},
		{
			name: "Boolean equality",
			term: Eq{Left: BoolConst{Value: true}, Right: Var{Name: "x"}},
			env:  env,
			want: BoolType(),
		},
		{
			name: "Unit equality",
			term: Eq{Left: UnitConst{}, Right: &UnitConst{}},
			want: BoolType(),
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			got, err := Check(test.term, test.env)
			if err != nil {
				t.Fatalf("Check() error = %v", err)
			}
			if got == nil || !got.Equal(test.want) {
				t.Fatalf("Check() type = %v, want %v", got, test.want)
			}
		})
	}
}

func TestCheckRejectsInvalidTerms(t *testing.T) {
	identity := Fun{
		Param:      "x",
		ParamType:  BoolType(),
		ResultType: BoolType(),
		Body:       Var{Name: "x"},
	}
	wrongResult := Fun{
		Param:      "x",
		ParamType:  BoolType(),
		ResultType: UnitType(),
		Body:       Var{Name: "x"},
	}

	tests := []struct {
		name string
		term Term
		env  TypeEnv
		want error
	}{
		{name: "unbound variable", term: Var{Name: "missing"}, want: ErrUnboundVariable},
		{
			name: "non-Boolean condition",
			term: If{Condition: UnitConst{}, Then: BoolConst{}, Else: BoolConst{}},
			want: ErrTypeMismatch,
		},
		{
			name: "mismatched branches",
			term: If{Condition: BoolConst{}, Then: BoolConst{}, Else: UnitConst{}},
			want: ErrTypeMismatch,
		},
		{name: "mismatched function result", term: wrongResult, want: ErrTypeMismatch},
		{
			name: "mismatched application argument",
			term: App{Function: identity, Argument: UnitConst{}},
			want: ErrTypeMismatch,
		},
		{
			name: "application of non-function",
			term: App{Function: BoolConst{}, Argument: BoolConst{}},
			want: ErrTypeMismatch,
		},
		{name: "function equality", term: Eq{Left: identity, Right: identity}, want: ErrUnsupported},
		{name: "nil term", term: nil, want: ErrIllFormed},
		{name: "nil Boolean pointer", term: (*BoolConst)(nil), want: ErrIllFormed},
		{name: "nil Unit pointer", term: (*UnitConst)(nil), want: ErrIllFormed},
		{name: "nil Int pointer", term: (*IntConst)(nil), want: ErrIllFormed},
		{name: "nil less-than pointer", term: (*Lss)(nil), want: ErrIllFormed},
		{name: "nil variable pointer", term: (*Var)(nil), want: ErrIllFormed},
		{name: "nil function pointer", term: (*Fun)(nil), want: ErrIllFormed},
		{name: "nil application pointer", term: (*App)(nil), want: ErrIllFormed},
		{name: "nil conditional pointer", term: (*If)(nil), want: ErrIllFormed},
		{name: "nil equality pointer", term: (*Eq)(nil), want: ErrIllFormed},
		{name: "empty variable name", term: Var{}, want: ErrIllFormed},
		{
			name: "empty function parameter",
			term: Fun{ParamType: BoolType(), ResultType: BoolType(), Body: BoolConst{}},
			want: ErrIllFormed,
		},
		{
			name: "missing function parameter type",
			term: Fun{Param: "x", ResultType: BoolType(), Body: Var{Name: "x"}},
			want: ErrIllFormed,
		},
		{
			name: "missing function result type",
			term: Fun{Param: "x", ParamType: BoolType(), Body: Var{Name: "x"}},
			want: ErrIllFormed,
		},
		{
			name: "missing function body",
			term: Fun{Param: "x", ParamType: BoolType(), ResultType: BoolType()},
			want: ErrIllFormed,
		},
		{
			name: "missing application function",
			term: App{Argument: BoolConst{}},
			want: ErrIllFormed,
		},
		{
			name: "missing conditional condition",
			term: If{Then: BoolConst{}, Else: BoolConst{}},
			want: ErrIllFormed,
		},
		{
			name: "missing conditional branch",
			term: If{Condition: BoolConst{}, Then: nil, Else: BoolConst{}},
			want: ErrIllFormed,
		},
		{
			name: "missing equality side",
			term: Eq{Left: BoolConst{}},
			want: ErrIllFormed,
		},
		{
			name: "missing less-than side",
			term: Lss{Left: IntConst{}},
			want: ErrIllFormed,
		},
		{
			name: "non-Int less-than operand",
			term: Lss{Left: BoolConst{}, Right: IntConst{}},
			want: ErrTypeMismatch,
		},
		{
			name: "Int equality remains unsupported",
			term: Eq{Left: IntConst{}, Right: IntConst{}},
			want: ErrUnsupported,
		},
		{name: "unsupported term", term: checkerTestUnsupportedTerm{}, want: ErrUnsupported},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			_, err := Check(test.term, test.env)
			if !errors.Is(err, test.want) {
				t.Fatalf("Check() error = %v, want errors.Is(_, %v)", err, test.want)
			}
		})
	}
}

func TestCheckProofAcceptsValidCertificates(t *testing.T) {
	identity := Fun{
		Param:      "y",
		ParamType:  BoolType(),
		ResultType: BoolType(),
		Body:       Var{Name: "y"},
	}
	guardLeft, guardRight := checkerTestGuardTerms()

	tests := []struct {
		name  string
		env   TypeEnv
		left  Term
		right Term
		proof Proof
	}{
		{
			name:  "reflexivity",
			left:  BoolConst{Value: true},
			right: &BoolConst{Value: true},
			proof: checkerTestRefl(),
		},
		{
			name: "constant conditional normalization",
			left: If{
				Condition: BoolConst{Value: true},
				Then:      BoolConst{Value: true},
				Else:      BoolConst{Value: false},
			},
			right: BoolConst{Value: true},
			proof: checkerTestRefl(),
		},
		{
			name: "beta redex normalization",
			left: App{
				Function: identity,
				Argument: BoolConst{Value: true},
			},
			right: BoolConst{Value: true},
			proof: checkerTestRefl(),
		},
		{
			name:  "finite Boolean case split",
			env:   TypeEnv{"x": BoolType()},
			left:  guardLeft,
			right: guardRight,
			proof: checkerTestGuardProof(),
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if err := CheckProof(test.env, test.left, test.right, test.proof); err != nil {
				t.Fatalf("CheckProof() error = %v", err)
			}
		})
	}
}

func TestCheckProofRejectsInvalidCertificates(t *testing.T) {
	refl := checkerTestRefl()
	twoCases := func() []ProofCase {
		return []ProofCase{
			checkerTestCase(false, refl),
			checkerTestCase(true, refl),
		}
	}

	tests := []struct {
		name  string
		env   TypeEnv
		left  Term
		right Term
		proof Proof
		want  error
	}{
		{
			name:  "left proof side is not Boolean",
			left:  UnitConst{},
			right: BoolConst{},
			proof: refl,
			want:  ErrTypeMismatch,
		},
		{
			name:  "right proof side is not Boolean",
			left:  BoolConst{},
			right: UnitConst{},
			proof: refl,
			want:  ErrTypeMismatch,
		},
		{
			name:  "unbound proof side",
			left:  Var{Name: "missing"},
			right: BoolConst{},
			proof: refl,
			want:  ErrUnboundVariable,
		},
		{
			name:  "nil proof side",
			left:  nil,
			right: BoolConst{},
			proof: refl,
			want:  ErrIllFormed,
		},
		{
			name:  "zero proof kind",
			left:  BoolConst{},
			right: BoolConst{},
			proof: Proof{},
			want:  ErrIllFormed,
		},
		{
			name:  "unknown proof kind",
			left:  BoolConst{},
			right: BoolConst{},
			proof: Proof{Kind: ProofKind(99)},
			want:  ErrIllFormed,
		},
		{
			name:  "reflexivity with case variable",
			left:  BoolConst{},
			right: BoolConst{},
			proof: Proof{Kind: ProofRefl, Variable: "x"},
			want:  ErrIllFormed,
		},
		{
			name:  "reflexivity with cases",
			left:  BoolConst{},
			right: BoolConst{},
			proof: Proof{Kind: ProofRefl, Cases: twoCases()},
			want:  ErrIllFormed,
		},
		{
			name:  "empty case variable",
			env:   TypeEnv{"x": BoolType()},
			left:  BoolConst{},
			right: BoolConst{},
			proof: checkerTestCases("", twoCases()...),
			want:  ErrIllFormed,
		},
		{
			name:  "unknown case variable",
			left:  BoolConst{},
			right: BoolConst{},
			proof: checkerTestCases("missing", twoCases()...),
			want:  ErrUnboundVariable,
		},
		{
			name:  "non-Boolean case variable",
			env:   TypeEnv{"x": UnitType()},
			left:  BoolConst{},
			right: BoolConst{},
			proof: checkerTestCases("x", twoCases()...),
			want:  ErrTypeMismatch,
		},
		{
			name:  "missing case",
			env:   TypeEnv{"x": BoolType()},
			left:  BoolConst{},
			right: BoolConst{},
			proof: checkerTestCases("x", checkerTestCase(false, refl)),
			want:  ErrIllFormed,
		},
		{
			name:  "duplicate case",
			env:   TypeEnv{"x": BoolType()},
			left:  BoolConst{},
			right: BoolConst{},
			proof: checkerTestCases("x",
				checkerTestCase(false, refl),
				checkerTestCase(false, refl),
			),
			want: ErrIllFormed,
		},
		{
			name:  "zero nested proof",
			env:   TypeEnv{"x": BoolType()},
			left:  BoolConst{},
			right: BoolConst{},
			proof: checkerTestCases("x",
				checkerTestCase(false, Proof{}),
				checkerTestCase(true, refl),
			),
			want: ErrIllFormed,
		},
		{
			name:  "invalid nested proof kind",
			env:   TypeEnv{"x": BoolType()},
			left:  BoolConst{},
			right: BoolConst{},
			proof: checkerTestCases("x",
				checkerTestCase(false, Proof{Kind: ProofKind(7)}),
				checkerTestCase(true, refl),
			),
			want: ErrIllFormed,
		},
		{
			name:  "wrong conclusion in one case",
			env:   TypeEnv{"x": BoolType()},
			left:  Var{Name: "x"},
			right: BoolConst{Value: false},
			proof: checkerTestGuardProof(),
			want:  ErrTypeMismatch,
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			err := CheckProof(test.env, test.left, test.right, test.proof)
			if !errors.Is(err, test.want) {
				t.Fatalf("CheckProof() error = %v, want errors.Is(_, %v)", err, test.want)
			}
		})
	}
}

func TestCheckProofRejectsCertificateTampering(t *testing.T) {
	tests := []struct {
		name   string
		mutate func(left, right *Term, proof *Proof)
		want   error
	}{
		{
			name: "changed expected conclusion",
			mutate: func(left, right *Term, proof *Proof) {
				*right = BoolConst{Value: true}
			},
			want: ErrTypeMismatch,
		},
		{
			name: "changed case value creates duplicate",
			mutate: func(left, right *Term, proof *Proof) {
				proof.Cases[0].Value = true
			},
			want: ErrIllFormed,
		},
		{
			name: "changed nested proof",
			mutate: func(left, right *Term, proof *Proof) {
				proof.Cases[0].Proof = Proof{}
			},
			want: ErrIllFormed,
		},
		{
			name: "changed case variable",
			mutate: func(left, right *Term, proof *Proof) {
				proof.Variable = "missing"
			},
			want: ErrUnboundVariable,
		},
		{
			name: "changed proof kind retains case data",
			mutate: func(left, right *Term, proof *Proof) {
				proof.Kind = ProofRefl
			},
			want: ErrIllFormed,
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			left, right := checkerTestGuardTerms()
			proof := checkerTestGuardProof()
			test.mutate(&left, &right, &proof)
			err := CheckProof(TypeEnv{"x": BoolType()}, left, right, proof)
			if !errors.Is(err, test.want) {
				t.Fatalf("CheckProof() error = %v, want errors.Is(_, %v)", err, test.want)
			}
		})
	}
}

func checkerTestIntSignProof() Proof {
	return Proof{
		Kind: ProofIntCases, Variable: "n",
		Cases: []ProofCase{
			{Value: false, Proof: Proof{Kind: ProofRefl}},
			{Value: true, Proof: Proof{Kind: ProofRefl}},
		},
	}
}

func TestT14CheckIntCasesSharedDAG(t *testing.T) {
	term := checkerTestSharedDAG(6, BoolConst{Value: true})
	if err := CheckProof(TypeEnv{"n": IntType()}, term, term, checkerTestIntSignProof()); err != nil {
		t.Fatalf("valid shared-DAG Int case proof failed: %v", err)
	}

	term = checkerTestSharedDAG(28, BoolConst{Value: true})
	err := CheckProof(TypeEnv{"n": IntType()}, term, term, checkerTestIntSignProof())
	checkerTestRequireBudgetError(t, err)
}

func TestT14CheckRejectsCyclicLessThan(t *testing.T) {
	term := &Lss{}
	term.Left = term
	if _, err := Check(term, TypeEnv{}); !errors.Is(err, ErrIllFormed) {
		t.Fatalf("cyclic Lss error = %v, want ErrIllFormed", err)
	}
}

func TestT14CheckIntCaseTraversalsHaveBudget(t *testing.T) {
	tests := []struct {
		name string
		run  func(*checkState) error
	}{
		{
			name: "predicate rewrite",
			run: func(state *checkState) error {
				_, err := rewriteIntCaseCheckTerm(checkerTestSharedDAG(28, BoolConst{}), "n", BoolConst{}, state, 0)
				return err
			},
		},
		{
			name: "normalization",
			run: func(state *checkState) error {
				_, err := normalizeIntCaseCheckTerm(checkerTestSharedDAG(28, BoolConst{}), "n", BoolConst{}, state, 0)
				return err
			},
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			checkerTestRequireBudgetError(t, test.run(newCheckState()))
		})
	}
}
