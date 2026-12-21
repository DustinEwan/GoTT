package tt

import (
	"errors"
	"strings"
	"testing"
	"time"
)

func checkerTestSharedDAG(depth int, leaf Term) Term {
	var shared Term = leaf
	for i := 0; i < depth; i++ {
		shared = &If{
			Condition: BoolConst{Value: true},
			Then:      shared,
			Else:      shared,
		}
	}
	return shared
}

func checkerTestSharedTypeDAG(depth int) Type {
	var shared Type = BoolType()
	for i := 0; i < depth; i++ {
		shared = &arrowType{from: shared, to: shared}
	}
	return shared
}

func checkerTestRequireBudgetError(t *testing.T, err error) {
	t.Helper()
	if !errors.Is(err, ErrIllFormed) {
		t.Fatalf("error = %v, want ErrIllFormed", err)
	}
	if !strings.Contains(err.Error(), "check work budget exhausted") {
		t.Fatalf("error = %v, want work-budget exhaustion", err)
	}
}

func TestCheckSharedDAGBudget(t *testing.T) {
	tests := []struct {
		name  string
		check func(Term) error
	}{
		{
			name: "Check",
			check: func(term Term) error {
				_, err := Check(term, TypeEnv{})
				return err
			},
		},
		{
			name: "CheckProof",
			check: func(term Term) error {
				return CheckProof(TypeEnv{}, term, term, Proof{Kind: ProofRefl})
			},
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			term := checkerTestSharedDAG(28, BoolConst{Value: true})
			start := time.Now()
			err := test.check(term)
			elapsed := time.Since(start)
			checkerTestRequireBudgetError(t, err)
			if elapsed > 2*time.Second {
				t.Errorf("shared depth-28 DAG took %v, want prompt budget exhaustion", elapsed)
			}
			t.Logf("depth-28 aliased DAG rejected in %v", elapsed)
		})
	}
}

func TestCheckProofSharedDAGAliasesAndTampering(t *testing.T) {
	t.Run("aliases are not cycles", func(t *testing.T) {
		term := checkerTestSharedDAG(6, BoolConst{Value: true})
		if err := CheckProof(TypeEnv{}, term, term, Proof{Kind: ProofRefl}); err != nil {
			t.Fatalf("CheckProof() error = %v for valid shared DAG", err)
		}
	})

	t.Run("changed shared leaf", func(t *testing.T) {
		left := checkerTestSharedDAG(6, BoolConst{Value: true})
		right := checkerTestSharedDAG(6, BoolConst{Value: false})
		err := CheckProof(TypeEnv{}, left, right, Proof{Kind: ProofRefl})
		if !errors.Is(err, ErrTypeMismatch) {
			t.Fatalf("CheckProof() error = %v, want ErrTypeMismatch", err)
		}
	})

	t.Run("typed-nil shared leaf", func(t *testing.T) {
		left := checkerTestSharedDAG(6, BoolConst{Value: true})
		right := checkerTestSharedDAG(6, (*BoolConst)(nil))
		err := CheckProof(TypeEnv{}, left, right, Proof{Kind: ProofRefl})
		if !errors.Is(err, ErrIllFormed) {
			t.Fatalf("CheckProof() error = %v, want ErrIllFormed", err)
		}
	})
}

func TestCheckWorkBudgetExhaustionIsNonVacuous(t *testing.T) {
	state := newCheckState()
	state.remaining = 1
	if _, err := checkTerm(BoolConst{}, TypeEnv{}, state, 0); err != nil {
		t.Fatalf("one-visit term with one-visit budget failed: %v", err)
	}
	if state.remaining != 0 {
		t.Fatalf("remaining visits = %d, want 0", state.remaining)
	}

	state = newCheckState()
	state.remaining = 1
	term := If{Condition: BoolConst{}, Then: BoolConst{}, Else: BoolConst{}}
	_, err := checkTerm(term, TypeEnv{}, state, 0)
	checkerTestRequireBudgetError(t, err)
	if state.remaining != 0 {
		t.Fatalf("remaining visits = %d, want 0", state.remaining)
	}
}

func TestCheckProofBudgetIsSharedAcrossPhases(t *testing.T) {
	// Determine the exact typing cost with a fresh state, then leave just
	// enough work for checkProof itself and the two typing traversals. The
	// first normalization visit must observe the same exhausted budget.
	typingState := newCheckState()
	for _, term := range []Term{BoolConst{Value: true}, BoolConst{Value: true}} {
		if _, err := checkTerm(term, TypeEnv{}, typingState, 0); err != nil {
			t.Fatalf("typing setup failed: %v", err)
		}
	}
	typingVisits := checkMaxVisits - typingState.remaining
	state := newCheckState()
	state.remaining = typingVisits + 1 // one checkProof visit plus typing

	err := checkProof(
		TypeEnv{},
		BoolConst{Value: true},
		BoolConst{Value: true},
		Proof{Kind: ProofRefl},
		state,
		0,
	)
	checkerTestRequireBudgetError(t, err)
}

func TestCheckRejectsCyclicTerms(t *testing.T) {
	tests := []struct {
		name     string
		makeTerm func() Term
	}{
		{
			name: "application",
			makeTerm: func() Term {
				term := &App{}
				term.Function = term
				return term
			},
		},
		{
			name: "function",
			makeTerm: func() Term {
				term := &Fun{Param: "x", ParamType: BoolType(), ResultType: BoolType()}
				term.Body = term
				return term
			},
		},
		{
			name: "conditional",
			makeTerm: func() Term {
				term := &If{Condition: BoolConst{}}
				term.Then = term
				return term
			},
		},
		{
			name: "equality",
			makeTerm: func() Term {
				term := &Eq{}
				term.Left = term
				return term
			},
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			_, err := Check(test.makeTerm(), TypeEnv{})
			if !errors.Is(err, ErrIllFormed) || !strings.Contains(err.Error(), "cyclic") {
				t.Fatalf("Check() error = %v, want cyclic ErrIllFormed", err)
			}
		})
	}
}

func TestCheckProofRejectsCyclicTerms(t *testing.T) {
	makeCyclic := func() Term {
		term := &If{Condition: BoolConst{}}
		term.Then = term
		return term
	}
	tests := []struct {
		name  string
		left  Term
		right Term
	}{
		{name: "left", left: makeCyclic(), right: BoolConst{}},
		{name: "right", left: BoolConst{}, right: makeCyclic()},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			err := CheckProof(TypeEnv{}, test.left, test.right, Proof{Kind: ProofRefl})
			if !errors.Is(err, ErrIllFormed) || !strings.Contains(err.Error(), "cyclic") {
				t.Fatalf("CheckProof() error = %v, want cyclic ErrIllFormed", err)
			}
		})
	}
}

func TestCheckRecursiveTraversalsHaveBudget(t *testing.T) {
	tests := []struct {
		name string
		run  func(*checkState) error
	}{
		{
			name: "canonical types",
			run: func(state *checkState) error {
				_, err := checkCanonicalType(checkerTestSharedTypeDAG(28), state, 0)
				return err
			},
		},
		{
			name: "type equality",
			run: func(state *checkState) error {
				typ := checkerTestSharedTypeDAG(28)
				_, err := checkTypesEqual(typ, typ, state, 0)
				return err
			},
		},
		{
			name: "normalization",
			run: func(state *checkState) error {
				_, err := normalizeCheckTerm(checkerTestSharedDAG(28, BoolConst{}), state, 0)
				return err
			},
		},
		{
			name: "term equality",
			run: func(state *checkState) error {
				term := checkerTestSharedDAG(28, BoolConst{})
				_, err := checkTermsEqual(term, term, state, 0)
				return err
			},
		},
		{
			name: "free variables",
			run: func(state *checkState) error {
				_, err := checkCollectVars(checkerTestSharedDAG(28, Var{Name: "x"}), state, 0, true)
				return err
			},
		},
		{
			name: "substitution",
			run: func(state *checkState) error {
				_, err := substituteCheckTerm(checkerTestSharedDAG(28, Var{Name: "x"}), "missing", BoolConst{}, state, 0)
				return err
			},
		},
		{
			name: "bound renaming",
			run: func(state *checkState) error {
				_, err := renameCheckBound(checkerTestSharedDAG(28, Var{Name: "x"}), "missing", "y", state, 0)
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
