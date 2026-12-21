package loop

import (
	"errors"
	"reflect"
	"testing"

	"github.com/DustinEwan/GoTT/internal/tt"
)

type loopObligation struct {
	name  string
	term  tt.Term
	proof tt.Proof
}

func TestLoopTermStructures(t *testing.T) {
	x := tt.Var{Name: "x"}
	y := tt.Var{Name: "y"}
	wantNot := tt.If{Condition: x, Then: tt.BoolConst{Value: false}, Else: tt.BoolConst{Value: true}}
	if got := NotTerm(x); !reflect.DeepEqual(got, wantNot) {
		t.Errorf("NotTerm() = %#v, want %#v", got, wantNot)
	}
	wantXor := tt.If{
		Condition: x,
		Then:      tt.If{Condition: y, Then: tt.BoolConst{Value: false}, Else: tt.BoolConst{Value: true}},
		Else:      tt.If{Condition: y, Then: tt.BoolConst{Value: true}, Else: tt.BoolConst{Value: false}},
	}
	if got := XorTerm(x, y); !reflect.DeepEqual(got, wantXor) {
		t.Errorf("XorTerm() = %#v, want %#v", got, wantXor)
	}
	if got := NextStateTerm(x); !reflect.DeepEqual(got, wantNot) {
		t.Errorf("NextStateTerm() = %#v, want NotTerm %#v", got, wantNot)
	}
	wantNextFuel := tt.If{Condition: x, Then: tt.BoolConst{Value: false}, Else: x}
	if got := NextFuelTerm(x); !reflect.DeepEqual(got, wantNextFuel) {
		t.Errorf("NextFuelTerm() = %#v, want %#v", got, wantNextFuel)
	}

	s0, f0 := tt.Var{Name: "s0"}, tt.Var{Name: "f0"}
	s, f := tt.Var{Name: "s"}, tt.Var{Name: "f"}
	wantInvariant := tt.If{
		Condition: f,
		Then: tt.If{
			Condition: f0,
			Then:      tt.Eq{Left: s, Right: s0},
			Else:      tt.BoolConst{Value: false},
		},
		Else: tt.Eq{Left: s, Right: testLoopXor(s0, f0)},
	}
	if got := InvariantTerm(s0, f0, s, f); !reflect.DeepEqual(got, wantInvariant) {
		t.Errorf("InvariantTerm() = %#v, want independently constructed %#v", got, wantInvariant)
	}
}

func TestLoopObligationStructures(t *testing.T) {
	f := tt.Var{Name: "f"}

	base := testLoopBase(testLoopInvariant)
	if got := BaseObligation(); !reflect.DeepEqual(got, base) {
		t.Errorf("BaseObligation() = %#v, want independently constructed %#v", got, base)
	}

	step := testLoopStep(testLoopNot, testLoopNextFuel, testLoopInvariant)
	if got := StepObligation(); !reflect.DeepEqual(got, step) {
		t.Errorf("StepObligation() = %#v, want independently constructed %#v", got, step)
	}

	fuel := tt.If{
		Condition: f,
		Then:      tt.Eq{Left: testLoopNextFuel(f), Right: tt.BoolConst{Value: false}},
		Else:      tt.BoolConst{Value: true},
	}
	if got := FuelObligation(); !reflect.DeepEqual(got, fuel) {
		t.Errorf("FuelObligation() = %#v, want %#v", got, fuel)
	}

	safety := testLoopSafety(testLoopInvariant)
	if got := SafetyObligation(); !reflect.DeepEqual(got, safety) {
		t.Errorf("SafetyObligation() = %#v, want independently constructed %#v", got, safety)
	}

	result := testLoopResult(testLoopNot)
	if got := ResultObligation(); !reflect.DeepEqual(got, result) {
		t.Errorf("ResultObligation() = %#v, want independently constructed %#v", got, result)
	}
}

func TestLoopProofCaseSplitShapes(t *testing.T) {
	tests := []struct {
		name      string
		proof     tt.Proof
		variables []string
		leaves    int
	}{
		{name: "Fuel", proof: FuelProof(), variables: []string{"f"}, leaves: 2},
		{name: "Base", proof: BaseProof(), variables: []string{"f0", "s0"}, leaves: 4},
		{name: "Result", proof: ResultProof(), variables: []string{"f0", "s0"}, leaves: 4},
		{name: "Step", proof: StepProof(), variables: []string{"f", "f0", "s0", "s"}, leaves: 16},
		{name: "Safety", proof: SafetyProof(), variables: []string{"f", "f0", "s0", "s"}, leaves: 16},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			leaves, err := checkLoopProofShape(test.proof, test.variables)
			if err != nil {
				t.Fatal(err)
			}
			if leaves != test.leaves {
				t.Errorf("proof has %d leaves, want %d", leaves, test.leaves)
			}
		})
	}
}

func checkLoopProofShape(proof tt.Proof, variables []string) (int, error) {
	if len(variables) == 0 {
		if proof.Kind != tt.ProofRefl || proof.Variable != "" || len(proof.Cases) != 0 {
			return 0, errors.New("leaf is not a plain ProofRefl")
		}
		return 1, nil
	}
	if proof.Kind != tt.ProofCases || proof.Variable != variables[0] || len(proof.Cases) != 2 {
		return 0, errors.New("proof node does not have the expected variable and two cases")
	}
	total := 0
	for i, value := range []bool{false, true} {
		if proof.Cases[i].Value != value {
			return 0, errors.New("proof cases are not ordered false, true")
		}
		leaves, err := checkLoopProofShape(proof.Cases[i].Proof, variables[1:])
		if err != nil {
			return 0, err
		}
		total += leaves
	}
	return total, nil
}

func loopObligations() []loopObligation {
	return []loopObligation{
		{name: "Base", term: BaseObligation(), proof: BaseProof()},
		{name: "Step", term: StepObligation(), proof: StepProof()},
		{name: "Fuel", term: FuelObligation(), proof: FuelProof()},
		{name: "Safety", term: SafetyObligation(), proof: SafetyProof()},
		{name: "Result", term: ResultObligation(), proof: ResultProof()},
	}
}

func TestCheckLoopProofAndIndividualObligations(t *testing.T) {
	if ProofID != "GoTT-LOOP-FUEL-001" {
		t.Errorf("ProofID = %q, want GoTT-LOOP-FUEL-001", ProofID)
	}
	if err := CheckLoopProof(); err != nil {
		t.Fatalf("CheckLoopProof() error = %v", err)
	}
	for _, obligation := range loopObligations() {
		t.Run(obligation.name, func(t *testing.T) {
			if err := CheckProof(obligation.term, tt.BoolConst{Value: true}, obligation.proof); err != nil {
				t.Fatalf("CheckProof() error = %v", err)
			}
		})
	}
}

func TestLoopProofRejectsMalformedProofTrees(t *testing.T) {
	mutations := []struct {
		name   string
		mutate func(*tt.Proof)
		want   error
	}{
		{
			name: "top-level Refl",
			mutate: func(proof *tt.Proof) {
				*proof = tt.Proof{Kind: tt.ProofRefl}
			},
			want: tt.ErrTypeMismatch,
		},
		{
			name: "missing case",
			mutate: func(proof *tt.Proof) {
				proof.Cases = proof.Cases[:1]
			},
			want: tt.ErrIllFormed,
		},
		{
			name: "duplicate case",
			mutate: func(proof *tt.Proof) {
				proof.Cases[1].Value = proof.Cases[0].Value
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
			name: "wrong nested variable",
			mutate: func(proof *tt.Proof) {
				nested := loopFirstNestedCases(proof)
				if nested != nil {
					nested.Variable = "missing"
				}
			},
			want: tt.ErrUnboundVariable,
		},
		{
			name: "bad leaf",
			mutate: func(proof *tt.Proof) {
				*loopFirstLeaf(proof) = tt.Proof{}
			},
			want: tt.ErrIllFormed,
		},
	}

	for _, obligation := range loopObligations() {
		for _, mutation := range mutations {
			t.Run(obligation.name+"/"+mutation.name, func(t *testing.T) {
				if mutation.name == "wrong nested variable" && loopFirstNestedCases(&obligation.proof) == nil {
					t.Skip("Fuel has no nested case split")
				}
				proof := loopCloneProof(obligation.proof)
				mutation.mutate(&proof)
				err := CheckProof(obligation.term, tt.BoolConst{Value: true}, proof)
				if !errors.Is(err, mutation.want) {
					t.Fatalf("CheckProof() error = %v, want errors.Is(_, %v)", err, mutation.want)
				}
			})
		}
	}
}

func loopCloneProof(proof tt.Proof) tt.Proof {
	if proof.Cases != nil {
		cases := proof.Cases
		proof.Cases = make([]tt.ProofCase, len(cases))
		for i, proofCase := range cases {
			proof.Cases[i] = tt.ProofCase{Value: proofCase.Value, Proof: loopCloneProof(proofCase.Proof)}
		}
	}
	return proof
}

func loopFirstNestedCases(proof *tt.Proof) *tt.Proof {
	if proof == nil || proof.Kind != tt.ProofCases || len(proof.Cases) != 2 {
		return nil
	}
	current := &proof.Cases[0].Proof
	if current.Kind != tt.ProofCases || len(current.Cases) != 2 {
		return nil
	}
	for len(current.Cases[0].Proof.Cases) != 0 && current.Cases[0].Proof.Kind == tt.ProofCases {
		current = &current.Cases[0].Proof
	}
	return current
}

func loopFirstLeaf(proof *tt.Proof) *tt.Proof {
	current := proof
	for current.Kind == tt.ProofCases && len(current.Cases) != 0 {
		current = &current.Cases[0].Proof
	}
	return current
}

func TestAlteredLoopTermsAreRejected(t *testing.T) {
	identity := func(term tt.Term) tt.Term { return term }
	alteredInvariant := func(s0, f0, s, f tt.Term) tt.Term {
		invariant := testLoopInvariant(s0, f0, s, f).(tt.If)
		thenBranch := invariant.Then.(tt.If)
		thenBranch.Then = tt.Eq{Left: s, Right: f0}
		invariant.Then = thenBranch
		invariant.Else = tt.Eq{Left: s, Right: s0}
		return invariant
	}

	tests := []struct {
		name  string
		term  tt.Term
		proof tt.Proof
	}{
		{name: "altered invariant in Base", term: testLoopBase(alteredInvariant), proof: BaseProof()},
		{name: "altered invariant in Step", term: testLoopStep(testLoopNot, testLoopNextFuel, alteredInvariant), proof: StepProof()},
		{name: "altered invariant in Safety", term: testLoopSafety(alteredInvariant), proof: SafetyProof()},
		{
			name: "altered result",
			term: tt.Eq{
				Left: tt.If{
					Condition: tt.Var{Name: "f0"},
					Then:      testLoopNot(tt.Var{Name: "s0"}),
					Else:      tt.Var{Name: "s0"},
				},
				Right: tt.Var{Name: "s0"},
			},
			proof: ResultProof(),
		},
		{name: "identity nextState in Result", term: testLoopResult(identity), proof: ResultProof()},
		{name: "identity nextState in Step", term: testLoopStep(identity, testLoopNextFuel, testLoopInvariant), proof: StepProof()},
		{
			name: "identity nextFuel in Fuel",
			term: tt.If{
				Condition: tt.Var{Name: "f"},
				Then: tt.Eq{
					Left:  identity(tt.Var{Name: "f"}),
					Right: tt.BoolConst{Value: false},
				},
				Else: tt.BoolConst{Value: true},
			},
			proof: FuelProof(),
		},
		{name: "identity nextFuel in Step", term: testLoopStep(testLoopNot, identity, testLoopInvariant), proof: StepProof()},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			err := CheckProof(test.term, tt.BoolConst{Value: true}, test.proof)
			if !errors.Is(err, tt.ErrTypeMismatch) {
				t.Fatalf("CheckProof() error = %v, want tt.ErrTypeMismatch", err)
			}
		})
	}
}

func testLoopNot(x tt.Term) tt.Term {
	return tt.If{Condition: x, Then: tt.BoolConst{Value: false}, Else: tt.BoolConst{Value: true}}
}

func testLoopNextFuel(f tt.Term) tt.Term {
	return tt.If{Condition: f, Then: tt.BoolConst{Value: false}, Else: f}
}

func testLoopXor(x, y tt.Term) tt.Term {
	return tt.If{
		Condition: x,
		Then:      tt.If{Condition: y, Then: tt.BoolConst{Value: false}, Else: tt.BoolConst{Value: true}},
		Else:      tt.If{Condition: y, Then: tt.BoolConst{Value: true}, Else: tt.BoolConst{Value: false}},
	}
}

func testLoopInvariant(s0, f0, s, f tt.Term) tt.Term {
	return tt.If{
		Condition: f,
		Then: tt.If{
			Condition: f0,
			Then:      tt.Eq{Left: s, Right: s0},
			Else:      tt.BoolConst{Value: false},
		},
		Else: tt.Eq{Left: s, Right: testLoopXor(s0, f0)},
	}
}

func testLoopBase(invariant func(s0, f0, s, f tt.Term) tt.Term) tt.Term {
	s0, f0 := tt.Var{Name: "s0"}, tt.Var{Name: "f0"}
	return invariant(s0, f0, s0, f0)
}

func testLoopStep(nextState, nextFuel func(tt.Term) tt.Term, invariant func(s0, f0, s, f tt.Term) tt.Term) tt.Term {
	s0, f0 := tt.Var{Name: "s0"}, tt.Var{Name: "f0"}
	s, f := tt.Var{Name: "s"}, tt.Var{Name: "f"}
	current := invariant(s0, f0, s, f)
	return tt.If{
		Condition: f,
		Then: tt.If{
			Condition: current,
			Then:      invariant(s0, f0, nextState(s), nextFuel(f)),
			Else:      tt.BoolConst{Value: true},
		},
		Else: tt.BoolConst{Value: true},
	}
}

func testLoopSafety(invariant func(s0, f0, s, f tt.Term) tt.Term) tt.Term {
	s0, f0 := tt.Var{Name: "s0"}, tt.Var{Name: "f0"}
	s, f := tt.Var{Name: "s"}, tt.Var{Name: "f"}
	return tt.If{
		Condition: invariant(s0, f0, s, f),
		Then: tt.If{
			Condition: f,
			Then:      tt.BoolConst{Value: true},
			Else:      tt.Eq{Left: s, Right: testLoopXor(s0, f0)},
		},
		Else: tt.BoolConst{Value: true},
	}
}

func testLoopResult(nextState func(tt.Term) tt.Term) tt.Term {
	s0, f0 := tt.Var{Name: "s0"}, tt.Var{Name: "f0"}
	return tt.Eq{
		Left: tt.If{
			Condition: f0,
			Then:      nextState(s0),
			Else:      s0,
		},
		Right: testLoopXor(s0, f0),
	}
}
