package loop

import (
	"testing"

	loopproof "github.com/DustinEwan/GoTT/internal/proofs/loop"
	"github.com/DustinEwan/GoTT/internal/tt"
)

// literalLoopTruthTable is state XOR fuel, written as independent literals
// rather than as an expression using Run's implementation.
var literalLoopTruthTable = [2][2]bool{
	{false, true},
	{true, false},
}

func TestRunExhaustiveAgainstLiteralXORAndTT(t *testing.T) {
	for stateIndex := range literalLoopTruthTable {
		state := stateIndex == 1
		for fuelIndex := range literalLoopTruthTable[stateIndex] {
			fuel := fuelIndex == 1
			want := literalLoopTruthTable[stateIndex][fuelIndex]
			t.Run(loopTestCaseName(state, fuel), func(t *testing.T) {
				gotGo := Run(state, fuel)
				if gotGo != want {
					t.Errorf("Run(%t, %t) = %t, want literal XOR entry %t", state, fuel, gotGo, want)
				}

				// Eval is a test oracle only. Production proof checking uses just
				// tt.CheckProof; this test never treats evaluation as a proof.
				env := tt.Environment{
					"s0": tt.BoolValue(state),
					"f0": tt.BoolValue(fuel),
					"s":  tt.BoolValue(state),
					"f":  tt.BoolValue(fuel),
				}
				resultValue, err := tt.Eval(loopproof.ResultObligation(), env)
				if err != nil {
					t.Fatalf("ResultObligation Eval error = %v", err)
				}
				result, ok := resultValue.Bool()
				if !ok || !result {
					t.Fatalf("ResultObligation Eval = (%t, %t), want (true, true)", result, ok)
				}
				gotModelState := evalLoopTestBoolean(t, tt.If{
					Condition: tt.Var{Name: "f0"},
					Then:      loopproof.NextStateTerm(tt.Var{Name: "s0"}),
					Else:      tt.Var{Name: "s0"},
				}, env)
				gotModelXOR := evalLoopTestBoolean(t, loopproof.XorTerm(
					tt.Var{Name: "s0"}, tt.Var{Name: "f0"}),
					env,
				)
				if gotModelState != want || gotModelXOR != want {
					t.Errorf("TT model state=%t XOR=%t, want %t", gotModelState, gotModelXOR, want)
				}
			})
		}
	}
}

func evalLoopTestBoolean(t *testing.T, term tt.Term, env tt.Environment) bool {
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

// loopNoToggleControl clears fuel without toggling state. It terminates and is
// deliberately not a nonterminating control.
func loopNoToggleControl(state, fuel bool) bool {
	for fuel {
		fuel = false
	}
	return state
}

// loopDoubleToggleControl clears fuel after two toggles. It also terminates
// and must not be confused with a loop that leaves fuel set forever.
func loopDoubleToggleControl(state, fuel bool) bool {
	for fuel {
		state = !state
		state = !state
		fuel = false
	}
	return state
}

func TestRunSensitivityControlsClearFuelAndDisagree(t *testing.T) {
	for _, state := range []bool{false, true} {
		got := Run(state, true)
		noToggle := loopNoToggleControl(state, true)
		doubleToggle := loopDoubleToggleControl(state, true)
		if noToggle == got {
			t.Errorf("Run(%t, true) = no-toggle control %t; controls must disagree", state, got)
		}
		if doubleToggle == got {
			t.Errorf("Run(%t, true) = double-toggle control %t; controls must disagree", state, got)
		}
		if noToggle != state || doubleToggle != state {
			t.Errorf("clearing-fuel controls for state=%t returned no-toggle=%t double-toggle=%t, want both %t", state, noToggle, doubleToggle, state)
		}
	}
}

func loopTestCaseName(state, fuel bool) string {
	if state {
		if fuel {
			return "state=true,fuel=true"
		}
		return "state=true,fuel=false"
	}
	if fuel {
		return "state=false,fuel=true"
	}
	return "state=false,fuel=false"
}
