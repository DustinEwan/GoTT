package fsm

import (
	"fmt"
	"testing"
)

// stepTruthTable is an independent, explicit truth table. Rows are indexed by
// state and columns by event; it is intentionally not written as state && event.
var stepTruthTable = [2][2]bool{
	{false, false},
	{false, true},
}

func TestStepTruthTable(t *testing.T) {
	for stateIndex := range stepTruthTable {
		state := stateIndex == 1
		for eventIndex := range stepTruthTable[stateIndex] {
			event := eventIndex == 1
			got := Step(state, event)
			want := stepTruthTable[stateIndex][eventIndex]
			if got != want {
				t.Errorf("Step(%t, %t) = %t, want independent table entry %t", state, event, got, want)
			}
		}
	}
}

func TestReachableStatesAreSafeAndFixpoint(t *testing.T) {
	reached, err := checkReachableSafety(InitialState, Step)
	if err != nil {
		t.Fatalf("checkReachableSafety(InitialState, Step) error = %v", err)
	}
	if len(reached) != 1 || !hasState(reached, false) || hasState(reached, true) {
		t.Fatalf("reachable states = %v, want exactly {false}", reached)
	}
	for _, event := range []bool{false, true} {
		if next := Step(false, event); next != false {
			t.Errorf("Step(false, %t) = %t, want false at the fixpoint", event, next)
		}
	}
}

func TestReachabilityCheckerRejectsUnsafeControl(t *testing.T) {
	// This test-only transition is deliberately unsafe: from false, event=true
	// reaches true. It makes the safety checker's rejection non-vacuous.
	unsafeControl := func(state, event bool) bool { return state || event }
	if _, err := checkReachableSafety(InitialState, unsafeControl); err == nil {
		t.Fatal("checkReachableSafety accepted the unsafe test-only control")
	}

	// The claim is for the fixed initial state, not for arbitrary states.
	if _, err := checkReachableSafety(true, Step); err == nil {
		t.Fatal("checkReachableSafety accepted arbitrary initial state true")
	}
	if got := Step(true, true); !got || safeState(got) {
		t.Fatalf("Step(true, true) = %t; true/event=true must remain unsafe", got)
	}
}

func safeState(state bool) bool { return !state }

func hasState(states map[bool]struct{}, want bool) bool {
	_, ok := states[want]
	return ok
}

// checkReachableSafety explores both events from initial and checks safety at
// every reached state. The final pass explicitly checks the worklist fixpoint.
func checkReachableSafety(initial bool, transition func(state, event bool) bool) (map[bool]struct{}, error) {
	reached := make(map[bool]struct{})
	queue := make([]bool, 0)
	add := func(state bool) error {
		if !safeState(state) {
			return fmt.Errorf("unsafe state %t reached", state)
		}
		if _, seen := reached[state]; seen {
			return nil
		}
		reached[state] = struct{}{}
		queue = append(queue, state)
		return nil
	}
	if err := add(initial); err != nil {
		return nil, err
	}

	for len(queue) != 0 {
		state := queue[0]
		queue = queue[1:]
		for _, event := range []bool{false, true} {
			if err := add(transition(state, event)); err != nil {
				return nil, fmt.Errorf("from state %t with event %t: %w", state, event, err)
			}
		}
	}

	for state := range reached {
		for _, event := range []bool{false, true} {
			next := transition(state, event)
			if !safeState(next) {
				return nil, fmt.Errorf("fixpoint state %t event %t reaches unsafe state %t", state, event, next)
			}
			if !hasState(reached, next) {
				return nil, fmt.Errorf("fixpoint state %t event %t reaches unvisited state %t", state, event, next)
			}
		}
	}
	return reached, nil
}
