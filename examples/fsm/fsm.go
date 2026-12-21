// Package fsm contains the one-bit finite-state machine used by the FSM proof.
package fsm

// InitialState is the fixed initial state for the safety claim.
const InitialState = false

// Step advances the machine when state and event are both true.
func Step(state, event bool) bool {
	return state && event
}
