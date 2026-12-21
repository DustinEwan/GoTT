// Package loop contains a terminating loop with an explicit one-bit fuel.
package loop

// Run toggles state at most once. A true fuel value permits exactly one
// iteration, which clears fuel; a false fuel value skips the loop.
func Run(state, fuel bool) bool {
	for fuel {
		state = !state
		fuel = false
	}
	return state
}
