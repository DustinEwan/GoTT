// Package restartcap provides a self-contained GoTT example for a bounded
// restart-count predicate. The authoritative Lean specification is separate
// and is not reproduced here.
package restartcap

const maxRestartCap = 3

// RestartCapReached reports whether the restart count has reached or exceeded
// the configured cap. It deliberately models only this pure predicate, not a
// surrounding control-flow system.
func RestartCapReached(restarts int) bool {
	return restarts >= maxRestartCap
}
