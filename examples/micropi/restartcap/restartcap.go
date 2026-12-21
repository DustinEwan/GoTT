// Package restartcap provides an isolated Go fixture for microPi's watchdog
// restart-cap predicate. The authoritative Lean specification is separate and
// is not reproduced here.
//
// Go source provenance: microPi commit 239a85897ff3d844a7dd327b06d79f2b2b60c863,
// coding/workflows/teamwork_guards.go (restartCapReached), with the cap from
// coding/workflows/teamwork.go (maxTeamworkRestarts).
package restartcap

const maxTeamworkRestarts = 3

// RestartCapReached reports whether the restart count has reached or exceeded
// the watchdog's cap. It is the exported fixture form of microPi's pure
// restartCapReached predicate; it does not model watchdogTick control flow.
func RestartCapReached(restarts int) bool {
	return restarts >= maxTeamworkRestarts
}
