// Package external provides an isolated entrypoint for consumer-module
// verification through GoTT's public Lean bridge.
package external

const externalThreshold = 11

// ExternalThresholdReached reports whether value has reached or exceeded the
// external consumer module's threshold. Its signed int domain is checked by
// the Lean bridge as a signed 64-bit value.
func ExternalThresholdReached(value int) bool {
	return value >= externalThreshold
}
