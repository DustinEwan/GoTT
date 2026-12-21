// Package arith contains the one-sided integer lower-bound example.
package arith

// Clamp returns zero for negative inputs and the input otherwise.
func Clamp(n int) int {
	if n < 0 {
		return 0
	}
	return n
}
