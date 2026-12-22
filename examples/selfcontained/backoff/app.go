// Package backoff provides an isolated entrypoint with its own authoritative
// Lean specification. The Go implementation is only the supported signed
// comparison shape; it is not a model of timer or retry control flow.
package backoff

const maxBackoffAttempts = 5

// BackoffReady reports whether the attempt count has reached or exceeded the
// configured backoff threshold.
func BackoffReady(attempts int) bool {
	return attempts >= maxBackoffAttempts
}
