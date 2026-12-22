// Package strategy provides a self-contained pure decision entrypoint whose
// target is a method expression over a small configuration struct.
package strategy

// Config holds the bounded configuration used by Decide.
type Config struct {
	Limit  int
	Strict bool
	Label  string
}

// Decide reports whether an attempt with the given tag is accepted under c.
//
// It is a pure method with no package state. Supported verification callers
// use the method expression strategy.Config.Decide with the receiver as the
// first argument.
func (c Config) Decide(attempts int, tag string) bool {
	if attempts < 0 || c.Limit <= 0 {
		return false
	}
	remaining := c.Limit - attempts
	switch {
	case c.Strict && remaining <= 0:
		return false
	case !c.Strict && remaining < -1:
		return false
	}
	if c.Label != "" && tag != c.Label && attempts <= c.Limit {
		return false
	}
	if tag == "stop" || c.Label == "blocked" {
		return false
	}
	return true
}
