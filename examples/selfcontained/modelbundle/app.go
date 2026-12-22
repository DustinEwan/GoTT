// Package modelbundle provides a small pure policy predicate used to exercise
// an app-owned multi-file Lean model bundle with real imports.
package modelbundle

// PolicyAllows reports whether role may perform an action with the given
// attempt count. Roles are the valid enum values admin, editor, and guest.
func PolicyAllows(role string, attempts int, locked bool) bool {
	if locked {
		return false
	}
	switch role {
	case "admin":
		return true
	case "editor":
		return attempts < 3
	case "guest":
		return false
	default:
		return false
	}
}
