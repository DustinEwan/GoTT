// Package branch contains the branch/phi refinement example.
package branch

// Toggle returns !value when condition is true and value otherwise.
func Toggle(condition, value bool) bool {
	var result bool
	if condition {
		result = !value
	} else {
		result = value
	}
	return result
}
