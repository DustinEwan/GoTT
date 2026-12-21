package calls

import "testing"

func TestDoubleNot(t *testing.T) {
	for _, value := range []bool{false, true} {
		if got := Inner(value); got != !value {
			t.Errorf("Inner(%t) = %t, want %t", value, got, !value)
		}
		if got := Outer(value); got != value {
			t.Errorf("Outer(%t) = %t, want %t", value, got, value)
		}
	}
}
