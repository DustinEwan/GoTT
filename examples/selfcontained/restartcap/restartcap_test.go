package restartcap

import "testing"

// TestRestartCapReached provides supplementary engineering checks only. It is
// not a formal proof, a Lean binding check, or exhaustive assurance.
func TestRestartCapReached(t *testing.T) {
	tests := []struct {
		name     string
		restarts int
		want     bool
	}{
		{name: "negative", restarts: -1, want: false},
		{name: "zero", restarts: 0, want: false},
		{name: "below cap", restarts: 2, want: false},
		{name: "at cap", restarts: 3, want: true},
		{name: "above cap", restarts: 4, want: true},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			if got := RestartCapReached(tt.restarts); got != tt.want {
				t.Errorf("RestartCapReached(%d) = %t, want %t", tt.restarts, got, tt.want)
			}
		})
	}
}
