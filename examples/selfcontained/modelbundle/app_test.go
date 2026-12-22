package modelbundle

import "testing"

func TestPolicyAllows(t *testing.T) {
	cases := []struct {
		name     string
		role     string
		attempts int
		locked   bool
		want     bool
	}{
		{name: "admin unlocked", role: "admin", attempts: 9, want: true},
		{name: "admin locked", role: "admin", attempts: 0, locked: true, want: false},
		{name: "editor below budget", role: "editor", attempts: 2, want: true},
		{name: "editor at budget", role: "editor", attempts: 3, want: false},
		{name: "editor locked", role: "editor", attempts: 1, locked: true, want: false},
		{name: "guest denied", role: "guest", attempts: 0, want: false},
		{name: "unknown denied", role: "unknown", attempts: 0, want: false},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := PolicyAllows(tc.role, tc.attempts, tc.locked); got != tc.want {
				t.Fatalf("PolicyAllows(%q, %d, %v) = %v, want %v", tc.role, tc.attempts, tc.locked, got, tc.want)
			}
		})
	}
}
