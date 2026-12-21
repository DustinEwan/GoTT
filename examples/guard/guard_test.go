package guard

import "testing"

func TestAllow(t *testing.T) {
	tests := []struct {
		name    string
		active  bool
		pending bool
	}{
		{name: "inactive and not pending", active: false, pending: false},
		{name: "active and not pending", active: true, pending: false},
		{name: "inactive and pending", active: false, pending: true},
		{name: "active and pending", active: true, pending: true},
	}

	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			got := Allow(tt.active, tt.pending)
			want := tt.active && !tt.pending
			if got != want {
				t.Errorf("Allow(%t, %t) = %t, want %t", tt.active, tt.pending, got, want)
			}
		})
	}
}
