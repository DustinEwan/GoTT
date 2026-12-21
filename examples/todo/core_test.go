package todo

import "testing"

func TestTodoNextTruthTable(t *testing.T) {
	tests := []struct {
		name   string
		done   bool
		toggle bool
		want   bool
	}{
		{name: "no_op_false", done: false, toggle: false, want: false},
		{name: "toggle_false", done: false, toggle: true, want: true},
		{name: "no_op_true", done: true, toggle: false, want: true},
		{name: "toggle_true", done: true, toggle: true, want: false},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if got := Next(test.done, test.toggle); got != test.want {
				t.Errorf("Next(%t, %t) = %t, want literal table entry %t", test.done, test.toggle, got, test.want)
			}
		})
	}

	for _, done := range []bool{false, true} {
		if got := Next(done, false); got != done {
			t.Errorf("no-op control: Next(%t, false) = %t, want %t", done, got, done)
		}
		if Next(done, true) == Next(done, false) {
			t.Errorf("toggle sensitivity control: toggling did not change Next(%t, done)", done)
		}
	}
}

func TestTodoResetTruthTable(t *testing.T) {
	tests := []struct {
		name  string
		done  bool
		reset bool
		want  bool
	}{
		{name: "no_op_false", done: false, reset: false, want: false},
		{name: "reset_false", done: false, reset: true, want: false},
		{name: "no_op_true", done: true, reset: false, want: true},
		{name: "reset_true", done: true, reset: true, want: false},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if got := Reset(test.done, test.reset); got != test.want {
				t.Errorf("Reset(%t, %t) = %t, want literal table entry %t", test.done, test.reset, got, test.want)
			}
		})
	}

	for _, done := range []bool{false, true} {
		if got := Reset(done, false); got != done {
			t.Errorf("no-op control: Reset(%t, false) = %t, want %t", done, got, done)
		}
		if got := Reset(done, true); got != false {
			t.Errorf("reset control: Reset(%t, true) = %t, want false", done, got)
		}
	}
	if Reset(true, true) == Reset(true, false) {
		t.Error("reset sensitivity control: resetting a completed task did not change the result")
	}
}
