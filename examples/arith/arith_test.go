package arith

import "testing"

func TestT14ClampLowerBoundSamples(t *testing.T) {
	minInt := -int(^uint(0)>>1) - 1
	maxInt := int(^uint(0) >> 1)
	for _, input := range []int{minInt, -1, 0, 1, maxInt} {
		if got := Clamp(input); got < 0 {
			t.Errorf("Clamp(%d) = %d, want non-negative", input, got)
		}
	}
}

func TestT14ClampExactSamples(t *testing.T) {
	minInt := -int(^uint(0)>>1) - 1
	maxInt := int(^uint(0) >> 1)
	tests := []struct {
		input int
		want  int
	}{
		{input: minInt, want: 0},
		{input: -1, want: 0},
		{input: 0, want: 0},
		{input: 1, want: 1},
		{input: maxInt, want: maxInt},
	}
	for _, test := range tests {
		if got := Clamp(test.input); got != test.want {
			t.Errorf("Clamp(%d) = %d, want %d", test.input, got, test.want)
		}
	}
}
