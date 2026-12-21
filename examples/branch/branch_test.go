package branch

import "testing"

// toggleTruthTable is an independent literal truth table. Rows are indexed by
// condition and columns by value; it is intentionally not written as an
// expression using Toggle's implementation.
var toggleTruthTable = [2][2]bool{
	{false, true},
	{true, false},
}

func TestToggleTruthTable(t *testing.T) {
	for conditionIndex := range toggleTruthTable {
		condition := conditionIndex == 1
		for valueIndex := range toggleTruthTable[conditionIndex] {
			value := valueIndex == 1
			got := Toggle(condition, value)
			want := toggleTruthTable[conditionIndex][valueIndex]
			if got != want {
				t.Errorf("Toggle(%t, %t) = %t, want independent table entry %t", condition, value, got, want)
			}
		}
	}
}
