package leanbridge

import "testing"

func TestAppOwnedSpecRejectsUnauditedDeclarationsAndCommands(t *testing.T) {
	extraText := []string{
		"\ntheorem GoTT.Backoff.UnrelatedAuditDeclaration : 1 = 1 := by native_decide\n",
		"\ntheorem GoTT.Backoff.SecondTheorem : 1 = 1 := by rfl\n",
		"\n#check 1\n",
		"\nnative_decide\n",
	}
	for _, extra := range extraText {
		spec := appBindingBackoffSpec + extra
		if _, err := parseAppOwnedSpec(spec, []byte(spec)); err == nil {
			t.Errorf("parseAppOwnedSpec accepted extra text %q", extra)
		}
	}
}
