// Synthetic fixture — mechanics only; not production verification
package leanbridge

import (
	"strings"
	"testing"
)

// This file intentionally contains only platform-independent validation and
// parser tests. Tests which start fake or real Lean live in Linux-tagged files.
func TestSyntheticPinnedLeanPureEnvironmentValidation(t *testing.T) {
	valid := []string{"PATH=/usr/bin:/bin", "ELAN_TOOLCHAIN=" + PinnedLeanToolchain}
	if err := validatePinnedLeanEnvironment(valid); err != nil {
		t.Fatalf("valid locked environment rejected: %v", err)
	}
	tests := []struct {
		name string
		env  []string
	}{
		{name: "missing", env: []string{"PATH=/usr/bin:/bin"}},
		{name: "wrong", env: []string{"ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1"}},
		{name: "duplicate", env: append(append([]string(nil), valid...), "ELAN_TOOLCHAIN="+PinnedLeanToolchain)},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if err := validatePinnedLeanEnvironment(test.env); err == nil {
				t.Fatal("invalid locked environment was accepted")
			}
		})
	}
}

func TestSyntheticPinnedLeanPureSourceValidation(t *testing.T) {
	tests := []struct {
		name   string
		source []byte
		valid  bool
	}{
		{name: "ordinary", source: []byte("theorem Spec.Theorem : True := by trivial\n"), valid: true},
		{name: "invalid UTF-8", source: []byte{0xff}, valid: false},
		{name: "NUL", source: []byte{'a', 0, 'b'}, valid: false},
		{name: "carriage return", source: []byte("a\r\n"), valid: false},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if got := utf8ValidLeanSource(test.source); got != test.valid {
				t.Fatalf("utf8ValidLeanSource() = %v, want %v", got, test.valid)
			}
		})
	}
}

func TestSyntheticPinnedLeanPureRejectsCallerAxiomCommands(t *testing.T) {
	for _, source := range []string{
		"#print axioms Spec.Theorem\n",
		"  #print axioms Spec.Theorem\n",
		"\t#print axioms Spec.Theorem extra\n",
	} {
		if err := rejectExistingAxiomCommands([]byte(source)); err == nil || !strings.Contains(err.Error(), "caller-supplied") {
			t.Fatalf("source %q error = %v, want caller-supplied rejection", source, err)
		}
	}
	if err := rejectExistingAxiomCommands([]byte("theorem Spec.Theorem : True := by trivial\n")); err != nil {
		t.Fatalf("ordinary source rejected: %v", err)
	}
}

func TestSyntheticPinnedLeanPureAxiomReportParser(t *testing.T) {
	closure := []string{"Spec.Theorem"}
	reports, err := parseLeanAxiomReport([]byte("'Spec.Theorem' does not depend on any axioms\n"), closure)
	if err != nil {
		t.Fatalf("valid axiom report rejected: %v", err)
	}
	if len(reports["Spec.Theorem"]) != 0 {
		t.Fatalf("unexpected axioms: %#v", reports)
	}
	for _, output := range []string{
		"'Spec.Theorem' depends on axioms: [sorryAx]\n",
		"'Spec.Theorem' depends on axioms: [propext, propext]\n",
		"'Forged.Theorem' does not depend on any axioms\n",
		"not a report\n",
	} {
		if _, err := parseLeanAxiomReport([]byte(output), closure); err == nil {
			t.Fatalf("invalid axiom report %q was accepted", output)
		}
	}
}
