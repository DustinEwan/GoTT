package leanbundle

import (
	"strings"
	"testing"
)

func TestStandardAxiomAllowlist(t *testing.T) {
	got := StandardAxiomAllowlist()
	want := []string{"propext", "Classical.choice", "Quot.sound"}
	if strings.Join(got, ",") != strings.Join(want, ",") {
		t.Fatalf("StandardAxiomAllowlist = %v, want %v", got, want)
	}
	got[0] = "changed"
	if StandardAxiomAllowlist()[0] != "propext" {
		t.Fatal("StandardAxiomAllowlist exposed mutable storage")
	}
}

func TestParseAxiomReportValid(t *testing.T) {
	closure := []string{"A.x", "A.y"}
	output := "'A.x' does not depend on any axioms\n" +
		"'A.y' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
	report, err := ParseAxiomReport([]byte(output), closure)
	if err != nil {
		t.Fatalf("ParseAxiomReport: %v", err)
	}
	if len(report.Axioms["A.x"]) != 0 {
		t.Fatalf("A.x axioms = %v, want empty", report.Axioms["A.x"])
	}
	if strings.Join(report.Axioms["A.y"], ",") != "propext,Classical.choice,Quot.sound" {
		t.Fatalf("A.y axioms = %v", report.Axioms["A.y"])
	}
	if strings.Join(report.ObservedStandardAxioms, ",") != "propext,Classical.choice,Quot.sound" {
		t.Fatalf("observed = %v", report.ObservedStandardAxioms)
	}

	partial, err := ParseAxiomReport([]byte("'A.x' depends on axioms: [Quot.sound]\n"), []string{"A.x"})
	if err != nil {
		t.Fatalf("partial allowlist report: %v", err)
	}
	if strings.Join(partial.ObservedStandardAxioms, ",") != "Quot.sound" {
		t.Fatalf("observed = %v, want [Quot.sound]", partial.ObservedStandardAxioms)
	}
}

func TestParseAxiomReportRejectsMalformedAndUnsafe(t *testing.T) {
	closure := []string{"A.x", "A.y"}
	cases := map[string]struct {
		output  string
		closure []string
	}{
		"empty closure":     {"", nil},
		"duplicate closure": {"", []string{"A.x", "A.x"}},
		"invalid closure":   {"", []string{"A..x"}},
		"empty output":      {"", closure},
		"missing newline":   {"'A.x' does not depend on any axioms\n'A.y' does not depend on any axioms", closure},
		"crlf":              {"'A.x' does not depend on any axioms\r\n'A.y' does not depend on any axioms\r\n", closure},
		"extra newline":     {"'A.x' does not depend on any axioms\n'A.y' does not depend on any axioms\n\n", closure},
		"missing report":    {"'A.x' does not depend on any axioms\n", closure},
		"extra report":      {"'A.x' does not depend on any axioms\n'A.y' does not depend on any axioms\n'A.z' does not depend on any axioms\n", closure},
		"reordered":         {"'A.y' does not depend on any axioms\n'A.x' does not depend on any axioms\n", closure},
		"wrong name":        {"'A.z' does not depend on any axioms\n'A.y' does not depend on any axioms\n", closure},
		"malformed":         {"A.x does not depend on any axioms\n'A.y' does not depend on any axioms\n", closure},
		"empty axiom list":  {"'A.x' depends on axioms: []\n'A.y' does not depend on any axioms\n", closure},
		"no separator":      {"'A.x' depends on axioms: [propext,Classical.choice]\n'A.y' does not depend on any axioms\n", closure},
		"sorryAx":           {"'A.x' depends on axioms: [sorryAx]\n'A.y' does not depend on any axioms\n", closure},
		"unknown axiom":     {"'A.x' depends on axioms: [myAxiom]\n'A.y' does not depend on any axioms\n", closure},
		"extra axiom":       {"'A.x' depends on axioms: [propext, extra]\n'A.y' does not depend on any axioms\n", closure},
		"duplicate axiom":   {"'A.x' depends on axioms: [propext, propext]\n'A.y' does not depend on any axioms\n", closure},
		"trailing junk":     {"'A.x' does not depend on any axioms extra\n'A.y' does not depend on any axioms\n", closure},
	}
	for name, tc := range cases {
		t.Run(name, func(t *testing.T) {
			if report, err := ParseAxiomReport([]byte(tc.output), tc.closure); err == nil {
				t.Fatalf("ParseAxiomReport succeeded with report %+v, want error", report)
			}
		})
	}
}
