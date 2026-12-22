//go:build linux

package leanbridge

// Synthetic report fixtures only. These tests exercise the reviewed strict
// #print axioms parser with an app-owned declaration closure; they do not
// establish a Lean proof or substitute for the genuine example proof.

import (
	"os"
	"reflect"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/selfcontained/backoff"
)

var appAxiomTestClosure = []string{
	"GoTT.Backoff.Implementation",
	"GoTT.Backoff.Specification",
	"GoTT.Backoff.BackoffReadyMatchesSpecification",
}

func appAxiomTestEmptyReport(name string) string {
	return "'" + name + "' does not depend on any axioms\n"
}

func appAxiomTestAxiomReport(name string, axioms ...string) string {
	return "'" + name + "' depends on axioms: [" + strings.Join(axioms, ", ") + "]\n"
}

func appAxiomTestReport(reports map[string][]string) string {
	var out strings.Builder
	for _, name := range appAxiomTestClosure {
		if axioms := reports[name]; len(axioms) == 0 {
			out.WriteString(appAxiomTestEmptyReport(name))
		} else {
			out.WriteString(appAxiomTestAxiomReport(name, axioms...))
		}
	}
	return out.String()
}

func TestAppAxiomParserAcceptsCompleteStandardClosure(t *testing.T) {
	tests := []struct {
		name    string
		theorem []string
	}{
		{name: "no axioms"},
		{name: "propext", theorem: []string{"propext"}},
		{name: "classical choice", theorem: []string{"Classical.choice"}},
		{name: "quotient soundness", theorem: []string{"Quot.sound"}},
		{name: "all standard axioms", theorem: []string{"propext", "Classical.choice", "Quot.sound"}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			report := appAxiomTestReport(map[string][]string{
				"GoTT.Backoff.BackoffReadyMatchesSpecification": test.theorem,
			})
			got, err := parseLeanAxiomReport([]byte(report), appAxiomTestClosure)
			if err != nil {
				t.Fatalf("parseLeanAxiomReport rejected a complete standard closure: %v", err)
			}
			theoremAxioms := append([]string{}, test.theorem...)
			want := map[string][]string{
				"GoTT.Backoff.Implementation":                   {},
				"GoTT.Backoff.Specification":                    {},
				"GoTT.Backoff.BackoffReadyMatchesSpecification": theoremAxioms,
			}
			if !reflect.DeepEqual(got, want) {
				t.Fatalf("parsed axioms = %#v, want %#v", got, want)
			}
		})
	}
}

func TestAppAxiomParserRejectsMalformedEvidence(t *testing.T) {
	implementation := appAxiomTestEmptyReport("GoTT.Backoff.Implementation")
	specification := appAxiomTestEmptyReport("GoTT.Backoff.Specification")
	theorem := appAxiomTestEmptyReport("GoTT.Backoff.BackoffReadyMatchesSpecification")
	prefix := implementation + specification

	tests := []struct {
		name   string
		output []byte
		want   string
	}{
		{name: "empty evidence", output: nil, want: "axiom report is empty"},
		{name: "invalid UTF-8", output: []byte{0xff}, want: "axiom report is not valid UTF-8"},
		{name: "carriage return", output: []byte(prefix + theorem + "\r\n"), want: "malformed line endings"},
		{name: "NUL", output: []byte(prefix + theorem + "\x00"), want: "NUL"},
		{name: "missing implementation", output: []byte(specification + theorem), want: "axiom report has 2 lines, want exactly 3"},
		{name: "missing specification", output: []byte(implementation + theorem), want: "axiom report has 2 lines, want exactly 3"},
		{name: "missing proof", output: []byte(prefix), want: "axiom report has 2 lines, want exactly 3"},
		{name: "malformed proof report", output: []byte(prefix + "not an axiom report\n"), want: "malformed axiom report line 3"},
		{name: "trailing evidence", output: []byte(prefix + theorem + "\n"), want: "axiom report has 4 lines, want exactly 3"},
		{name: "duplicate declaration", output: []byte(implementation + specification + specification), want: "axiom report duplicates declaration"},
		{name: "unlisted declaration", output: []byte(implementation + specification + appAxiomTestEmptyReport("GoTT.Backoff.Unlisted")), want: "is for unlisted declaration"},
		{name: "duplicate axiom", output: []byte(implementation + specification + appAxiomTestAxiomReport("GoTT.Backoff.BackoffReadyMatchesSpecification", "propext", "propext")), want: "duplicate axiom \"propext\""},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			got, err := parseLeanAxiomReport(test.output, appAxiomTestClosure)
			if err == nil {
				t.Fatalf("parseLeanAxiomReport accepted malformed evidence with reports %#v", got)
			}
			if !strings.Contains(err.Error(), test.want) {
				t.Fatalf("parseLeanAxiomReport error = %q, want substring %q", err, test.want)
			}
			if got != nil {
				t.Fatalf("parseLeanAxiomReport returned partial evidence %#v with error %v", got, err)
			}
		})
	}
}

func TestAppAxiomAuditFailuresReturnZeroEvidence(t *testing.T) {
	missingProof := appAxiomTestEmptyReport("GoTT.Backoff.Implementation") +
		appAxiomTestEmptyReport("GoTT.Backoff.Specification")
	malformedProof := appAxiomTestEmptyReport("GoTT.Backoff.Implementation") +
		appAxiomTestEmptyReport("GoTT.Backoff.Specification") + "not an axiom report\n"
	sorryProof := appAxiomTestReport(map[string][]string{
		"GoTT.Backoff.BackoffReadyMatchesSpecification": {"sorryAx"},
	})
	unexpectedProof := appAxiomTestReport(map[string][]string{
		"GoTT.Backoff.BackoffReadyMatchesSpecification": {"unexpectedAx"},
	})
	unexpectedImplementation := appAxiomTestReport(map[string][]string{
		"GoTT.Backoff.Implementation": {"GoTT.Backoff.Unexpected.axiom"},
	})
	tests := []struct {
		name   string
		report string
		want   string
	}{
		{name: "missing proof declaration", report: missingProof, want: "axiom report has 2 lines, want exactly 3"},
		{name: "malformed proof evidence", report: malformedProof, want: "malformed axiom report line 3"},
		{name: "sorryAx", report: sorryProof, want: "sorryAx is forbidden"},
		{name: "unexpected proof axiom", report: unexpectedProof, want: "axiom \"unexpectedAx\" is not in the permitted closure"},
		{name: "unexpected implementation axiom", report: unexpectedImplementation, want: "axiom \"GoTT.Backoff.Unexpected.axiom\" is not in the permitted closure"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			binding := appNegativeValidBinding(t)
			fixture, fallbackMarkers := appFailureInstallRunnerFixture(t, test.report, "")
			result, evidence, err := VerifySpecWithBinding(t, backoff.BackoffReady, binding)
			appNegativeRequireUnsupported(t, result, evidence, err)
			if !strings.Contains(err.Error(), test.want) {
				t.Fatalf("app audit error = %q, want substring %q", err, test.want)
			}
			captured, readErr := os.ReadFile(fixture.auditCapture)
			if readErr != nil || !strings.Contains(string(captured), "GoTT.Backoff.BackoffReadyMatchesSpecification") {
				t.Fatalf("fake Lean audit input = %q, error = %v; want actual app declaration closure", captured, readErr)
			}
			restartCapF1RequireNoFallback(t, fallbackMarkers)
		})
	}
}

func TestAppAxiomParserRejectsForbiddenAxiomsEverywhereInClosure(t *testing.T) {
	tests := []struct {
		name        string
		declaration string
		axiom       string
		want        string
	}{
		{
			name:        "sorryAx in proof",
			declaration: "GoTT.Backoff.BackoffReadyMatchesSpecification",
			axiom:       "sorryAx",
			want:        "sorryAx is forbidden",
		},
		{
			name:        "sorryAx in implementation",
			declaration: "GoTT.Backoff.Implementation",
			axiom:       "sorryAx",
			want:        "sorryAx is forbidden",
		},
		{
			name:        "unexpected proof axiom",
			declaration: "GoTT.Backoff.BackoffReadyMatchesSpecification",
			axiom:       "unexpectedAx",
			want:        "axiom \"unexpectedAx\" is not in the permitted closure",
		},
		{
			name:        "unexpected namespaced axiom",
			declaration: "GoTT.Backoff.Specification",
			axiom:       "GoTT.Backoff.Unexpected.axiom",
			want:        "axiom \"GoTT.Backoff.Unexpected.axiom\" is not in the permitted closure",
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			reports := map[string][]string{}
			reports[test.declaration] = []string{test.axiom}
			got, err := parseLeanAxiomReport([]byte(appAxiomTestReport(reports)), appAxiomTestClosure)
			if err == nil {
				t.Fatalf("parseLeanAxiomReport accepted forbidden axiom with reports %#v", got)
			}
			if !strings.Contains(err.Error(), test.want) {
				t.Fatalf("parseLeanAxiomReport error = %q, want substring %q", err, test.want)
			}
			if got != nil {
				t.Fatalf("parseLeanAxiomReport returned partial evidence %#v with error %v", got, err)
			}
		})
	}
}
