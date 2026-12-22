//go:build linux

package leanbridge

import (
	"context"
	"errors"
	"fmt"
	"reflect"
	"strings"
	"testing"
	"time"
)

var restartCapA2ExactClosure = []string{
	"GoTT.RestartCap.Implementation",
	"GoTT.RestartCap.Specification",
	"GoTT.RestartCap.RestartCapReachedMatchesSpecification",
}

var restartCapA2ExactAllowlist = []string{
	"propext",
	"Classical.choice",
	"Quot.sound",
}

// restartCapA2EmptyReportLine renders Lean's empty #print axioms report.
func restartCapA2EmptyReportLine(name string) string {
	return fmt.Sprintf("'%s' does not depend on any axioms\n", name)
}

// restartCapA2AxiomReportLine renders Lean's nonempty #print axioms report.
func restartCapA2AxiomReportLine(name string, axioms ...string) string {
	return fmt.Sprintf("'%s' depends on axioms: [%s]\n", name, strings.Join(axioms, ", "))
}

// restartCapA2Report renders reports in the fixed exact A2 closure order.
// Implementation and Specification are empty unless explicitly supplied.
func restartCapA2Report(reports map[string][]string) string {
	var out strings.Builder
	for _, name := range restartCapA2ExactClosure {
		if axioms := reports[name]; len(axioms) == 0 {
			out.WriteString(restartCapA2EmptyReportLine(name))
		} else {
			out.WriteString(restartCapA2AxiomReportLine(name, axioms...))
		}
	}
	return out.String()
}

// restartCapA2ExpectedAxioms constructs the exact map expected from a report
// whose Implementation and Specification declarations have no axioms.
func restartCapA2ExpectedAxioms(theoremAxioms []string) map[string][]string {
	return map[string][]string{
		"GoTT.RestartCap.Implementation":                        []string{},
		"GoTT.RestartCap.Specification":                         []string{},
		"GoTT.RestartCap.RestartCapReachedMatchesSpecification": append([]string{}, theoremAxioms...),
	}
}

// restartCapA2RunBackend injects only the runner result at the existing
// production backend seam. The authenticated binding/session and all backend
// parsing, allowlist, map-consistency, and evidence code remain production code.
// These are report mechanics tests, not a substitute for the genuine P1 proof.
func restartCapA2RunBackend(t *testing.T, report string, runnerAxioms map[string][]string) (restartCapEntrypointEvidence, error) {
	t.Helper()
	binding, session := restartCapRunnerTestSession(t)
	fixture := restartCapRunnerTestFixtureForTest(t, report, "")
	fixture.operations.run = func(context.Context, *manifestLockedTools, string, []byte, []string, time.Duration) (pinnedLeanResult, error) {
		return pinnedLeanResult{Stdout: []byte(report), Axioms: runnerAxioms}, nil
	}
	return runRestartCapEntrypointBackendWithOperations(context.Background(), binding, session, fixture.operations)
}

// restartCapA2RequireRejected requires a fail-closed backend result, including
// the public sentinel and the specific parser/consistency failure.
func restartCapA2RequireRejected(t *testing.T, evidence restartCapEntrypointEvidence, err error, want string) {
	t.Helper()
	if err == nil {
		t.Fatalf("backend error = nil, want rejection; evidence = %+v", evidence)
	}
	if !errors.Is(err, ErrUnsupported) {
		t.Fatalf("backend error = %v, want ErrUnsupported", err)
	}
	if !strings.Contains(err.Error(), want) {
		t.Fatalf("backend error = %q, want substring %q", err, want)
	}
	if !reflect.DeepEqual(evidence, restartCapEntrypointEvidence{}) {
		t.Fatalf("evidence returned with rejection = %+v, want zero evidence", evidence)
	}
}

func TestRestartCapA2BackendAcceptsEmptyAndAllowedOnlyClosure(t *testing.T) {
	tests := []struct {
		name        string
		theorem     []string
		observedTCB []string
	}{
		{name: "empty", theorem: nil, observedTCB: nil},
		{name: "propext", theorem: []string{"propext"}, observedTCB: []string{"propext"}},
		{name: "Classical.choice", theorem: []string{"Classical.choice"}, observedTCB: []string{"Classical.choice"}},
		{name: "Quot.sound", theorem: []string{"Quot.sound"}, observedTCB: []string{"Quot.sound"}},
		{
			name:        "combined standard axioms",
			theorem:     []string{"propext", "Classical.choice", "Quot.sound"},
			observedTCB: []string{"propext", "Classical.choice", "Quot.sound"},
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			report := restartCapA2Report(map[string][]string{
				"GoTT.RestartCap.RestartCapReachedMatchesSpecification": test.theorem,
			})
			wantAxioms := restartCapA2ExpectedAxioms(test.theorem)
			evidence, err := restartCapA2RunBackend(t, report, wantAxioms)
			if err != nil {
				t.Fatalf("valid production closure report rejected: %v", err)
			}
			if !reflect.DeepEqual(evidence.Axioms, wantAxioms) {
				t.Fatalf("evidence axioms = %#v, want %#v", evidence.Axioms, wantAxioms)
			}
			if len(evidence.Axioms) != len(restartCapA2ExactClosure) {
				t.Fatalf("evidence has %d closure reports, want %d", len(evidence.Axioms), len(restartCapA2ExactClosure))
			}
			for _, name := range restartCapA2ExactClosure[:2] {
				axioms, ok := evidence.Axioms[name]
				if !ok || len(axioms) != 0 {
					t.Fatalf("evidence axioms for %s = %#v (present %t), want an empty report", name, axioms, ok)
				}
			}
			if string(evidence.AuditStdout) != report {
				t.Fatalf("evidence audit stdout = %q, want exact report %q", evidence.AuditStdout, report)
			}
			if !reflect.DeepEqual(evidence.Closure, restartCapA2ExactClosure) {
				t.Fatalf("evidence closure = %#v, want %#v", evidence.Closure, restartCapA2ExactClosure)
			}
			if !reflect.DeepEqual(evidence.TCB.StandardAxioms, restartCapA2ExactAllowlist) {
				t.Fatalf("TCB standard axioms = %#v, want %#v", evidence.TCB.StandardAxioms, restartCapA2ExactAllowlist)
			}
			if !reflect.DeepEqual(evidence.TCB.ObservedStandardAxioms, test.observedTCB) {
				t.Fatalf("TCB observed axioms = %#v, want %#v", evidence.TCB.ObservedStandardAxioms, test.observedTCB)
			}
		})
	}
}

func TestRestartCapA2BackendRejectsInvalidClosureReports(t *testing.T) {
	implementation := restartCapA2EmptyReportLine("GoTT.RestartCap.Implementation")
	specification := restartCapA2EmptyReportLine("GoTT.RestartCap.Specification")
	theorem := restartCapA2EmptyReportLine("GoTT.RestartCap.RestartCapReachedMatchesSpecification")
	tests := []struct {
		name   string
		report string
		want   string
	}{
		{name: "empty output", report: "", want: "axiom report is empty"},
		{name: "missing Implementation", report: specification + theorem, want: "axiom report has 2 lines, want exactly 3"},
		{name: "missing Specification", report: implementation + theorem, want: "axiom report has 2 lines, want exactly 3"},
		{name: "missing theorem", report: implementation + specification, want: "axiom report has 2 lines, want exactly 3"},
		{name: "duplicate declaration", report: implementation + specification + specification, want: "axiom report duplicates declaration"},
		{name: "malformed report", report: implementation + specification + "not a report\n", want: "malformed axiom report line 3"},
		{name: "sorryAx", report: implementation + specification + restartCapA2AxiomReportLine("GoTT.RestartCap.RestartCapReachedMatchesSpecification", "sorryAx"), want: "sorryAx is forbidden"},
		{name: "unexpected or unlisted axiom", report: implementation + specification + restartCapA2AxiomReportLine("GoTT.RestartCap.RestartCapReachedMatchesSpecification", "unexpectedAx"), want: "axiom \"unexpectedAx\" is not in the permitted closure"},
		{name: "unlisted declaration", report: implementation + specification + restartCapA2EmptyReportLine("GoTT.RestartCap.Unlisted"), want: "is for unlisted declaration"},
		{name: "duplicate axiom", report: implementation + specification + restartCapA2AxiomReportLine("GoTT.RestartCap.RestartCapReachedMatchesSpecification", "propext", "propext"), want: "duplicate axiom \"propext\""},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			evidence, err := restartCapA2RunBackend(t, test.report, nil)
			restartCapA2RequireRejected(t, evidence, err, test.want)
		})
	}
}

func TestRestartCapA2BackendRejectsRunnerAxiomMapDisagreement(t *testing.T) {
	report := restartCapA2Report(map[string][]string{
		"GoTT.RestartCap.RestartCapReachedMatchesSpecification": []string{"propext"},
	})
	withExtraDeclaration := restartCapA2ExpectedAxioms([]string{"propext"})
	withExtraDeclaration["GoTT.RestartCap.Unlisted"] = []string{"propext"}
	tests := []struct {
		name   string
		runner map[string][]string
	}{
		{
			name:   "present empty map",
			runner: map[string][]string{},
		},
		{
			name:   "different axiom list",
			runner: restartCapA2ExpectedAxioms([]string{"Classical.choice"}),
		},
		{
			name: "missing closure declaration",
			runner: map[string][]string{
				"GoTT.RestartCap.Implementation": []string{},
				"GoTT.RestartCap.Specification":  []string{},
			},
		},
		{name: "extra closure declaration", runner: withExtraDeclaration},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			evidence, err := restartCapA2RunBackend(t, report, test.runner)
			restartCapA2RequireRejected(t, evidence, err, "pinned Lean runner axiom map differs from its audit report")
		})
	}
}
