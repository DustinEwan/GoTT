//go:build linux

package leanbridge

// These tests exercise invalid audit reports through the public production
// VerifySpec path. The observer delegates to the real Lean backend, and the
// executable fake only reaches the audit parser with deliberately invalid
// reports. No fake report is used to establish LeanImplementationLevel; the
// genuine positive claim remains TestVerifySpecRealRestartCapReached.

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/selfcontained/restartcap"
)

func restartCapA2PublicEmptyReportLine(name string) string {
	return fmt.Sprintf("'%s' does not depend on any axioms\n", name)
}

func restartCapA2PublicAxiomReportLine(name string, axioms ...string) string {
	return fmt.Sprintf("'%s' depends on axioms: [%s]\n", name, strings.Join(axioms, ", "))
}

// restartCapA2PublicWriteFakeLean installs an identity-bound pinned-Lean fake.
// It accepts the version probe and separate compile, creates a nonempty olean,
// and emits report only from the second --stdin invocation (the import audit).
func restartCapA2PublicWriteFakeLean(t *testing.T, bin, marker, report string) {
	t.Helper()
	quotedMarker := restartCapF1ShellQuote(marker)
	script := "#!/bin/sh\n" +
		"if [ \"$#\" -eq 1 ] && [ \"$1\" = \"--version\" ]; then\n" +
		"  printf '%s\\n' version >> " + quotedMarker + "\n" +
		"  printf '%s\\n' 'Lean (version 4.37.0, x86_64-unknown-linux-gnu)'\n" +
		"  exit 0\n" +
		"fi\n" +
		"if [ \"$1\" = \"--stdin\" ] && [ \"$2\" = \"-R\" ]; then\n" +
		"  /bin/cat >/dev/null\n" +
		"  printf '%s\\n' compile >> " + quotedMarker + "\n" +
		"  output=\n" +
		"  while [ \"$#\" -gt 0 ]; do\n" +
		"    if [ \"$1\" = \"-o\" ]; then output=$2; shift 2; else shift; fi\n" +
		"  done\n" +
		"  [ -n \"$output\" ] || exit 90\n" +
		"  case \"$output\" in /proc/self/fd/4/*.olean) ;; *) exit 91;; esac\n" +
		"  ( set -C; printf '%s\\n' 'nonempty fake compiled artifact' > \"$output\" ) || exit 92\n" +
		"  exit 0\n" +
		"fi\n" +
		"if [ \"$#\" -eq 1 ] && [ \"$1\" = \"--stdin\" ]; then\n" +
		"  /bin/cat >/dev/null\n" +
		"  printf '%s\\n' audit >> " + quotedMarker + "\n" +
		"  printf '%s' " + restartCapF1ShellQuote(report) + "\n" +
		"  exit 0\n" +
		"fi\n" +
		"exit 94\n"
	if err := os.WriteFile(filepath.Join(bin, "lean"), []byte(script), 0o700); err != nil {
		t.Fatal(err)
	}
}

func restartCapA2PublicRequireRejected(t *testing.T, result VerificationResult, err error, want string) {
	t.Helper()
	if result != Unsupported {
		t.Fatalf("VerifySpec result = %q, want Unsupported", result)
	}
	if err == nil || !errors.Is(err, ErrUnsupported) {
		t.Fatalf("VerifySpec error = %v, want an error wrapping ErrUnsupported", err)
	}
	for _, stage := range []string{
		"backend verification",
		"RestartCap GoTT backend",
		"RestartCap pinned Lean entrypoint backend",
		"run pinned Lean entrypoint audit",
		"invalid pinned Lean import audit closure report",
		want,
	} {
		if !strings.Contains(err.Error(), stage) {
			t.Fatalf("VerifySpec error = %q, want audit failure stage or cause %q", err, stage)
		}
	}
}

func restartCapA2PublicRequireAuditInvocations(t *testing.T, marker string) {
	t.Helper()
	contents, err := os.ReadFile(marker)
	if err != nil {
		t.Fatalf("read fake Lean invocation marker: %v", err)
	}
	if got, want := string(contents), "version\ncompile\naudit\n"; got != want {
		t.Fatalf("fake Lean invocations = %q, want version, compile, then audit: %q", got, want)
	}
}

func TestRestartCapA2PublicRejectsInvalidAuditReports(t *testing.T) {
	implementation := restartCapA2PublicEmptyReportLine(restartCapImplementationDecl)
	specification := restartCapA2PublicEmptyReportLine(restartCapSpecificationDecl)
	theorem := restartCapA2PublicEmptyReportLine(restartCapSpecificationMatchesDeclaration)
	prefix := implementation + specification
	tests := []struct {
		name   string
		report string
		want   string
	}{
		{name: "empty report", report: "", want: "axiom report is empty"},
		{name: "missing Implementation", report: specification + theorem, want: "axiom report has 2 lines, want exactly 3"},
		{name: "missing Specification", report: implementation + theorem, want: "axiom report has 2 lines, want exactly 3"},
		{name: "missing theorem", report: prefix, want: "axiom report has 2 lines, want exactly 3"},
		{name: "malformed report", report: prefix + "not a Lean axiom report\n", want: "malformed axiom report line 3"},
		{name: "sorryAx", report: prefix + restartCapA2PublicAxiomReportLine(restartCapSpecificationMatchesDeclaration, "sorryAx"), want: "sorryAx is forbidden"},
		{name: "unexpected axiom", report: prefix + restartCapA2PublicAxiomReportLine(restartCapSpecificationMatchesDeclaration, "unexpectedAx"), want: "axiom \"unexpectedAx\" is not in the permitted closure"},
		{name: "unlisted axiom", report: prefix + restartCapA2PublicAxiomReportLine(restartCapSpecificationMatchesDeclaration, "GoTT.Unlisted.axiom"), want: "axiom \"GoTT.Unlisted.axiom\" is not in the permitted closure"},
		{name: "unlisted declaration", report: prefix + restartCapA2PublicEmptyReportLine("GoTT.RestartCap.Unlisted"), want: "is for unlisted declaration \"GoTT.RestartCap.Unlisted\""},
		{name: "duplicate declaration", report: implementation + specification + specification, want: "axiom report duplicates declaration"},
		{name: "duplicate axiom", report: prefix + restartCapA2PublicAxiomReportLine(restartCapSpecificationMatchesDeclaration, "propext", "propext"), want: "duplicate axiom \"propext\""},
	}
	for _, test := range tests {
		test := test
		t.Run(test.name, func(t *testing.T) {
			// These tests and their subtests are intentionally sequential: the
			// observer hook and process environment are restored by cleanup.
			backendCalls := restartCapF1ObserveProductionBackend(t)
			bin, fallbackMarkers := restartCapF1PrepareToolEnvironment(t)
			marker := filepath.Join(t.TempDir(), "lean-invocations")
			restartCapA2PublicWriteFakeLean(t, bin, marker, test.report)

			result, err := VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
			restartCapA2PublicRequireRejected(t, result, err, test.want)
			if *backendCalls != 1 {
				t.Fatalf("real production backend calls = %d, want 1", *backendCalls)
			}
			restartCapA2PublicRequireAuditInvocations(t, marker)
			restartCapF1RequireNoFallback(t, fallbackMarkers)
		})
	}
}
