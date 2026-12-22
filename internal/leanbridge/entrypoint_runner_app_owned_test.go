//go:build linux

// Mechanics-only fixtures: the fake Lean CLI checks runner plumbing. It never
// establishes verification. The checked-in tagged real Lean test covers the
// fixed path with the actual pinned toolchain.
package leanbridge

import (
	"bytes"
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"reflect"
	"strings"
	"testing"
	"time"

	"github.com/DustinEwan/GoTT/internal/ir"
	"github.com/DustinEwan/GoTT/internal/leanbridge/leanexport"
)

var signed64GeqRunnerTestClosure = []string{
	"GoTT.Backoff.Implementation",
	"GoTT.Backoff.Specification",
	"GoTT.Backoff.BackoffReadyMatchesSpecification",
}

func signed64GeqRunnerTestFunction(source []byte, constant int64) *ir.Function {
	parameter := &ir.Value{ID: "value", Type: ir.TypeInt, Kind: ir.ValueParameter}
	threshold := &ir.Value{
		ID: "threshold", Type: ir.TypeInt, Kind: ir.ValueConstant,
		Constant: &ir.Constant{Type: ir.TypeInt, Int: constant},
	}
	result := &ir.Value{ID: "ready", Type: ir.TypeBool, Kind: ir.ValueInstruction}
	geq := &ir.Instruction{Op: ir.OpGeq, Result: result, Operands: []*ir.Value{parameter, threshold}}
	ret := &ir.Instruction{Op: ir.OpReturn, Operands: []*ir.Value{result}}
	block := &ir.Block{ID: "entry", Instructions: []*ir.Instruction{geq, ret}}
	return &ir.Function{
		ID: "backoff_ready", PackagePath: "example/app", Name: "BackoffReady",
		Signature: ir.Signature{Params: []ir.Type{ir.TypeInt}, Results: []ir.Type{ir.TypeBool}},
		Source:    ir.SourceFile{Path: "app.go", SHA256: sha256.Sum256(source)},
		Entry:     block, Blocks: []*ir.Block{block},
		Values: []*ir.Value{parameter, threshold, result},
	}
}

func signed64GeqRunnerTestMetadata(t *testing.T) signed64GeqRunnerMetadata {
	t.Helper()
	const constant int64 = 5
	source := []byte("package example/app\n")
	function := signed64GeqRunnerTestFunction(source, constant)
	implementation, err := leanexport.ExportSigned64GeqConstant(function, signed64GeqRunnerTestClosure[0], constant)
	if err != nil {
		t.Fatalf("export mechanics fixture: %v", err)
	}
	// This is a genuine >= specification template, not a True/self-rooted
	// proof. The mechanics fixture does not claim that the fake CLI compiled it.
	spec := []byte(`/-
Exact bounded signed int64 entrypoint:
` + "`" + `GoTT.Backoff.Implementation (arg0 : Int) : Bool` + "`" + `, with ` + "`" + `value` + "`" + ` in
` + "`" + `[-9223372036854775808, 9223372036854775807].` + "`" + `
-/
def GoTT.Backoff.Specification (value : Int) : Bool :=
  if value < (5 : Int) then false else true

theorem GoTT.Backoff.BackoffReadyMatchesSpecification
    (value : Int)
    (_lowerBound : -(9223372036854775808 : Int) ≤ value)
    (_upperBound : value ≤ 9223372036854775807) :
    GoTT.Backoff.Implementation value = GoTT.Backoff.Specification value := by
  by_cases h : value < 5
  · simp [GoTT.Backoff.Implementation, GoTT.Backoff.Specification, h]
  · simp [GoTT.Backoff.Implementation, GoTT.Backoff.Specification, h]
    omega
`)
	domain := signed64GeqRunnerDomain{
		GoType: "int", LeanType: "Int", Representation: "signed-int64", Width: 64,
		Signed: true, Min: "-9223372036854775808", Max: "9223372036854775807",
	}
	canonicalIR := []byte(`{"shape":"signed-int64-geq","constant":5}`)
	domainBytes := []byte(`{"go_type":"int","lean_type":"Int","representation":"signed-int64","width":64,"signed":true,"min":"-9223372036854775808","max":"9223372036854775807"}`)
	manifest := []byte(`{"mechanics_fixture":true}`)
	return signed64GeqRunnerMetadata{
		SpecID: "GOTT-BACKOFF-READY-001", Function: &ResolvedFunction{IR: function},
		Source: source, CanonicalIR: canonicalIR, Spec: spec, DomainBytes: domainBytes,
		Implementation: implementation, Manifest: manifest, Domain: domain,
		SourceSHA256: sha256.Sum256(source), CanonicalIRSHA256: sha256.Sum256(canonicalIR),
		SpecSHA256: sha256.Sum256(spec), DomainSHA256: sha256.Sum256(domainBytes),
		ImplementationSHA256: sha256.Sum256(implementation), ManifestSHA256: sha256.Sum256(manifest),
		Constant:                  constant,
		ImplementationDeclaration: signed64GeqRunnerTestClosure[0],
		SpecificationDeclaration:  signed64GeqRunnerTestClosure[1],
		ProofDeclaration:          signed64GeqRunnerTestClosure[2],
	}
}

func signed64GeqRunnerTestReport(closure []string, axioms map[string][]string) string {
	var out strings.Builder
	for _, name := range closure {
		list := axioms[name]
		if len(list) == 0 {
			fmt.Fprintf(&out, "'%s' does not depend on any axioms\n", name)
			continue
		}
		fmt.Fprintf(&out, "'%s' depends on axioms: [%s]\n", name, strings.Join(list, ", "))
	}
	return out.String()
}

func signed64GeqRunnerTestCombined(metadata signed64GeqRunnerMetadata) []byte {
	combined := append([]byte(nil), metadata.Implementation...)
	if len(combined) == 0 || combined[len(combined)-1] != '\n' {
		combined = append(combined, '\n')
	}
	return append(combined, metadata.Spec...)
}

func signed64GeqRunnerWrapResult(fixture *restartCapRunnerTestFixture, wrap func(pinnedLeanResult) pinnedLeanResult) {
	original := fixture.operations.run
	fixture.operations.run = func(ctx context.Context, tools *manifestLockedTools, parent string, source []byte, closure []string, timeout time.Duration) (pinnedLeanResult, error) {
		result, err := original(ctx, tools, parent, source, closure, timeout)
		if err != nil {
			return pinnedLeanResult{}, err
		}
		return wrap(result), nil
	}
}

func requireSigned64GeqRunnerFailure(t *testing.T, evidence signed64GeqRunnerEvidence, err error, want string) {
	t.Helper()
	if err == nil || !errors.Is(err, ErrUnsupported) {
		t.Fatalf("runner error = %v, want ErrUnsupported", err)
	}
	if want != "" && !strings.Contains(err.Error(), want) {
		t.Fatalf("runner error = %q, want substring %q", err, want)
	}
	if !reflect.DeepEqual(evidence, signed64GeqRunnerEvidence{}) {
		t.Fatalf("failure returned nonzero evidence: %#v", evidence)
	}
}

func TestSigned64GeqRunnerAppOwnedBytesClosureEvidenceAndAxioms(t *testing.T) {
	metadata := signed64GeqRunnerTestMetadata(t)
	axioms := map[string][]string{
		signed64GeqRunnerTestClosure[0]: {"propext"},
		signed64GeqRunnerTestClosure[1]: {},
		signed64GeqRunnerTestClosure[2]: {"Classical.choice", "Quot.sound"},
	}
	report := signed64GeqRunnerTestReport(signed64GeqRunnerTestClosure, axioms)
	fixture := restartCapRunnerTestFixtureForTest(t, report, "")
	evidence, err := runSigned64GeqEntrypointWithOperations(context.Background(), metadata, t.TempDir(), fixture.operations)
	if err != nil {
		t.Fatalf("generalized authenticated runner: %v", err)
	}
	if !reflect.DeepEqual(evidence.Closure, signed64GeqRunnerTestClosure) {
		t.Fatalf("closure = %#v", evidence.Closure)
	}
	if !reflect.DeepEqual(evidence.Axioms, axioms) {
		t.Fatalf("axioms = %#v, want %#v", evidence.Axioms, axioms)
	}
	if evidence.Lowering != "signed-int64-geq" || evidence.Toolchain != PinnedLeanToolchain || evidence.TCB.LeanToolchain != PinnedLeanToolchain {
		t.Fatalf("incomplete lowering/toolchain evidence: %#v", evidence)
	}
	if evidence.TCB.LeanExecutable != fixture.leanPath || evidence.TCB.LeanExecutableSHA256 == "" {
		t.Fatalf("incomplete pinned executable evidence: %#v", evidence.TCB)
	}
	if !reflect.DeepEqual(evidence.TCB.StandardAxioms, restartCapStandardAxiomAllowlist) ||
		!reflect.DeepEqual(evidence.TCB.ObservedStandardAxioms, restartCapStandardAxiomAllowlist) {
		t.Fatalf("standard axiom evidence = %#v", evidence.TCB)
	}
	compiled, err := os.ReadFile(fixture.compileCapture)
	if err != nil {
		t.Fatal(err)
	}
	wantCombined := signed64GeqRunnerTestCombined(metadata)
	if !bytes.Equal(compiled, wantCombined) {
		t.Fatalf("compiled bytes differ\n got: %q\nwant: %q", compiled, wantCombined)
	}
	if !bytes.Contains(compiled, []byte("(5 : Int)")) || bytes.Contains(compiled, []byte("GoTT.RestartCap")) {
		t.Fatalf("compiled source did not preserve app-owned lowering: %q", compiled)
	}
	if evidence.CombinedSourceSHA256 != sha256.Sum256(compiled) {
		t.Fatalf("combined source hash does not match compiled bytes")
	}
	audit, err := os.ReadFile(fixture.auditCapture)
	if err != nil {
		t.Fatal(err)
	}
	if want := leanAuditModule(pinnedLeanCompiledModule, signed64GeqRunnerTestClosure); !bytes.Equal(audit, want) {
		t.Fatalf("audit commands differ\n got: %q\nwant: %q", audit, want)
	}
	if !bytes.Equal(evidence.AuditStdout, []byte(report)) || len(evidence.AuditStderr) != 0 {
		t.Fatalf("audit output evidence mismatch")
	}
	for name, artifacts := range map[string]struct{ got, want []byte }{
		"source": {evidence.Source, metadata.Source}, "canonical IR": {evidence.CanonicalIR, metadata.CanonicalIR},
		"spec": {evidence.Spec, metadata.Spec}, "domain": {evidence.DomainBytes, metadata.DomainBytes},
		"implementation": {evidence.Implementation, metadata.Implementation}, "manifest": {evidence.Manifest, metadata.Manifest},
	} {
		if !bytes.Equal(artifacts.got, artifacts.want) {
			t.Fatalf("%s evidence bytes differ", name)
		}
	}

	// Evidence owns its slices and does not alias the authenticated snapshot.
	metadata.Source[0] = 'X'
	metadata.Spec[0] = 'X'
	if bytes.Equal(evidence.Source, metadata.Source) || bytes.Equal(evidence.Spec, metadata.Spec) {
		t.Fatal("evidence aliases authenticated input slices")
	}
}

func TestSigned64GeqRunnerStandardAxiomAllowlist(t *testing.T) {
	standard := map[string][]string{signed64GeqRunnerTestClosure[2]: {"propext", "Classical.choice", "Quot.sound"}}
	if err := requireSigned64GeqStandardAxiomAllowlist(standard, signed64GeqRunnerTestClosure); err != nil {
		t.Fatalf("standard axioms rejected: %v", err)
	}
	for _, axiom := range []string{"sorryAx", "Custom.axiom"} {
		axioms := map[string][]string{signed64GeqRunnerTestClosure[2]: {axiom}}
		err := requireSigned64GeqStandardAxiomAllowlist(axioms, signed64GeqRunnerTestClosure)
		if err == nil || !strings.Contains(err.Error(), "app-owned signed Int64 >=") {
			t.Fatalf("axiom %q error = %v, want app-owned allowlist failure", axiom, err)
		}
	}
}

func TestSigned64GeqRunnerRejectsUnsupportedMetadataAndReports(t *testing.T) {
	tests := []struct {
		name   string
		mutate func(*testing.T, *signed64GeqRunnerMetadata, *restartCapRunnerTestFixture, string)
		report func(string) string
		want   string
	}{
		{name: "tampered specification hash", mutate: func(_ *testing.T, metadata *signed64GeqRunnerMetadata, _ *restartCapRunnerTestFixture, _ string) {
			metadata.Spec[0] = 'X'
		}, want: "specification artifact hash"},
		{name: "constant metadata mismatch", mutate: func(_ *testing.T, metadata *signed64GeqRunnerMetadata, _ *restartCapRunnerTestFixture, _ string) {
			metadata.Constant = 6
		}, want: "authenticated constant"},
		{name: "unsupported shape", mutate: func(_ *testing.T, metadata *signed64GeqRunnerMetadata, _ *restartCapRunnerTestFixture, _ string) {
			metadata.Function.IR.Entry.Instructions[0].Op = ir.OpAdd
		}, want: "first instruction must be Geq"},
		{name: "duplicate closure", mutate: func(_ *testing.T, metadata *signed64GeqRunnerMetadata, _ *restartCapRunnerTestFixture, _ string) {
			metadata.ProofDeclaration = metadata.SpecificationDeclaration
		}, want: "declaration closure"},
		{name: "stderr", mutate: func(_ *testing.T, _ *signed64GeqRunnerMetadata, fixture *restartCapRunnerTestFixture, _ string) {
			signed64GeqRunnerWrapResult(fixture, func(result pinnedLeanResult) pinnedLeanResult {
				result.Stderr = []byte("warning must fail closed\n")
				return result
			})
		}, want: "emitted stderr"},
		{name: "missing declaration report", report: func(report string) string {
			return restartCapRunnerTestWithoutLastReport(report)
		}, want: "want exactly 3"},
		{name: "sorryAx", report: func(_ string) string {
			return signed64GeqRunnerTestReport(signed64GeqRunnerTestClosure, map[string][]string{
				signed64GeqRunnerTestClosure[2]: {"sorryAx"},
			})
		}, want: "sorryAx"},
		{name: "unknown axiom", report: func(_ string) string {
			return signed64GeqRunnerTestReport(signed64GeqRunnerTestClosure, map[string][]string{
				signed64GeqRunnerTestClosure[2]: {"Custom.axiom"},
			})
		}, want: "not in the permitted closure"},
		{name: "runner axiom map mismatch", mutate: func(_ *testing.T, _ *signed64GeqRunnerMetadata, fixture *restartCapRunnerTestFixture, _ string) {
			signed64GeqRunnerWrapResult(fixture, func(result pinnedLeanResult) pinnedLeanResult {
				result.Axioms = map[string][]string{signed64GeqRunnerTestClosure[0]: {"propext"}}
				return result
			})
		}, want: "axiom map differs"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			metadata := signed64GeqRunnerTestMetadata(t)
			report := signed64GeqRunnerTestReport(signed64GeqRunnerTestClosure, nil)
			if test.report != nil {
				report = test.report(report)
			}
			fixture := restartCapRunnerTestFixtureForTest(t, report, "")
			if test.mutate != nil {
				test.mutate(t, &metadata, fixture, report)
			}
			evidence, err := runSigned64GeqEntrypointWithOperations(context.Background(), metadata, t.TempDir(), fixture.operations)
			requireSigned64GeqRunnerFailure(t, evidence, err, test.want)
		})
	}

	t.Run("relative temp parent", func(t *testing.T) {
		metadata := signed64GeqRunnerTestMetadata(t)
		fixture := restartCapRunnerTestFixtureForTest(t, signed64GeqRunnerTestReport(signed64GeqRunnerTestClosure, nil), "")
		evidence, err := runSigned64GeqEntrypointWithOperations(context.Background(), metadata, "relative", fixture.operations)
		requireSigned64GeqRunnerFailure(t, evidence, err, "clean absolute path")
	})
	t.Run("runner error", func(t *testing.T) {
		metadata := signed64GeqRunnerTestMetadata(t)
		fixture := restartCapRunnerTestFixtureForTest(t, signed64GeqRunnerTestReport(signed64GeqRunnerTestClosure, nil), "")
		fixture.operations.run = func(context.Context, *manifestLockedTools, string, []byte, []string, time.Duration) (pinnedLeanResult, error) {
			return pinnedLeanResult{}, errors.New("invalid Lean proof")
		}
		evidence, err := runSigned64GeqEntrypointWithOperations(context.Background(), metadata, t.TempDir(), fixture.operations)
		requireSigned64GeqRunnerFailure(t, evidence, err, "invalid Lean proof")
	})
	t.Run("panic fails closed", func(t *testing.T) {
		metadata := signed64GeqRunnerTestMetadata(t)
		fixture := restartCapRunnerTestFixtureForTest(t, signed64GeqRunnerTestReport(signed64GeqRunnerTestClosure, nil), "")
		fixture.operations.run = func(context.Context, *manifestLockedTools, string, []byte, []string, time.Duration) (pinnedLeanResult, error) {
			panic("injected runner panic")
		}
		evidence, err := runSigned64GeqEntrypointWithOperations(context.Background(), metadata, t.TempDir(), fixture.operations)
		requireSigned64GeqRunnerFailure(t, evidence, err, "internal backend panic")
	})
}
