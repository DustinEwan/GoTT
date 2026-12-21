// Synthetic fixture — mechanics only; not production verification
package leanbridge

import (
	"context"
	"crypto/sha256"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/micropi/restartcap"
	"github.com/DustinEwan/GoTT/internal/ir"
)

func newT5SyntheticRequest(t *testing.T) specVerificationRequest {
	t.Helper()
	dir := t.TempDir()
	sourcePath := filepath.Join(dir, "source.go")
	source := []byte("package synthetic\n")
	if err := os.WriteFile(sourcePath, source, 0o600); err != nil {
		t.Fatal(err)
	}
	constant := &ir.Value{ID: "constant", Type: ir.TypeInt, Kind: ir.ValueConstant, Constant: &ir.Constant{Type: ir.TypeInt, Int: 1}}
	block := &ir.Block{ID: "entry", Instructions: []*ir.Instruction{{Op: ir.OpReturn, Operands: []*ir.Value{constant}}}}
	fn := &ir.Function{
		ID: "synthetic", PackagePath: "example/synthetic", Name: "Synthetic",
		Signature: ir.Signature{Results: []ir.Type{ir.TypeInt}},
		Source:    ir.SourceFile{Path: sourcePath, SHA256: sha256.Sum256(source)},
		Position:  ir.SourcePos{File: sourcePath, Line: 1, Column: 1},
		Entry:     block, Blocks: []*ir.Block{block}, Values: []*ir.Value{constant},
	}
	manifestBytes := syntheticManifestWithDomain(testManifestDomain)
	manifest, err := ParseManifest(manifestBytes)
	if err != nil {
		t.Fatalf("parse synthetic manifest: %v", err)
	}
	return specVerificationRequest{
		Function: &ResolvedFunction{IR: fn}, Item: manifest.Items[0],
		ManifestBytes: manifestBytes, ManifestSHA256: sha256.Sum256(manifestBytes),
	}
}

func TestSyntheticLeanBackendAlwaysFailsClosed(t *testing.T) {
	request := newT5SyntheticRequest(t)
	backend := leanSpecVerificationBackend{}
	result, err := backend.Verify(request)
	if result != Unsupported || !errors.Is(err, ErrUnsupported) {
		t.Fatalf("valid synthetic request result/error = %q, %v; want Unsupported wrapping ErrUnsupported", result, err)
	}
	for _, want := range []string{"integrity checks, not authentication", "self-supplied", "not trusted", "no proof was attempted", "approved TCB", "locked session tools", "authoritative proof closure", "domain binding"} {
		if !strings.Contains(err.Error(), want) {
			t.Fatalf("backend error %q does not identify blocker %q", err, want)
		}
	}
	result, err = backend.Verify(specVerificationRequest{})
	if result != Unsupported || !errors.Is(err, ErrUnsupported) {
		t.Fatalf("invalid synthetic request result/error = %q, %v; want Unsupported wrapping ErrUnsupported", result, err)
	}
}

func TestSyntheticVerifySpecProductionRejectsUnrelatedIdentities(t *testing.T) {
	verifySpecPreserveHooks(t)
	t.Setenv("GOTT_MICROPI_DIR", t.TempDir())
	resolved, err := ResolveFunction(restartcap.RestartCapReached)
	if err != nil {
		t.Fatal(err)
	}
	// The production public path must not turn an unrelated function/IR/item
	// combination into success through a test backend or a proof attempt.
	resolved.IR.Name = "UnrelatedFunction"
	resolveFunctionForVerification = func(any) (*ResolvedFunction, error) {
		return resolved, nil
	}
	generateManifestForVerification = func(_ context.Context, opts ManifestOptions) (*ManifestSession, error) {
		session, _, _ := verifySpecTestSession(t, opts.TempDir, true)
		return session, nil
	}
	verifySpecBackend = leanSpecVerificationBackend{}
	result, err := VerifySpec(t, restartcap.RestartCapReached, testManifestID)
	if result != Unsupported || !errors.Is(err, ErrUnsupported) || !strings.Contains(err.Error(), "no proof was attempted") {
		t.Fatalf("production VerifySpec result/error = %q/%v, want immediate Unsupported", result, err)
	}
}

func TestSyntheticLeanRequestIntegrityChecks(t *testing.T) {
	tests := []struct {
		name   string
		mutate func(*specVerificationRequest, string)
		want   string
	}{
		{name: "stale source hash", mutate: func(r *specVerificationRequest, _ string) {
			r.Function.IR.Source.SHA256 = sha256.Sum256([]byte("stale"))
		}, want: "source hash"},
		{name: "tampered source", mutate: func(_ *specVerificationRequest, path string) { _ = os.WriteFile(path, []byte("tampered\n"), 0o600) }, want: "source hash"},
		{name: "stale manifest hash", mutate: func(r *specVerificationRequest, _ string) { r.ManifestSHA256 = sha256.Sum256([]byte("stale")) }, want: "manifest hash"},
		{name: "wrong domain", mutate: func(r *specVerificationRequest, _ string) { r.Item.Domain = testManifestOtherDomain }, want: "differs"},
		{name: "wrong item", mutate: func(r *specVerificationRequest, _ string) {
			r.Item.ID = "MISSING"
			r.Item.Ref = "MISSING:0123456789ab"
		}, want: "absent"},
		{name: "manifest tamper", mutate: func(r *specVerificationRequest, _ string) {
			r.ManifestBytes = []byte(strings.Replace(string(r.ManifestBytes), testManifestDomain, testManifestOtherDomain, 1))
			r.ManifestSHA256 = sha256.Sum256(r.ManifestBytes)
		}, want: "differs"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			request := newT5SyntheticRequest(t)
			test.mutate(&request, request.Function.IR.Source.Path)
			if err := validateSpecVerificationRequest(request); err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("validation error = %v, want substring %q", err, test.want)
			}
		})
	}
}

func TestSyntheticLeanArtifactHashAndIdentityChecks(t *testing.T) {
	request := newT5SyntheticRequest(t)
	artifactPath := filepath.Join(t.TempDir(), "artifact.lean")
	artifactBytes := []byte("import GottPinnedSynthetic\n" +
		"#print axioms Helper.Theorem\n" +
		"#print axioms Teamwork.Model.One\n")
	if err := os.WriteFile(artifactPath, artifactBytes, 0o600); err != nil {
		t.Fatal(err)
	}
	artifact := leanArtifact{
		Request: request, SourcePath: request.Function.IR.Source.Path,
		SourceSHA256: request.Function.IR.Source.SHA256, ArtifactPath: artifactPath,
		ArtifactSHA256: sha256.Sum256(artifactBytes), Specification: request.Item.LeanName,
		ProofClosure: []string{"Helper.Theorem", request.Item.LeanName},
	}
	contents, err := loadLeanArtifact(artifact)
	if err != nil || len(contents.Artifact) == 0 {
		t.Fatalf("load valid synthetic artifact: %v", err)
	}
	artifact.SourceSHA256 = sha256.Sum256([]byte("stale"))
	if _, err := loadLeanArtifact(artifact); err == nil || !strings.Contains(err.Error(), "source hash") {
		t.Fatalf("stale artifact source hash error = %v", err)
	}
	artifact.SourceSHA256 = request.Function.IR.Source.SHA256
	artifact.ArtifactSHA256 = sha256.Sum256([]byte("stale"))
	if _, err := loadLeanArtifact(artifact); err == nil || !strings.Contains(err.Error(), "artifact hash") {
		t.Fatalf("stale artifact hash error = %v", err)
	}
	artifact.ArtifactSHA256 = sha256.Sum256(artifactBytes)
	artifact.Specification = testManifestOtherDomain
	if _, err := loadLeanArtifact(artifact); err == nil || !strings.Contains(err.Error(), "specification") {
		t.Fatalf("wrong specification error = %v", err)
	}
	artifact.Specification = request.Item.LeanName
	artifact.ProofClosure = []string{request.Item.LeanName, request.Item.LeanName}
	if _, err := loadLeanArtifact(artifact); err == nil || !strings.Contains(err.Error(), "duplicate") {
		t.Fatalf("duplicate closure error = %v", err)
	}
}

func TestSyntheticLeanArtifactCommandAudit(t *testing.T) {
	closure := []string{"Spec.Theorem", "Helper.Theorem"}
	valid := "import GottPinnedSynthetic\n" +
		"#print axioms Spec.Theorem\n" +
		"#print axioms Helper.Theorem\n"
	if err := validateLeanArtifactCommands([]byte(valid), closure); err != nil {
		t.Fatalf("valid artifact commands rejected: %v", err)
	}
	tests := []struct {
		name     string
		artifact string
		want     string
	}{
		{name: "malformed", artifact: "#print axioms Spec.Theorem extra\n#print axioms Helper.Theorem\n", want: "malformed"},
		{name: "duplicate", artifact: "#print axioms Spec.Theorem\n#print axioms Spec.Theorem\n#print axioms Helper.Theorem\n", want: "duplicates"},
		{name: "missing", artifact: "#print axioms Spec.Theorem\n", want: "missing"},
		{name: "unlisted", artifact: "#print axioms Spec.Theorem\n#print axioms Other.Theorem\n", want: "unlisted"},
		{name: "space indented", artifact: " #print axioms Spec.Theorem\n#print axioms Helper.Theorem\n", want: "non-audit"},
		{name: "tab indented", artifact: "\t#print axioms Spec.Theorem\n#print axioms Helper.Theorem\n", want: "non-audit"},
		{name: "forged declaration", artifact: "#print axioms Spec.Theorem\n#print axioms Helper.Theorem\ntheorem Forged.Theorem : True := by trivial\n", want: "non-audit"},
		{name: "extra spaces", artifact: "#print  axioms Spec.Theorem\n#print axioms Helper.Theorem\n", want: "malformed"},
		{name: "extra command argument", artifact: "#print axioms Spec.Theorem extra\n#print axioms Helper.Theorem\n", want: "malformed"},
		{name: "tab separator", artifact: "#print axioms\tSpec.Theorem\n#print axioms Helper.Theorem\n", want: "malformed"},
		{name: "wrong closure order", artifact: "#print axioms Helper.Theorem\n#print axioms Spec.Theorem\n", want: "exact closure order"},
		{name: "extra blank command", artifact: "#print axioms Spec.Theorem\n#print axioms Helper.Theorem\n\n", want: "line endings"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			artifact := "import GottPinnedSynthetic\n" + test.artifact
			if err := validateLeanArtifactCommands([]byte(artifact), closure); err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("artifact command error = %v, want substring %q", err, test.want)
			}
		})
	}
	if err := validateLeanAuditModule([]byte(valid), "Other.Compiled", closure); err == nil || !strings.Contains(err.Error(), "instead of compiled module") {
		t.Fatalf("wrong compiled-module import error = %v", err)
	}
}

func TestSyntheticLeanAxiomReportAudit(t *testing.T) {
	closure := []string{"Spec.Theorem", "Helper.Theorem"}
	valid := []string{
		"'Spec.Theorem' does not depend on any axioms\n'Helper.Theorem' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
		"'Spec.Theorem' depends on axioms: []\n'Helper.Theorem' does not depend on any axioms\n",
	}
	for _, report := range valid {
		if err := auditLeanAxioms([]byte(report), closure); err != nil {
			t.Fatalf("valid report rejected: %v\n%s", err, report)
		}
	}
	invalid := []struct {
		name   string
		report string
		want   string
	}{
		{name: "sorry", report: "'Spec.Theorem' depends on axioms: [sorryAx]\n'Helper.Theorem' does not depend on any axioms\n", want: "sorryAx"},
		{name: "unlisted axiom", report: "'Spec.Theorem' depends on axioms: [customAx]\n'Helper.Theorem' does not depend on any axioms\n", want: "not in the permitted"},
		{name: "duplicate axiom", report: "'Spec.Theorem' depends on axioms: [propext, propext]\n'Helper.Theorem' does not depend on any axioms\n", want: "duplicate axiom"},
		{name: "duplicate declaration", report: "'Spec.Theorem' does not depend on any axioms\n'Spec.Theorem' does not depend on any axioms\n", want: "duplicates declaration"},
		{name: "missing closure", report: "'Spec.Theorem' does not depend on any axioms\n", want: "exactly"},
		{name: "extra closure", report: "'Spec.Theorem' does not depend on any axioms\n'Helper.Theorem' does not depend on any axioms\n'Other.Theorem' does not depend on any axioms\n", want: "exactly"},
		{name: "malformed", report: "error: proof failed\n'Helper.Theorem' does not depend on any axioms\n", want: "malformed"},
		{name: "empty", report: "", want: "empty"},
	}
	for _, test := range invalid {
		t.Run(test.name, func(t *testing.T) {
			if err := auditLeanAxioms([]byte(test.report), closure); err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("audit error = %v, want substring %q", err, test.want)
			}
		})
	}
}
