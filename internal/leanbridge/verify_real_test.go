//go:build leanbridge && linux

package leanbridge

import (
	"errors"
	"os"
	"testing"

	"github.com/DustinEwan/GoTT/examples/selfcontained/restartcap"
)

// TestVerifySpecRealRestartCapReached is the explicitly selected public real
// verification test. Missing prerequisites are fatal, never skips. The direct
// internal run only records evidence; the public call below is the verification
// claim and must return exactly LeanImplementationLevel with a nil error.
func TestVerifySpecRealRestartCapReached(t *testing.T) {
	if !manifestProcessSupported || !manifestHandleExecutionSupported || !manifestFileNoFollowSupported {
		t.Fatal("real VerifySpec requires Linux identity-bound process, executable-handle, and no-follow support")
	}
	if os.Geteuid() == 0 {
		t.Fatal("real VerifySpec cannot run as root: the same-UID trust boundary is not acceptable")
	}

	binding, err := bindRestartCapEntrypoint(restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
	if err != nil {
		t.Fatalf("bind RestartCapReached: %v", err)
	}
	session, err := newRestartCapManifestSession(binding, t.TempDir())
	if err != nil {
		if session != nil {
			_ = session.Close()
		}
		t.Fatalf("generate E1 RestartCap session: %v", err)
	}
	evidence, backendErr := runRestartCapEntrypointBackend(t.Context(), binding, session)
	manifestBytes, bytesErr := session.Bytes()
	var manifest restartCapEntrypointManifest
	var decodeErr error
	if bytesErr == nil {
		manifest, decodeErr = decodeRestartCapEntrypointManifestStrict(manifestBytes)
	}
	closeErr := session.Close()
	if err := errors.Join(backendErr, bytesErr, decodeErr, closeErr); err != nil {
		t.Fatalf("direct pinned Lean entrypoint backend/evidence: %v", err)
	}
	if manifest.SpecID != evidence.SpecID ||
		manifest.SpecID != GOTTRestartCapReachedSpecID ||
		evidence.SpecID != GOTTRestartCapReachedSpecID {
		t.Fatalf("real manifest/evidence spec IDs = %q/%q, want %q", manifest.SpecID, evidence.SpecID, GOTTRestartCapReachedSpecID)
	}
	lowering := manifest.Lowering
	if lowering.Operation != ">=" || !lowering.Signed ||
		lowering.Left != "arg0" || lowering.Right != "3" ||
		lowering.ResultType != "Bool" || lowering.Body != restartCapManifestLoweringBody {
		t.Fatalf("real supported lowering mismatch: %+v", lowering)
	}
	if len(evidence.Axioms) != len(restartCapEntrypointClosure) {
		t.Fatalf("real audit returned %d reports, want %d", len(evidence.Axioms), len(restartCapEntrypointClosure))
	}

	// Log the actual internal evidence, not evidence from a synthetic unit
	// backend. These logs are supporting evidence for the subsequent public call.
	t.Logf("real function: package=%s name=%s IR=%s source=%s", binding.Function.Package.PkgPath, binding.Function.Function.Name(), binding.Function.IR.ID, binding.SourcePath)
	t.Logf("real function/canonical-IR SHA256: %s", evidence.CanonicalIRSHA256)
	t.Logf("real specification SHA256: %s", evidence.SpecificationSHA256)
	t.Logf("real source SHA256: %s", evidence.SourceSHA256)
	t.Logf("real implementation SHA256: %s", evidence.ImplementationSHA256)
	t.Logf("real manifest SHA256: %s combined-source SHA256: %s", evidence.ManifestSHA256, evidence.CombinedSourceSHA256)
	domain := binding.Int64Domain
	t.Logf("real Int64 domain: GoType=%s LeanType=%s width=%d signed=%t min=%d max=%d", domain.GoType, domain.LeanType, domain.Width, domain.Signed, domain.Min, domain.Max)
	t.Logf("real specification ID: %s", manifest.SpecID)
	t.Logf("real supported lowering: operation=%q signed=%t left=%q right=%q result=%q body=%q", lowering.Operation, lowering.Signed, lowering.Left, lowering.Right, lowering.ResultType, lowering.Body)
	t.Logf("real manifest TCB: Resolver=%q Extractor=%q Exporter=%q ManifestGenerator=%q FormalSemantics=%q Runner=%q LeanToolchain=%q", manifest.TCB.Resolver, manifest.TCB.Extractor, manifest.TCB.Exporter, manifest.TCB.ManifestGenerator, manifest.TCB.FormalSemantics, manifest.TCB.Runner, manifest.TCB.LeanToolchain)
	t.Logf("real TCB: runner=%s toolchain=%s executable=%s executable-SHA256=%s standard-axioms=%v observed-standard-axioms=%v", evidence.TCB.Runner, evidence.TCB.LeanToolchain, evidence.TCB.LeanExecutable, evidence.TCB.LeanExecutableSHA256, evidence.TCB.StandardAxioms, evidence.TCB.ObservedStandardAxioms)
	for _, name := range evidence.Closure {
		axioms, ok := evidence.Axioms[name]
		if !ok {
			t.Fatalf("real audit has no closure report for %s", name)
		}
		t.Logf("real closure axiom %s: %v", name, axioms)
	}
	t.Logf("real closure audit:\n%s", evidence.AuditStdout)

	result, err := VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
	if err != nil {
		t.Fatalf("public VerifySpec returned %q with error: %v", result, err)
	}
	if result != LeanImplementationLevel {
		t.Fatalf("public VerifySpec result = %q, want exactly %q", result, LeanImplementationLevel)
	}
	t.Logf("public VerifySpec result: %s", result)
}
