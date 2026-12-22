package leanbridge

import (
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"reflect"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/selfcontained/backoff"
)

func u3ValidRunnerEvidence(authenticated appEntrypointEvidence) signed64GeqRunnerEvidence {
	combined := append([]byte(nil), authenticated.Implementation...)
	if len(combined) == 0 || combined[len(combined)-1] != '\n' {
		combined = append(combined, '\n')
	}
	combined = append(combined, authenticated.Spec...)
	axioms := make(map[string][]string, len(authenticated.Closure))
	var report strings.Builder
	for _, declaration := range authenticated.Closure {
		axioms[declaration] = []string{}
		fmt.Fprintf(&report, "'%s' does not depend on any axioms\n", declaration)
	}
	return signed64GeqRunnerEvidence{
		SpecID: authenticated.SpecID, Source: append([]byte(nil), authenticated.Source...),
		CanonicalIR: append([]byte(nil), authenticated.CanonicalIR...), Spec: append([]byte(nil), authenticated.Spec...),
		DomainBytes: append([]byte(nil), authenticated.DomainBytes...), Implementation: append([]byte(nil), authenticated.Implementation...),
		Manifest: append([]byte(nil), authenticated.Manifest...),
		Domain: signed64GeqRunnerDomain{
			GoType: authenticated.Domain.GoType, LeanType: authenticated.Domain.LeanType, Representation: authenticated.Domain.Representation,
			Width: authenticated.Domain.Width, Signed: authenticated.Domain.Signed, Min: authenticated.Domain.Min, Max: authenticated.Domain.Max,
		},
		SourceSHA256: authenticated.SourceSHA256, CanonicalIRSHA256: authenticated.CanonicalIRSHA256,
		SpecSHA256: authenticated.SpecSHA256, DomainSHA256: authenticated.DomainSHA256,
		ImplementationSHA256: authenticated.ImplementationSHA256, ManifestSHA256: authenticated.ManifestSHA256,
		Lowering: authenticated.Lowering, Toolchain: authenticated.Toolchain,
		TCB: signed64GeqRunnerTCBEvidence{
			LeanRunner: appEntrypointRunnerTCB, LeanToolchain: PinnedLeanToolchain,
			LeanExecutable: "/tmp/pinned-lean", LeanExecutableSHA256: strings.Repeat("a", 64),
			StandardAxioms: append([]string(nil), restartCapStandardAxiomAllowlist...),
		},
		Closure: append([]string(nil), authenticated.Closure...), Axioms: axioms,
		CombinedSourceSHA256: sha256.Sum256(combined), AuditStdout: []byte(report.String()),
	}
}

func u3ValidRunnerEvidenceFromMetadata(metadata signed64GeqRunnerMetadata) signed64GeqRunnerEvidence {
	return u3ValidRunnerEvidence(appEntrypointEvidence{
		SpecID: metadata.SpecID, Source: metadata.Source, CanonicalIR: metadata.CanonicalIR,
		Spec: metadata.Spec, DomainBytes: metadata.DomainBytes, Implementation: metadata.Implementation, Manifest: metadata.Manifest,
		Domain: appSemanticDomain{
			GoType: metadata.Domain.GoType, LeanType: metadata.Domain.LeanType, Representation: metadata.Domain.Representation,
			Width: metadata.Domain.Width, Signed: metadata.Domain.Signed, Min: metadata.Domain.Min, Max: metadata.Domain.Max,
		},
		SourceSHA256: metadata.SourceSHA256, CanonicalIRSHA256: metadata.CanonicalIRSHA256,
		SpecSHA256: metadata.SpecSHA256, DomainSHA256: metadata.DomainSHA256,
		ImplementationSHA256: metadata.ImplementationSHA256, ManifestSHA256: metadata.ManifestSHA256,
		Lowering: appEntrypointLowering, Toolchain: PinnedLeanToolchain, Closure: []string{
			metadata.ImplementationDeclaration, metadata.SpecificationDeclaration, metadata.ProofDeclaration,
		},
	})
}

func TestConvertSigned64GeqRunnerEvidence(t *testing.T) {
	bound := u3BindBackoff(t)
	session := u3NewAppManifestSession(t, bound, appEntrypointManifestOperationsForProduction())
	authenticated, err := session.Authenticate(bound)
	if err != nil {
		t.Fatal(err)
	}
	runner := u3ValidRunnerEvidence(authenticated)
	converted, err := convertSigned64GeqRunnerEvidence(authenticated, runner)
	if err != nil {
		t.Fatalf("valid runner evidence rejected: %v", err)
	}
	if err := validateAppEntrypointEvidenceBase(converted); err != nil {
		t.Fatalf("converted evidence failed validation: %v", err)
	}
	if converted.CombinedSourceSHA256 == ([sha256.Size]byte{}) || len(converted.Axioms) != len(converted.Closure) {
		t.Fatal("converted evidence omitted runner audit data")
	}
	converted.Axioms[converted.Closure[0]] = append(converted.Axioms[converted.Closure[0]], "propext")
	if reflect.DeepEqual(converted.Axioms, runner.Axioms) {
		t.Fatal("converted evidence aliases runner axiom map")
	}
}

func TestConvertSigned64GeqRunnerEvidenceRejectsTampering(t *testing.T) {
	bound := u3BindBackoff(t)
	session := u3NewAppManifestSession(t, bound, appEntrypointManifestOperationsForProduction())
	authenticated, err := session.Authenticate(bound)
	if err != nil {
		t.Fatal(err)
	}
	tests := []struct {
		name   string
		mutate func(*signed64GeqRunnerEvidence)
	}{
		{name: "source bytes", mutate: func(evidence *signed64GeqRunnerEvidence) { evidence.Source[0] ^= 0xff }},
		{name: "stale manifest hash", mutate: func(evidence *signed64GeqRunnerEvidence) { evidence.ManifestSHA256[0] ^= 0xff }},
		{name: "malformed audit", mutate: func(evidence *signed64GeqRunnerEvidence) { evidence.AuditStdout = []byte("not an axiom report\n") }},
		{name: "forbidden axiom", mutate: func(evidence *signed64GeqRunnerEvidence) {
			evidence.AuditStdout = []byte(fmt.Sprintf("'%s' depends on axioms: [sorryAx]\n", evidence.Closure[0]))
		}},
		{name: "combined hash", mutate: func(evidence *signed64GeqRunnerEvidence) { evidence.CombinedSourceSHA256[0] ^= 0xff }},
		{name: "executable hash", mutate: func(evidence *signed64GeqRunnerEvidence) { evidence.TCB.LeanExecutableSHA256 = "bad" }},
		{name: "closure", mutate: func(evidence *signed64GeqRunnerEvidence) { evidence.Closure[0] = "GoTT.Backoff.Wrong" }},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			runner := u3ValidRunnerEvidence(authenticated)
			test.mutate(&runner)
			if _, err := convertSigned64GeqRunnerEvidence(authenticated, runner); err == nil {
				t.Fatal("tampered runner evidence was accepted")
			}
		})
	}

	malformed := cloneAppEntrypointEvidence(authenticated)
	malformed.Manifest[0] ^= 0xff
	if err := validateAppEntrypointEvidenceBase(malformed); err == nil {
		t.Fatal("malformed evidence artifact was accepted")
	}

	semanticallyTampered := cloneAppEntrypointEvidence(authenticated)
	manifest, err := decodeAppEntrypointManifestStrict(semanticallyTampered.Manifest)
	if err != nil {
		t.Fatal(err)
	}
	manifest.Lowering.Operation = "tampered"
	semanticallyTampered.Manifest, err = encodeAppEntrypointManifest(manifest)
	if err != nil {
		t.Fatal(err)
	}
	semanticallyTampered.ManifestSHA256 = sha256.Sum256(semanticallyTampered.Manifest)
	if err := validateAppEntrypointEvidenceBase(semanticallyTampered); err == nil {
		t.Fatal("semantically tampered manifest was accepted with a recomputed hash")
	}
}

func TestVerifyAppSpecWithBindingCleanupControlsResult(t *testing.T) {
	for _, test := range []struct {
		name         string
		failSession  bool
		wantResult   VerificationResult
		wantErr      bool
		wantEvidence bool
	}{
		{name: "success", wantResult: LeanImplementationLevel, wantEvidence: true},
		{name: "session cleanup failure", failSession: true, wantResult: Unsupported, wantErr: true},
	} {
		t.Run(test.name, func(t *testing.T) {
			operations := appSpecArtifactOperationsForProduction()
			root := t.TempDir()
			var tempParent string
			operations.mkdirTemp = func(string, string) (string, error) {
				path, err := os.MkdirTemp(root, appEntrypointVerificationTempPattern)
				tempParent = path
				return path, err
			}
			operations.newSession = func(binding *appEntrypointBinding, parent string) (*appEntrypointManifestSession, error) {
				session, err := newAppEntrypointManifestSession(binding, parent)
				if session != nil && test.failSession {
					session.operations.removeAll = func(string) error { return errors.New("injected session cleanup failure") }
				}
				return session, err
			}
			operations.run = func(_ context.Context, metadata signed64GeqRunnerMetadata, _ string) (signed64GeqRunnerEvidence, error) {
				return u3ValidRunnerEvidenceFromMetadata(metadata), nil
			}
			result, evidence, err := verifyAppSpecWithBindingWithOperations(context.Background(), backoff.BackoffReady, u3BackoffSpecBinding(t), operations)
			if result != test.wantResult || (err != nil) != test.wantErr {
				t.Fatalf("result/err = %q/%v, want %q/wantErr=%v", result, err, test.wantResult, test.wantErr)
			}
			if test.wantErr && !errors.Is(err, ErrUnsupported) {
				t.Fatalf("error does not wrap ErrUnsupported: %v", err)
			}
			if (len(evidence.Manifest) != 0) != test.wantEvidence {
				t.Fatalf("evidence presence = %v, want %v", len(evidence.Manifest) != 0, test.wantEvidence)
			}
			if test.failSession && !reflect.DeepEqual(evidence, appEntrypointEvidence{}) {
				t.Fatal("cleanup failure returned non-zero evidence")
			}
			if tempParent == "" {
				t.Fatal("test did not create a temporary parent")
			}
			if _, statErr := os.Stat(tempParent); !os.IsNotExist(statErr) {
				t.Fatalf("verification temp parent remains after cleanup: %v", statErr)
			}
		})
	}
}
