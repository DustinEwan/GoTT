package leanbridge

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"path/filepath"
	"reflect"
)

// ValidateAppEntrypointEvidence reauthenticates evidence against the exact
// function and binding supplied by the caller. It is exported only within this
// internal package so the public facade can apply the same defense-in-depth
// check after receiving the internal representation.
func ValidateAppEntrypointEvidence(fn any, binding SpecBinding, evidence appEntrypointEvidence) error {
	if err := validateAppEntrypointEvidenceBase(evidence); err != nil {
		return fmt.Errorf("validate app evidence base: %w", err)
	}

	// Rebind the actual implementation, rather than trusting function metadata
	// embedded in the evidence. Re-export the approved implementation and
	// deterministic manifest so every base artifact is compared with current
	// source, SSA, specification, domain, and hash authentication.
	appBinding, err := bindAppEntrypoint(fn, binding)
	if err != nil {
		return fmt.Errorf("rebind app entrypoint: %w", err)
	}
	if appBinding == nil {
		return fmt.Errorf("rebind app entrypoint returned nil")
	}
	operations := appEntrypointManifestOperationsForProduction()
	prepared, err := prepareAppEntrypointBinding(appBinding, operations)
	if err != nil {
		return fmt.Errorf("prepare app evidence authentication: %w", err)
	}
	implementation, err := operations.exportConstant(prepared.exportIR, prepared.metadata.implementationDeclaration, prepared.constant)
	if err != nil {
		return fmt.Errorf("re-export app implementation for evidence authentication: %w", err)
	}
	expectedImplementation := expectedAppEntrypointImplementation(prepared.metadata.implementationDeclaration, prepared.constant)
	if !bytes.Equal(implementation, expectedImplementation) {
		return fmt.Errorf("re-exported app implementation differs from the approved lowering")
	}
	manifestBytes, err := encodeAppEntrypointManifest(expectedAppEntrypointManifest(prepared, implementation))
	if err != nil {
		return fmt.Errorf("encode app manifest for evidence authentication: %w", err)
	}
	expected := appEntrypointEvidenceFromPrepared(prepared, implementation, manifestBytes)

	// The runner adds audit and executable fields after constructing the base
	// evidence. Compare every base field exactly, then authenticate those added
	// fields independently below.
	actualBase := appEntrypointEvidenceBaseForComparison(evidence)
	expectedBase := appEntrypointEvidenceBaseForComparison(expected)
	if !reflect.DeepEqual(actualBase, expectedBase) {
		return fmt.Errorf("app evidence does not match the rebound source, SSA, specification, domain, and manifest")
	}

	if len(evidence.AuditStderr) != 0 {
		return fmt.Errorf("app evidence audit emitted stderr")
	}
	parsedAxioms, err := parseLeanAxiomReport(evidence.AuditStdout, expected.Closure)
	if err != nil {
		return fmt.Errorf("parse app evidence axiom audit: %w", err)
	}
	if !reflect.DeepEqual(parsedAxioms, evidence.Axioms) {
		return fmt.Errorf("app evidence axiom map differs from its audit report")
	}
	if err := requireSigned64GeqStandardAxiomAllowlist(parsedAxioms, expected.Closure); err != nil {
		return fmt.Errorf("validate app evidence axiom audit: %w", err)
	}
	if !reflect.DeepEqual(evidence.TCB.StandardAxioms, restartCapStandardAxiomAllowlist) {
		return fmt.Errorf("app evidence standard axiom boundary is not the exact allowlist")
	}
	if !reflect.DeepEqual(evidence.TCB.ObservedStandardAxioms, observedEntrypointStandardAxioms(parsedAxioms, expected.Closure)) {
		return fmt.Errorf("app evidence observed axioms differ from its audit report")
	}

	combined := append([]byte(nil), expected.Implementation...)
	if len(combined) == 0 || combined[len(combined)-1] != '\n' {
		combined = append(combined, '\n')
	}
	combined = append(combined, expected.Spec...)
	if sha256.Sum256(combined) != evidence.CombinedSourceSHA256 {
		return fmt.Errorf("app evidence combined-source hash is stale or tampered")
	}

	if !filepath.IsAbs(evidence.TCB.LeanExecutable) || filepath.Clean(evidence.TCB.LeanExecutable) != evidence.TCB.LeanExecutable ||
		!validAppSHA256Text(evidence.TCB.LeanExecutableSHA256) {
		return fmt.Errorf("app evidence Lean executable identity is malformed")
	}
	// Re-resolve the pinned tool in the current authenticated environment and
	// compare both its canonical path and content digest. A fabricated but
	// plausible executable string or hash is not sufficient evidence.
	tools, err := entrypointLockedTools(entrypointRunnerOperationsForProduction())
	if err != nil {
		return fmt.Errorf("revalidate pinned Lean executable: %w", err)
	}
	if tools == nil || tools.lean == "" || tools.leanIdentity.info == nil {
		return fmt.Errorf("revalidate pinned Lean executable returned incomplete identity")
	}
	if evidence.TCB.LeanExecutable != tools.lean || evidence.TCB.LeanExecutableSHA256 != restartCapHashHex(tools.leanIdentity.digest) {
		return fmt.Errorf("app evidence Lean executable differs from the pinned tool")
	}
	return nil
}

// appEntrypointEvidenceBaseForComparison removes only fields installed by the
// runner. The remaining representation includes every source, artifact, hash,
// domain, closure, and non-runner TCB field.
func appEntrypointEvidenceBaseForComparison(evidence appEntrypointEvidence) appEntrypointEvidence {
	evidence.CombinedSourceSHA256 = [sha256.Size]byte{}
	evidence.AuditStdout = nil
	evidence.AuditStderr = nil
	evidence.Axioms = nil
	evidence.TCB.LeanExecutable = ""
	evidence.TCB.LeanExecutableSHA256 = ""
	evidence.TCB.StandardAxioms = nil
	evidence.TCB.ObservedStandardAxioms = nil
	return evidence
}
