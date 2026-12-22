//go:build linux

package leanbridge

import (
	"context"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/selfcontained/backoff"
)

func TestAppFacadeRejectsSyntheticNonzeroEvidence(t *testing.T) {
	previous := appSpecVerificationBackend
	t.Cleanup(func() { appSpecVerificationBackend = previous })
	appSpecVerificationBackend = func(context.Context, any, SpecBinding) (VerificationResult, appEntrypointEvidence, error) {
		return LeanImplementationLevel, appEntrypointEvidence{AuditStdout: []byte("synthetic")}, nil
	}

	result, evidence, err := VerifySpecWithBinding(t, backoff.BackoffReady, appNegativeValidBinding(t))
	appNegativeRequireUnsupported(t, result, evidence, err)
	if !strings.Contains(err.Error(), "authenticate app backend evidence") {
		t.Fatalf("synthetic evidence error = %v, want facade authentication failure", err)
	}
}

func TestAppFacadeRejectsNilTestingT(t *testing.T) {
	previous := appSpecVerificationBackend
	t.Cleanup(func() { appSpecVerificationBackend = previous })
	appSpecVerificationBackend = func(context.Context, any, SpecBinding) (VerificationResult, appEntrypointEvidence, error) {
		t.Fatal("backend must not be called for a nil testing.T")
		return Unsupported, appEntrypointEvidence{}, nil
	}
	binding := appNegativeValidBinding(t)

	result, evidence, err := VerifySpecWithBinding(nil, backoff.BackoffReady, binding)
	appNegativeRequireUnsupported(t, result, evidence, err)
	if !strings.Contains(err.Error(), "testing.T is nil") {
		t.Fatalf("nil testing.T error = %v, want explicit nil guard", err)
	}
}
