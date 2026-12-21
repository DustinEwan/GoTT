// Synthetic fixture — mechanics only; not production verification
package leanbridge

import (
	"bytes"
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
)

func verifySpecTestImplementation(int) int { return 0 }

func TestVerifySpecSyntheticClaimContract(t *testing.T) {
	tests := []struct {
		name   string
		result VerificationResult
		want   string
	}{
		{name: "unsupported", result: Unsupported, want: "Unsupported"},
		{name: "structural only", result: StructuralOnly, want: "Structural only"},
		{name: "differential", result: Differential, want: "Differential"},
		{name: "model level", result: ModelLevel, want: "Model-level"},
		{name: "Lean implementation level", result: LeanImplementationLevel, want: "Lean implementation-level"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if string(test.result) != test.want {
				t.Fatalf("VerificationResult = %q, want %q", test.result, test.want)
			}
		})
	}
}

// verifySpecPreserveHooks restores every mutable test seam. VerifySpec tests
// must not call t.Parallel while these package-level hooks are overridden.
func verifySpecPreserveHooks(t *testing.T) {
	t.Helper()
	oldResolve := resolveFunctionForVerification
	oldGenerate := generateManifestForVerification
	oldBackend := verifySpecBackend
	t.Cleanup(func() {
		resolveFunctionForVerification = oldResolve
		generateManifestForVerification = oldGenerate
		verifySpecBackend = oldBackend
	})
}

// verifySpecTestSession constructs only an in-package synthetic session. The
// domain-bearing form uses the existing independent test-domain authentication;
// the other form deliberately remains a domain blocker for session.Manifest.
func verifySpecTestSession(t *testing.T, parent string, withDomain bool) (*ManifestSession, []byte, *int) {
	t.Helper()
	data := syntheticManifest(withDomain)
	domain, domainHash := "", ""
	if withDomain {
		domain, domainHash = testManifestDomain, testManifestDomainHash
	}
	manifest := authenticatedSyntheticManifest(t, data, domain, domainHash)
	dir, err := os.MkdirTemp(parent, "verify-spec-session-")
	if err != nil {
		t.Fatalf("create synthetic session directory: %v", err)
	}
	closeCalls := 0
	session := &ManifestSession{
		manifest: manifest,
		data:     append([]byte(nil), data...),
		dir:      dir,
		removeAll: func(path string) error {
			closeCalls++
			return os.RemoveAll(path)
		},
	}
	return session, data, &closeCalls
}

func TestVerifySpecSyntheticOrchestrationAndCleanup(t *testing.T) {
	var (
		result        VerificationResult
		err           error
		resolveCalls  int
		generateCalls int
		backendCalls  int
		resolved      = &ResolvedFunction{}
		gotFn         any
		gotRequest    specVerificationRequest
		generatedDir  string
		session       *ManifestSession
		sessionData   []byte
		closeCalls    *int
	)

	t.Run("orchestration", func(t *testing.T) {
		verifySpecPreserveHooks(t)
		microPiDir := t.TempDir()
		t.Setenv("GOTT_MICROPI_DIR", microPiDir)
		resolveFunctionForVerification = func(fn any) (*ResolvedFunction, error) {
			resolveCalls++
			gotFn = fn
			return resolved, nil
		}
		generateManifestForVerification = func(ctx context.Context, opts ManifestOptions) (*ManifestSession, error) {
			generateCalls++
			if ctx == nil {
				return nil, fmt.Errorf("generation context is nil")
			}
			if opts.MicroPiDir != microPiDir {
				return nil, fmt.Errorf("MicroPiDir = %q, want %q", opts.MicroPiDir, microPiDir)
			}
			if !filepath.IsAbs(opts.TempDir) {
				return nil, fmt.Errorf("TempDir %q is not absolute", opts.TempDir)
			}
			if _, statErr := os.Stat(opts.TempDir); statErr != nil {
				return nil, fmt.Errorf("TempDir is not usable: %w", statErr)
			}
			generatedDir = opts.TempDir
			session, sessionData, closeCalls = verifySpecTestSession(t, opts.TempDir, true)
			return session, nil
		}
		verifySpecBackend = specVerificationBackendFunc(func(request specVerificationRequest) (VerificationResult, error) {
			backendCalls++
			gotRequest = request
			return StructuralOnly, nil
		})
		result, err = VerifySpec(t, verifySpecTestImplementation, testManifestID)
	})

	if err != nil {
		t.Fatalf("VerifySpec returned error: %v", err)
	}
	if result != StructuralOnly {
		t.Fatalf("result = %q, want %q", result, StructuralOnly)
	}
	if resolveCalls != 1 || generateCalls != 1 || backendCalls != 1 {
		t.Fatalf("calls resolve/generate/backend = %d/%d/%d, want 1/1/1", resolveCalls, generateCalls, backendCalls)
	}
	if gotFn == nil || reflect.ValueOf(gotFn).Pointer() != reflect.ValueOf(verifySpecTestImplementation).Pointer() {
		t.Fatal("resolver did not receive the original function value")
	}
	if generatedDir == "" || !filepath.IsAbs(generatedDir) {
		t.Fatalf("generated TempDir = %q, want an absolute path", generatedDir)
	}
	if gotRequest.Function != resolved {
		t.Fatal("backend did not receive the resolved function")
	}
	if gotRequest.Item.ID != testManifestID || gotRequest.Item.Domain != testManifestDomain || gotRequest.Item.DomainHash != testManifestDomainHash {
		t.Fatalf("backend received wrong authoritative item: %+v", gotRequest.Item)
	}
	if !bytes.Equal(gotRequest.ManifestBytes, sessionData) {
		t.Fatal("backend did not receive the exact ephemeral manifest bytes")
	}
	if gotRequest.ManifestSHA256 != sha256.Sum256(sessionData) {
		t.Fatal("backend received the wrong manifest hash")
	}
	if closeCalls == nil || *closeCalls != 1 {
		t.Fatalf("session cleanup calls = %v, want 1", closeCalls)
	}
	if session == nil {
		t.Fatal("synthetic session was not created")
	}
	if _, statErr := os.Stat(session.dir); !os.IsNotExist(statErr) {
		t.Fatalf("session directory remains after cleanup: %v", statErr)
	}
	if _, bytesErr := session.Bytes(); bytesErr == nil {
		t.Fatal("session remained readable after cleanup")
	}
}

func TestVerifySpecSyntheticNilTestingT(t *testing.T) {
	result, err := VerifySpec(nil, nil, "")
	if result != Unsupported {
		t.Fatalf("result = %q, want Unsupported", result)
	}
	if !errors.Is(err, ErrUnsupported) {
		t.Fatalf("error = %v, want ErrUnsupported", err)
	}
}

func TestVerifySpecSyntheticNilResolverHook(t *testing.T) {
	verifySpecPreserveHooks(t)
	t.Setenv("GOTT_MICROPI_DIR", t.TempDir())
	resolveFunctionForVerification = nil
	generateCalls := 0
	generateManifestForVerification = func(context.Context, ManifestOptions) (*ManifestSession, error) {
		generateCalls++
		return nil, errors.New("generator must not be called with a nil resolver hook")
	}
	result, err := VerifySpec(t, verifySpecTestImplementation, testManifestID)
	if result != Unsupported || !errors.Is(err, ErrUnsupported) || !strings.Contains(err.Error(), "resolve function hook is nil") {
		t.Fatalf("result/error = %q/%v, want Unsupported wrapping ErrUnsupported for the nil resolver hook", result, err)
	}
	if generateCalls != 0 {
		t.Fatalf("generator called %d times with a nil resolver hook", generateCalls)
	}
}

func TestVerifySpecSyntheticNilGeneratorHook(t *testing.T) {
	verifySpecPreserveHooks(t)
	t.Setenv("GOTT_MICROPI_DIR", t.TempDir())
	resolveFunctionForVerification = func(any) (*ResolvedFunction, error) {
		return &ResolvedFunction{}, nil
	}
	generateManifestForVerification = nil
	result, err := VerifySpec(t, verifySpecTestImplementation, testManifestID)
	if result != Unsupported || !errors.Is(err, ErrUnsupported) || !strings.Contains(err.Error(), "generate ephemeral manifest hook is nil") {
		t.Fatalf("result/error = %q/%v, want Unsupported wrapping ErrUnsupported for the nil generator hook", result, err)
	}
}

func TestVerifySpecSyntheticResolutionErrorWrapsUnsupported(t *testing.T) {
	verifySpecPreserveHooks(t)
	resolutionErr := errors.New("injected resolution failure")
	resolveCalls, generateCalls, backendCalls := 0, 0, 0
	resolveFunctionForVerification = func(any) (*ResolvedFunction, error) {
		resolveCalls++
		return nil, resolutionErr
	}
	generateManifestForVerification = func(context.Context, ManifestOptions) (*ManifestSession, error) {
		generateCalls++
		return nil, errors.New("generator must not be called")
	}
	verifySpecBackend = specVerificationBackendFunc(func(specVerificationRequest) (VerificationResult, error) {
		backendCalls++
		return StructuralOnly, nil
	})
	result, err := VerifySpec(t, verifySpecTestImplementation, testManifestID)
	if result != Unsupported || !errors.Is(err, ErrUnsupported) || !errors.Is(err, resolutionErr) {
		t.Fatalf("result/error = %q/%v, want Unsupported wrapping both sentinels", result, err)
	}
	if resolveCalls != 1 || generateCalls != 0 || backendCalls != 0 {
		t.Fatalf("calls resolve/generate/backend = %d/%d/%d, want 1/0/0", resolveCalls, generateCalls, backendCalls)
	}
}

func TestVerifySpecSyntheticMissingMicroPiDirFailsBeforeGeneration(t *testing.T) {
	verifySpecPreserveHooks(t)
	t.Setenv("GOTT_MICROPI_DIR", "")
	resolveFunctionForVerification = func(any) (*ResolvedFunction, error) {
		return &ResolvedFunction{}, nil
	}
	generateCalls := 0
	generateManifestForVerification = func(context.Context, ManifestOptions) (*ManifestSession, error) {
		generateCalls++
		return nil, errors.New("generator must not be called without an explicit checkout")
	}
	result, err := VerifySpec(t, verifySpecTestImplementation, testManifestID)
	if result != Unsupported || !errors.Is(err, ErrUnsupported) {
		t.Fatalf("result/error = %q/%v, want Unsupported wrapping ErrUnsupported", result, err)
	}
	if generateCalls != 0 {
		t.Fatalf("generator called %d times without GOTT_MICROPI_DIR", generateCalls)
	}
}

func TestVerifySpecSyntheticGenerationErrorWrapsUnsupported(t *testing.T) {
	verifySpecPreserveHooks(t)
	t.Setenv("GOTT_MICROPI_DIR", t.TempDir())
	resolveFunctionForVerification = func(any) (*ResolvedFunction, error) {
		return &ResolvedFunction{}, nil
	}
	generationErr := errors.New("injected generation failure")
	generateManifestForVerification = func(context.Context, ManifestOptions) (*ManifestSession, error) {
		return nil, generationErr
	}
	result, err := VerifySpec(t, verifySpecTestImplementation, testManifestID)
	if result != Unsupported || !errors.Is(err, ErrUnsupported) || !errors.Is(err, generationErr) {
		t.Fatalf("result/error = %q/%v, want Unsupported wrapping both sentinels", result, err)
	}
}

func TestVerifySpecSyntheticDomainBlocker(t *testing.T) {
	var (
		result       VerificationResult
		err          error
		backendCalls int
		closeCalls   *int
		session      *ManifestSession
	)
	t.Run("domain blocker", func(t *testing.T) {
		verifySpecPreserveHooks(t)
		t.Setenv("GOTT_MICROPI_DIR", t.TempDir())
		resolveFunctionForVerification = func(any) (*ResolvedFunction, error) {
			return &ResolvedFunction{}, nil
		}
		generateManifestForVerification = func(_ context.Context, opts ManifestOptions) (*ManifestSession, error) {
			session, _, closeCalls = verifySpecTestSession(t, opts.TempDir, false)
			return session, nil
		}
		verifySpecBackend = specVerificationBackendFunc(func(specVerificationRequest) (VerificationResult, error) {
			backendCalls++
			return StructuralOnly, nil
		})
		result, err = VerifySpec(t, verifySpecTestImplementation, testManifestID)
	})
	if result != Unsupported || !errors.Is(err, ErrUnsupported) {
		t.Fatalf("result/error = %q/%v, want Unsupported wrapping ErrUnsupported", result, err)
	}
	if !strings.Contains(err.Error(), "missing semantic domain") {
		t.Fatalf("error = %v, want the existing missing-domain blocker", err)
	}
	if backendCalls != 0 {
		t.Fatalf("backend called %d times despite missing domains", backendCalls)
	}
	if closeCalls == nil || *closeCalls != 1 || session == nil {
		t.Fatalf("session cleanup was not registered exactly once: %v", closeCalls)
	}
}

func TestVerifySpecSyntheticSelectionErrorWrapsUnsupported(t *testing.T) {
	var (
		result       VerificationResult
		err          error
		backendCalls int
		closeCalls   *int
	)
	t.Run("missing spec", func(t *testing.T) {
		verifySpecPreserveHooks(t)
		t.Setenv("GOTT_MICROPI_DIR", t.TempDir())
		resolveFunctionForVerification = func(any) (*ResolvedFunction, error) {
			return &ResolvedFunction{}, nil
		}
		generateManifestForVerification = func(_ context.Context, opts ManifestOptions) (*ManifestSession, error) {
			session, _, calls := verifySpecTestSession(t, opts.TempDir, true)
			closeCalls = calls
			return session, nil
		}
		verifySpecBackend = specVerificationBackendFunc(func(specVerificationRequest) (VerificationResult, error) {
			backendCalls++
			return StructuralOnly, nil
		})
		result, err = VerifySpec(t, verifySpecTestImplementation, "VERIFY-SPEC-MISSING")
	})
	if result != Unsupported || !errors.Is(err, ErrUnsupported) || !strings.Contains(err.Error(), "not present") {
		t.Fatalf("result/error = %q/%v, want Unsupported wrapping selection error", result, err)
	}
	if backendCalls != 0 || closeCalls == nil || *closeCalls != 1 {
		t.Fatalf("backend calls/cleanup = %d/%v, want 0/1", backendCalls, closeCalls)
	}
}

func TestVerifySpecSyntheticBackendErrorFailsClosed(t *testing.T) {
	verifySpecPreserveHooks(t)
	t.Setenv("GOTT_MICROPI_DIR", t.TempDir())
	resolveFunctionForVerification = func(any) (*ResolvedFunction, error) {
		return &ResolvedFunction{}, nil
	}
	generateManifestForVerification = func(_ context.Context, opts ManifestOptions) (*ManifestSession, error) {
		session, _, _ := verifySpecTestSession(t, opts.TempDir, true)
		return session, nil
	}
	backendErr := errors.New("injected backend failure")
	verifySpecBackend = specVerificationBackendFunc(func(specVerificationRequest) (VerificationResult, error) {
		return LeanImplementationLevel, backendErr
	})
	result, err := VerifySpec(t, verifySpecTestImplementation, testManifestID)
	if result != Unsupported || !errors.Is(err, ErrUnsupported) || !errors.Is(err, backendErr) {
		t.Fatalf("result/error = %q/%v, want Unsupported wrapping both sentinels", result, err)
	}
}

func TestVerifySpecSyntheticGenerationErrorCleansReturnedSession(t *testing.T) {
	var (
		result        VerificationResult
		err           error
		closeCalls    *int
		generationErr = errors.New("injected generation failure with session")
	)
	t.Run("generation error with session", func(t *testing.T) {
		verifySpecPreserveHooks(t)
		t.Setenv("GOTT_MICROPI_DIR", t.TempDir())
		resolveFunctionForVerification = func(any) (*ResolvedFunction, error) {
			return &ResolvedFunction{}, nil
		}
		generateManifestForVerification = func(_ context.Context, opts ManifestOptions) (*ManifestSession, error) {
			session, _, calls := verifySpecTestSession(t, opts.TempDir, true)
			closeCalls = calls
			return session, generationErr
		}
		result, err = VerifySpec(t, verifySpecTestImplementation, testManifestID)
	})
	if result != Unsupported || !errors.Is(err, ErrUnsupported) || !errors.Is(err, generationErr) {
		t.Fatalf("result/error = %q/%v, want Unsupported wrapping generation failure", result, err)
	}
	if closeCalls == nil || *closeCalls != 1 {
		t.Fatalf("session cleanup calls = %v, want 1", closeCalls)
	}
}

func TestVerifySpecSyntheticDefaultResolutionFailure(t *testing.T) {
	// Do not override the resolver here: this checks the production default's
	// fail-closed handling of an invalid function value without environment or
	// manifest-generation prerequisites.
	result, err := VerifySpec(t, nil, testManifestID)
	if result != Unsupported || !errors.Is(err, ErrUnsupported) || !errors.Is(err, ErrFunctionResolution) {
		t.Fatalf("result/error = %q/%v, want Unsupported wrapping resolution failure", result, err)
	}
}
