package leanbridge

import (
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"testing"
)

// ErrUnsupported identifies every VerifySpec failure. In particular, a
// structural manifest, a resolver result, or a backend error must never be
// presented as a successful implementation-level verification.
var ErrUnsupported = errors.New("leanbridge: verification unsupported")

// VerificationResult is the strongest result established by a backend. The
// string values are part of the test-site API and must not be paraphrased.
type VerificationResult string

const (
	Unsupported             VerificationResult = "Unsupported"
	StructuralOnly          VerificationResult = "Structural only"
	Differential            VerificationResult = "Differential"
	ModelLevel              VerificationResult = "Model-level"
	LeanImplementationLevel VerificationResult = "Lean implementation-level"
)

// specVerificationRequest contains only data derived by VerifySpec from the
// resolved Go function and the authenticated ephemeral manifest. It deliberately
// has no caller-supplied proof, specification text, or expected outcome.
type specVerificationRequest struct {
	Function       *ResolvedFunction
	Item           ManifestItem
	ManifestBytes  []byte
	ManifestSHA256 [sha256.Size]byte
}

// specVerificationBackend is the internal T5 installation point. Implementations
// must establish a result from the request; VerifySpec performs no proof
// generation or acceptance itself.
type specVerificationBackend interface {
	Verify(specVerificationRequest) (VerificationResult, error)
}

// specVerificationBackendFunc adapts a function for the internal backend hook.
type specVerificationBackendFunc func(specVerificationRequest) (VerificationResult, error)

func (f specVerificationBackendFunc) Verify(request specVerificationRequest) (VerificationResult, error) {
	if f == nil {
		return Unsupported, errors.New("verification backend is nil")
	}
	return f(request)
}

// These hooks default to the production operations. Tests in this package may
// replace them with restoration; no parallel test may mutate them.
var (
	resolveFunctionForVerification                          = ResolveFunction
	generateManifestForVerification                         = GenerateManifest
	verifySpecBackend               specVerificationBackend = specVerificationBackendFunc(
		func(specVerificationRequest) (VerificationResult, error) {
			return Unsupported, errors.New("no verification backend installed")
		},
	)
)

// VerifySpec binds one Go function value to one authoritative manifest item and
// passes the resulting ephemeral evidence to the internal backend. It does not
// accept or manufacture a TranslationProof. Every failure is fail-closed and
// wraps ErrUnsupported.
func VerifySpec(t *testing.T, fn any, specID string) (VerificationResult, error) {
	if t == nil {
		return Unsupported, verificationUnsupportedMessage("testing.T is nil")
	}

	if resolveFunctionForVerification == nil {
		return Unsupported, verificationUnsupportedMessage("resolve function hook is nil")
	}
	resolved, err := resolveFunctionForVerification(fn)
	if err != nil {
		return Unsupported, verificationUnsupportedError("resolve function", err)
	}
	if resolved == nil {
		return Unsupported, verificationUnsupportedMessage("resolve function returned a nil function")
	}

	// TempDir is per test, never a shared or caller-selected directory. Validate
	// and canonicalize it with the same primitive used by manifest generation.
	tempDir := t.TempDir()
	if !filepath.IsAbs(tempDir) {
		return Unsupported, verificationUnsupportedMessage("test temporary directory %q is not absolute", tempDir)
	}
	tempDir, err = manifestCanonicalTempParent(tempDir)
	if err != nil {
		return Unsupported, verificationUnsupportedError("validate test temporary directory", err)
	}

	// There is intentionally no fallback to a repository-relative or otherwise
	// unpinned microPi checkout.
	microPiDir := os.Getenv("GOTT_MICROPI_DIR")
	if microPiDir == "" {
		return Unsupported, verificationUnsupportedMessage("GOTT_MICROPI_DIR is empty; a pinned microPi checkout is required")
	}
	if generateManifestForVerification == nil {
		return Unsupported, verificationUnsupportedMessage("generate ephemeral manifest hook is nil")
	}
	session, err := generateManifestForVerification(t.Context(), ManifestOptions{
		MicroPiDir: microPiDir,
		TempDir:    tempDir,
	})
	if session != nil {
		// Register cleanup before examining err so even a generator that returns
		// both a session and an error cannot leak its ephemeral directory.
		t.Cleanup(func() {
			if err := session.Close(); err != nil {
				t.Errorf("%v", verificationUnsupportedError("close ephemeral manifest session", err))
			}
		})
	}
	if err != nil {
		return Unsupported, verificationUnsupportedError("generate ephemeral manifest", err)
	}
	if session == nil {
		return Unsupported, verificationUnsupportedMessage("generate ephemeral manifest returned a nil session")
	}

	// Manifest is the verification-gated view. StructuralManifest must not be
	// used here: it intentionally does not require authenticated domains.
	manifest, err := session.Manifest()
	if err != nil {
		return Unsupported, verificationUnsupportedError("load verification-gated manifest", err)
	}
	if manifest == nil {
		return Unsupported, verificationUnsupportedMessage("verification-gated manifest is nil")
	}
	item, err := manifest.Item(specID)
	if err != nil {
		return Unsupported, verificationUnsupportedError("select authoritative spec item", err)
	}
	// Keep this explicit check at the orchestration boundary as defense in depth;
	// session.Manifest has already performed the existing live-domain validation.
	if item.Domain == "" || item.DomainHash == "" {
		return Unsupported, verificationUnsupportedMessage("spec %q lacks authenticated semantic domain metadata", specID)
	}

	manifestBytes, err := session.Bytes()
	if err != nil {
		return Unsupported, verificationUnsupportedError("read ephemeral manifest bytes", err)
	}
	request := specVerificationRequest{
		Function:       resolved,
		Item:           item,
		ManifestBytes:  manifestBytes,
		ManifestSHA256: sha256.Sum256(manifestBytes),
	}
	backend := verifySpecBackend
	if backend == nil {
		return Unsupported, verificationUnsupportedMessage("verification backend is nil")
	}
	result, err := backend.Verify(request)
	if err != nil {
		return Unsupported, verificationUnsupportedError("backend verification", err)
	}
	switch result {
	case StructuralOnly, Differential, ModelLevel, LeanImplementationLevel:
		return result, nil
	case Unsupported:
		return Unsupported, verificationUnsupportedMessage("backend returned Unsupported without an error")
	default:
		return Unsupported, verificationUnsupportedMessage("backend returned invalid verification result %q", result)
	}
}

func verificationUnsupportedError(stage string, err error) error {
	if err == nil {
		return verificationUnsupportedMessage("%s", stage)
	}
	// Multiple %w verbs preserve both the public fail-closed sentinel and the
	// underlying resolution/generation/selection/domain/backend cause.
	return fmt.Errorf("%w: %s: %w", ErrUnsupported, stage, err)
}

func verificationUnsupportedMessage(format string, args ...any) error {
	return fmt.Errorf("%w: %s", ErrUnsupported, fmt.Sprintf(format, args...))
}
