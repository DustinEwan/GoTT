package leanbridge

import (
	"context"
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

// restartCapGoTTRequest is the private, internally constructed GoTT request.
// It is deliberately separate from the legacy synthetic request fields below:
// production VerifySpec supplies only the fixed B1 binding and E1 session, never
// caller-provided specification or proof bytes.
type restartCapGoTTRequest struct {
	binding *restartCapEntrypointBinding
	session *restartCapManifestSession
}

// specVerificationRequest contains the legacy synthetic mechanics fields and
// the private GoTT request used by the production backend. The legacy fields
// remain for parser/integrity tests; a request without goTT is not a production
// verification request.
type specVerificationRequest struct {
	Function       *ResolvedFunction
	Item           ManifestItem
	ManifestBytes  []byte
	ManifestSHA256 [sha256.Size]byte
	goTT           *restartCapGoTTRequest
}

// specVerificationBackend is the internal backend installation point. The
// context is supplied by VerifySpec from t.Context; implementations must
// establish a result from the request and must not accept caller proof data.
type specVerificationBackend interface {
	Verify(context.Context, specVerificationRequest) (VerificationResult, error)
}

// specVerificationBackendFunc adapts a function for the internal backend hook.
type specVerificationBackendFunc func(context.Context, specVerificationRequest) (VerificationResult, error)

func (f specVerificationBackendFunc) Verify(ctx context.Context, request specVerificationRequest) (VerificationResult, error) {
	if f == nil {
		return Unsupported, errors.New("verification backend is nil")
	}
	return f(ctx, request)
}

// These hooks default to the production operations. Tests in this package may
// replace the backend with restoration; no parallel test may mutate it.
var (
	verifySpecBackend specVerificationBackend = specVerificationBackendFunc(
		func(context.Context, specVerificationRequest) (VerificationResult, error) {
			return Unsupported, errors.New("no verification backend installed")
		},
	)
)

// VerifySpec binds one Go function value to the fixed GoTT-owned RestartCap
// specification, generates its ephemeral E1 session, and passes that private
// request to the internal backend. It does not accept or manufacture a
// TranslationProof. Every failure is fail-closed and wraps ErrUnsupported.
func VerifySpec(t *testing.T, fn any, specID string) (result VerificationResult, retErr error) {
	result = Unsupported
	if t == nil {
		return Unsupported, verificationUnsupportedMessage("testing.T is nil")
	}
	if specID != GOTTRestartCapReachedSpecID {
		return Unsupported, verificationUnsupportedMessage("verification does not recognize spec ID %q", specID)
	}

	// The fixed binding performs the real resolution, width, source, and embedded
	// specification checks. There is no legacy resolver or manifest fallback.
	binding, err := bindRestartCapEntrypoint(fn, specID)
	if err != nil {
		return Unsupported, verificationUnsupportedError("bind fixed RestartCap entrypoint", err)
	}
	if binding == nil {
		return Unsupported, verificationUnsupportedMessage("fixed RestartCap binding returned nil")
	}

	// Validate the system temporary parent before creating anything. MkdirTemp
	// then creates a private, absolute parent beneath that canonical directory.
	baseParent, err := manifestCanonicalTempParent(os.TempDir())
	if err != nil {
		return Unsupported, verificationUnsupportedError("validate system temporary parent", err)
	}

	var (
		session      *restartCapManifestSession
		cleanupPaths []string
	)
	// Named returns make cleanup part of the result: a close/remove failure must
	// turn even a LeanImplementationLevel backend success into Unsupported.
	defer func() {
		if retErr != nil {
			result = Unsupported
		}
		if session != nil {
			if closeErr := session.Close(); closeErr != nil {
				result = Unsupported
				retErr = verificationUnsupportedError("close ephemeral RestartCap session", errors.Join(retErr, closeErr))
			}
		}
		for _, path := range cleanupPaths {
			if path == "" {
				continue
			}
			if removeErr := os.RemoveAll(path); removeErr != nil {
				result = Unsupported
				retErr = verificationUnsupportedError("remove ephemeral RestartCap temp parent "+fmt.Sprintf("%q", path), errors.Join(retErr, removeErr))
			}
		}
		if retErr != nil {
			result = Unsupported
		}
	}()

	tempParent, mkdirErr := os.MkdirTemp(baseParent, "gott-verify-spec-")
	if tempParent != "" {
		cleanupPaths = append(cleanupPaths, tempParent)
	}
	if mkdirErr != nil {
		return Unsupported, verificationUnsupportedError("create ephemeral RestartCap temp parent", mkdirErr)
	}
	if !filepath.IsAbs(tempParent) {
		return Unsupported, verificationUnsupportedMessage("ephemeral RestartCap temp parent %q is not absolute", tempParent)
	}
	canonicalParent, err := manifestCanonicalTempParent(tempParent)
	if err != nil {
		return Unsupported, verificationUnsupportedError("validate ephemeral RestartCap temp parent", err)
	}
	if canonicalParent != tempParent {
		// Normally MkdirTemp beneath an already canonical parent returns the same
		// path. Retain both paths if a platform resolves an alias instead.
		cleanupPaths = append(cleanupPaths, canonicalParent)
		tempParent = canonicalParent
	}

	session, err = newRestartCapManifestSession(binding, tempParent)
	if err != nil {
		return Unsupported, verificationUnsupportedError("generate ephemeral RestartCap E1 session", err)
	}
	if session == nil {
		return Unsupported, verificationUnsupportedMessage("generate ephemeral RestartCap E1 session returned a nil session")
	}

	backend := verifySpecBackend
	if backend == nil {
		return Unsupported, verificationUnsupportedMessage("verification backend is nil")
	}
	request := specVerificationRequest{
		Function: binding.Function,
		goTT: &restartCapGoTTRequest{
			binding: binding,
			session: session,
		},
	}
	result, err = backend.Verify(t.Context(), request)
	if err != nil {
		return Unsupported, verificationUnsupportedError("backend verification", err)
	}
	// No weaker result, unsupported result, or unknown string is a public
	// success, even when the backend accidentally returns a nil error.
	switch result {
	case LeanImplementationLevel:
		return LeanImplementationLevel, nil
	case StructuralOnly, Differential, ModelLevel, Unsupported:
		return Unsupported, verificationUnsupportedMessage("backend returned %q; only Lean implementation-level verification is supported", result)
	default:
		return Unsupported, verificationUnsupportedMessage("backend returned invalid verification result %q; only Lean implementation-level verification is supported", result)
	}
}

// appSpecVerificationBackend is a restoration-based test seam for the
// generalized artifact entrypoint. Production uses U3's VerifyAppSpecWithBinding;
// it is not an alternate verification path or fallback.
var appSpecVerificationBackend = VerifyAppSpecWithBinding

// VerifySpecWithBinding is the facade hook for app-owned specifications. The
// generalized artifact entrypoint owns binding, manifest, runner, and evidence
// handling; the legacy fixed RestartCapReached VerifySpec path is unchanged.
func VerifySpecWithBinding(t *testing.T, fn any, binding SpecBinding) (VerificationResult, appEntrypointEvidence, error) {
	if t == nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedMessage("testing.T is nil")
	}
	if appSpecVerificationBackend == nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedMessage("app specification backend is nil")
	}
	result, evidence, err := appSpecVerificationBackend(t.Context(), fn, binding)
	if err != nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedError("app specification backend", err)
	}
	if result != LeanImplementationLevel {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedMessage("app backend returned %q; only Lean implementation-level verification is supported", result)
	}
	// A backend is not trusted to authenticate its own evidence. Rebind the
	// actual function/binding and independently validate every artifact, hash,
	// audit report, axiom boundary, and pinned executable before success.
	if err := ValidateAppEntrypointEvidence(fn, binding, evidence); err != nil {
		return Unsupported, appEntrypointEvidence{}, verificationUnsupportedError("authenticate app backend evidence", err)
	}
	return LeanImplementationLevel, evidence, nil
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
