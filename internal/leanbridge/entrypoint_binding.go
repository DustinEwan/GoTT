package leanbridge

import (
	"crypto/sha256"
	_ "embed"
	"encoding/hex"
	"fmt"
	"go/types"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"strconv"

	"github.com/DustinEwan/GoTT/internal/ir"
)

const (
	// GOTTRestartCapReachedSpecID identifies the sole GoTT-owned specification
	// for the fixed RestartCapReached entrypoint binding.
	GOTTRestartCapReachedSpecID = "GOTT-RESTART-CAP-REACHED-001"

	restartCapModulePath                 = "github.com/DustinEwan/GoTT"
	restartCapPackagePath                = restartCapModulePath + "/examples/selfcontained/restartcap"
	restartCapPackageName                = "restartcap"
	restartCapFunctionName               = "RestartCapReached"
	restartCapSourceRepositoryPath       = "examples/selfcontained/restartcap/restartcap.go"
	restartCapImplementationDecl         = "GoTT.RestartCap.Implementation"
	restartCapMaxConstant          int64 = 3
	restartCapSourceSHA256               = "24e96a885c65c4ac41c6bb6e0691ae3e541108a320c8f737a7a1a1a506a81c1f"
	restartCapSpecSHA256                 = "0eea2bf24fbd8c6bb30dbb313ead61fc85a1f3fa337a5676d5735627279b579d"
	restartCapInt64Min             int64 = -1 << 63
	restartCapInt64Max             int64 = 1<<63 - 1
)

// restartCapEmbeddedSpec is the exact reviewed GoTT-owned specification. The
// binding hashes these bytes on every use; it never accepts specification text
// from a caller or other external metadata.
//
//go:embed gottspec/restartcap.lean
var restartCapEmbeddedSpec []byte

// restartCapInt64Domain is the explicit semantic domain for the fixed binding.
// GoType records the source-level Go int type. Width, Signed, Min, and Max
// describe its checked 64-bit representation as a signed Lean Int, not an
// unbounded or unsigned value; the source declaration is not int64.
type restartCapInt64Domain struct {
	GoType   string
	LeanType string
	Width    int
	Signed   bool
	Min      int64
	Max      int64
}

// restartCapEntrypointBinding is the source-identity result shared with the
// later manifest slice. It contains no proof, manifest, generated Lean source,
// or verification result.
type restartCapEntrypointBinding struct {
	SpecID                    string
	Function                  *ResolvedFunction
	SpecBytes                 []byte
	SourcePath                string
	SourceSHA256              [sha256.Size]byte
	SpecSHA256                [sha256.Size]byte
	MaxConstant               int64
	ImplementationDeclaration string
	Int64Domain               restartCapInt64Domain
}

// restartCapBindingOperations is an internal test seam. Production uses the
// fixed resolver, file reader, embedded specification, and strconv.IntSize;
// it is not a caller-extensible registry.
type restartCapBindingOperations struct {
	intSize  int
	resolve  func(any) (*ResolvedFunction, error)
	readFile func(string) ([]byte, error)
	spec     []byte
}

// bindRestartCapEntrypoint binds only the reviewed RestartCapReached function
// and specification. In particular, the width check precedes resolution and
// any possible later export. This function does not execute Lean or call
// VerifySpec.
func bindRestartCapEntrypoint(fn any, specID string) (*restartCapEntrypointBinding, error) {
	return bindRestartCapEntrypointWithOperations(fn, specID, restartCapBindingOperations{
		intSize:  strconv.IntSize,
		resolve:  ResolveFunction,
		readFile: os.ReadFile,
		spec:     restartCapEmbeddedSpec,
	})
}

func bindRestartCapEntrypointWithOperations(fn any, specID string, operations restartCapBindingOperations) (*restartCapEntrypointBinding, error) {
	if operations.intSize != 64 {
		return nil, verificationUnsupportedMessage(
			"fixed RestartCap binding requires strconv.IntSize == 64 before resolution/export; got %d", operations.intSize)
	}
	if specID != GOTTRestartCapReachedSpecID {
		return nil, verificationUnsupportedMessage(
			"fixed RestartCap binding does not recognize spec ID %q", specID)
	}

	// Copy the embedded bytes before returning them so a caller cannot mutate
	// the package's embedded snapshot. Hash the same copied bytes that are
	// returned to the later manifest slice.
	specBytes := append([]byte(nil), operations.spec...)
	if len(specBytes) == 0 {
		return nil, verificationUnsupportedMessage("fixed RestartCap binding specification is empty")
	}
	specDigest := sha256.Sum256(specBytes)
	if restartCapHashHex(specDigest) != restartCapSpecSHA256 {
		return nil, verificationUnsupportedMessage("fixed RestartCap binding specification hash does not match the reviewed bytes")
	}
	if operations.resolve == nil {
		return nil, verificationUnsupportedMessage("fixed RestartCap binding resolver is nil")
	}
	resolved, err := operations.resolve(fn)
	if err != nil {
		return nil, verificationUnsupportedError("fixed RestartCap binding resolve function", err)
	}
	if resolved == nil {
		return nil, verificationUnsupportedMessage("fixed RestartCap binding resolver returned a nil function")
	}

	expectedSourcePath, err := validateRestartCapResolvedFunction(fn, resolved)
	if err != nil {
		return nil, verificationUnsupportedError("fixed RestartCap binding identity/signature", err)
	}
	if restartCapHashHex(resolved.IR.Source.SHA256) != restartCapSourceSHA256 {
		return nil, verificationUnsupportedMessage("fixed RestartCap binding resolved source hash does not match the reviewed source")
	}
	if err := validateRestartCapSuppliedFunctionIdentity(fn, resolved, expectedSourcePath); err != nil {
		return nil, verificationUnsupportedError("fixed RestartCap binding supplied value identity", err)
	}
	if operations.readFile == nil {
		return nil, verificationUnsupportedMessage("fixed RestartCap binding source reader is nil")
	}

	// ResolveFunction has already hashed the source used for extraction. Read
	// the resolved path again so a source change after extraction cannot be
	// silently paired with the old IR hash.
	sourceBytes, err := operations.readFile(resolved.IR.Source.Path)
	if err != nil {
		return nil, verificationUnsupportedError("fixed RestartCap binding re-read resolved source", err)
	}
	sourceDigest := sha256.Sum256(sourceBytes)
	if sourceDigest != resolved.IR.Source.SHA256 {
		return nil, verificationUnsupportedMessage("fixed RestartCap binding re-read source hash differs from the resolved extraction")
	}
	if restartCapHashHex(sourceDigest) != restartCapSourceSHA256 {
		return nil, verificationUnsupportedMessage("fixed RestartCap binding re-read source hash does not match the reviewed source")
	}

	return &restartCapEntrypointBinding{
		SpecID:                    specID,
		Function:                  resolved,
		SpecBytes:                 specBytes,
		SourcePath:                expectedSourcePath,
		SourceSHA256:              sourceDigest,
		SpecSHA256:                specDigest,
		MaxConstant:               restartCapMaxConstant,
		ImplementationDeclaration: restartCapImplementationDecl,
		Int64Domain: restartCapInt64Domain{
			GoType:   "int",
			LeanType: "Int",
			Width:    64,
			Signed:   true,
			Min:      restartCapInt64Min,
			Max:      restartCapInt64Max,
		},
	}, nil
}

func restartCapHashHex(digest [sha256.Size]byte) string {
	return hex.EncodeToString(digest[:])
}

// validateRestartCapResolvedFunction checks both sides of the resolver result:
// the supplied value/SSA identity and the extracted IR identity. The expected
// absolute source path is anchored to this binding file's repository location,
// rather than to a caller-supplied path or upstream metadata.
func validateRestartCapResolvedFunction(value any, resolved *ResolvedFunction) (string, error) {
	if resolved == nil || resolved.IR == nil || resolved.Package == nil || resolved.Function == nil {
		return "", fmt.Errorf("resolved function, IR, package, or SSA function is missing")
	}
	if reflect.TypeOf(value) != reflect.TypeOf((func(int) bool)(nil)) {
		return "", fmt.Errorf("supplied value identity/signature rejection: got type %T, want func(int) bool", value)
	}
	pkg := resolved.Package
	if pkg.PkgPath != restartCapPackagePath || pkg.Name != restartCapPackageName ||
		pkg.Types == nil || pkg.Types.Path() != restartCapPackagePath {
		return "", fmt.Errorf("resolved package identity is %q/%q, want %q", pkg.PkgPath, pkg.Name, restartCapPackagePath)
	}
	if pkg.Module != nil && (!pkg.Module.Main || pkg.Module.Path != restartCapModulePath) {
		return "", fmt.Errorf("resolved package belongs to unexpected module %q", pkg.Module.Path)
	}

	expectedSourcePath, err := restartCapExpectedSourcePath()
	if err != nil {
		return "", err
	}
	expectedPackageDir := filepath.Dir(expectedSourcePath)
	if pkg.Dir == "" {
		return "", fmt.Errorf("resolved package directory is missing")
	}
	if !filepath.IsAbs(pkg.Dir) {
		return "", fmt.Errorf("resolved package directory %q is not absolute", pkg.Dir)
	}
	if filepath.Clean(pkg.Dir) != filepath.Clean(expectedPackageDir) {
		return "", fmt.Errorf("resolved package directory %q does not match fixed package directory %q", pkg.Dir, expectedPackageDir)
	}
	if !packageContainsSource(pkg, expectedSourcePath) {
		return "", fmt.Errorf("fixed source %q is not a source file of the resolved package", expectedSourcePath)
	}

	function := resolved.Function
	if function.Name() != restartCapFunctionName || function.Parent() != nil || function.Synthetic != "" {
		return "", fmt.Errorf("SSA function identity is %q, want package-level %q", function.Name(), restartCapFunctionName)
	}
	object, ok := function.Object().(*types.Func)
	if !ok || object == nil || object.Name() != restartCapFunctionName || object.Pkg() == nil || object.Pkg().Path() != restartCapPackagePath {
		return "", fmt.Errorf("SSA object does not identify %s.%s", restartCapPackagePath, restartCapFunctionName)
	}
	if !isRestartCapGoSignature(function.Signature) || !types.Identical(function.Signature, object.Signature()) {
		return "", fmt.Errorf("SSA signature is %v, want func(int) bool", function.Signature)
	}
	extracted := resolved.IR
	if extracted.PackagePath != restartCapPackagePath || extracted.Name != restartCapFunctionName {
		return "", fmt.Errorf("IR identity is %q/%q, want %q/%q", extracted.PackagePath, extracted.Name, restartCapPackagePath, restartCapFunctionName)
	}
	if !isRestartCapIRSignature(extracted.Signature) {
		return "", fmt.Errorf("IR signature is %+v, want one int parameter and one bool result", extracted.Signature)
	}
	if extracted.Source.Path != expectedSourcePath || extracted.Position.File != expectedSourcePath {
		return "", fmt.Errorf("resolved source path is %q (position %q), want %q", extracted.Source.Path, extracted.Position.File, expectedSourcePath)
	}
	return expectedSourcePath, nil
}

func validateRestartCapSuppliedFunctionIdentity(value any, resolved *ResolvedFunction, expectedSourcePath string) error {
	suppliedIdentity, err := identifyFunction(value)
	if err != nil {
		return fmt.Errorf("supplied value identity rejection: %w", err)
	}
	object, ok := resolved.Function.Object().(*types.Func)
	if !ok || object == nil {
		return fmt.Errorf("supplied value identity cannot be matched to a resolved function object")
	}
	if suppliedIdentity.name != object.FullName() {
		return fmt.Errorf("supplied value identity %q does not match resolved function %q", suppliedIdentity.name, object.FullName())
	}
	if suppliedIdentity.source.Path != expectedSourcePath || suppliedIdentity.source.SHA256 != resolved.IR.Source.SHA256 {
		return fmt.Errorf("supplied value source identity does not match resolved source")
	}
	return nil
}

func isRestartCapGoSignature(signature *types.Signature) bool {
	if signature == nil || signature.Recv() != nil || signature.Variadic() ||
		signature.TypeParams() != nil && signature.TypeParams().Len() != 0 {
		return false
	}
	params := signature.Params()
	results := signature.Results()
	return params != nil && params.Len() == 1 &&
		types.Identical(params.At(0).Type(), types.Typ[types.Int]) &&
		results != nil && results.Len() == 1 &&
		types.Identical(results.At(0).Type(), types.Typ[types.Bool])
}

func isRestartCapIRSignature(signature ir.Signature) bool {
	return len(signature.Params) == 1 && signature.Params[0] == ir.TypeInt &&
		len(signature.Results) == 1 && signature.Results[0] == ir.TypeBool
}

func restartCapExpectedSourcePath() (string, error) {
	_, bindingFile, _, ok := runtime.Caller(0)
	if !ok || bindingFile == "" {
		return "", verificationUnsupportedMessage("cannot locate the fixed binding source file")
	}
	return restartCapExpectedSourcePathForBindingFile(bindingFile)
}

// restartCapExpectedSourcePathForBindingFile computes a path without consulting
// the process CWD. runtime.Caller paths produced by -trimpath are relative or
// module-qualified and are deliberately rejected rather than made absolute.
func restartCapExpectedSourcePathForBindingFile(bindingFile string) (string, error) {
	if bindingFile == "" {
		return "", verificationUnsupportedMessage("fixed binding file path is empty")
	}
	if !filepath.IsAbs(bindingFile) {
		return "", verificationUnsupportedMessage(
			"fixed RestartCap binding file path %q is not absolute; trimpath/module-qualified paths are unsupported", bindingFile)
	}
	repositoryRoot := filepath.Clean(filepath.Join(filepath.Dir(bindingFile), "..", ".."))
	expected := filepath.Join(repositoryRoot, filepath.FromSlash(restartCapSourceRepositoryPath))
	if !filepath.IsAbs(expected) || filepath.Clean(expected) != expected {
		return "", verificationUnsupportedMessage("fixed source path %q is not canonical and absolute", expected)
	}
	return expected, nil
}
