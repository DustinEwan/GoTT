package leanbridge

import (
	"bytes"
	"crypto/sha256"
	"errors"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"reflect"
	"strconv"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/selfcontained/restartcap"
	"github.com/DustinEwan/GoTT/internal/ir"
)

func restartCapBindingOperationsForTest() restartCapBindingOperations {
	return restartCapBindingOperations{
		intSize:  64,
		resolve:  ResolveFunction,
		readFile: os.ReadFile,
		spec:     restartCapEmbeddedSpec,
	}
}

func cloneRestartCapResolvedForBindingTest(base *ResolvedFunction) *ResolvedFunction {
	cloned := *base
	extracted := *base.IR
	extracted.Signature.Params = append([]ir.Type(nil), base.IR.Signature.Params...)
	extracted.Signature.Results = append([]ir.Type(nil), base.IR.Signature.Results...)
	cloned.IR = &extracted
	return &cloned
}

func requireRestartCapBindingFailure(t *testing.T, binding *restartCapEntrypointBinding, err error, want string) {
	t.Helper()
	if err == nil {
		t.Fatalf("binding error = nil, want error containing %q", want)
	}
	if binding != nil {
		t.Fatalf("binding = %#v with error %v, want nil on failure", binding, err)
	}
	if !errors.Is(err, ErrUnsupported) {
		t.Fatalf("binding error = %v, want ErrUnsupported", err)
	}
	if want != "" && !strings.Contains(err.Error(), want) {
		t.Fatalf("binding error = %q, want substring %q", err, want)
	}
}

func TestRestartCapEntrypointBindingPositive(t *testing.T) {
	if strconv.IntSize != 64 {
		binding, err := bindRestartCapEntrypoint(restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
		requireRestartCapBindingFailure(t, binding, err, "IntSize")
		return
	}

	// This is the real resolver and the genuine GoTT example, not a synthetic
	// binding fixture. No Lean exporter, runner, manifest, or VerifySpec call is
	// involved in this source-identity check.
	binding, err := bindRestartCapEntrypoint(restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
	if err != nil {
		t.Fatalf("bindRestartCapEntrypoint() error = %v", err)
	}
	if binding == nil || binding.Function == nil || binding.Function.IR == nil {
		t.Fatalf("binding = %#v, want a resolved function and IR", binding)
	}
	resolved := binding.Function
	if binding.SpecID != GOTTRestartCapReachedSpecID {
		t.Errorf("SpecID = %q, want %q", binding.SpecID, GOTTRestartCapReachedSpecID)
	}
	if resolved.Package.PkgPath != restartCapPackagePath || resolved.IR.PackagePath != restartCapPackagePath {
		t.Errorf("package identity = %q and %q, want %q", resolved.Package.PkgPath, resolved.IR.PackagePath, restartCapPackagePath)
	}
	if resolved.Function.Name() != restartCapFunctionName || resolved.IR.Name != restartCapFunctionName {
		t.Errorf("function identity = %q and %q, want %q", resolved.Function.Name(), resolved.IR.Name, restartCapFunctionName)
	}
	if reflect.TypeOf(restartcap.RestartCapReached) != reflect.TypeOf((func(int) bool)(nil)) {
		t.Errorf("implementation type = %v, want func(int) bool", reflect.TypeOf(restartcap.RestartCapReached))
	}
	signature := resolved.Function.Signature
	if signature == nil || signature.Params().Len() != 1 || signature.Results().Len() != 1 ||
		!types.Identical(signature.Params().At(0).Type(), types.Typ[types.Int]) ||
		!types.Identical(signature.Results().At(0).Type(), types.Typ[types.Bool]) {
		t.Errorf("SSA signature = %v, want func(int) bool", signature)
	}
	if len(resolved.IR.Signature.Params) != 1 || resolved.IR.Signature.Params[0] != ir.TypeInt ||
		len(resolved.IR.Signature.Results) != 1 || resolved.IR.Signature.Results[0] != ir.TypeBool {
		t.Errorf("IR signature = %+v, want (int) -> bool", resolved.IR.Signature)
	}

	expectedSource, err := restartCapExpectedSourcePath()
	if err != nil {
		t.Fatalf("expected source path: %v", err)
	}
	if binding.SourcePath != expectedSource || resolved.IR.Source.Path != expectedSource || resolved.IR.Position.File != expectedSource {
		t.Errorf("source paths = binding %q, IR %q, position %q; want %q", binding.SourcePath, resolved.IR.Source.Path, resolved.IR.Position.File, expectedSource)
	}
	sourceBytes, err := os.ReadFile(expectedSource)
	if err != nil {
		t.Fatalf("read reviewed source: %v", err)
	}
	sourceDigest := sha256.Sum256(sourceBytes)
	if got := restartCapHashHex(sourceDigest); got != restartCapSourceSHA256 {
		t.Errorf("reviewed source SHA256 = %s, anchored constant = %s", got, restartCapSourceSHA256)
	}
	if binding.SourceSHA256 != sourceDigest || resolved.IR.Source.SHA256 != sourceDigest {
		t.Errorf("source hashes = binding %x, IR %x, file %x", binding.SourceSHA256, resolved.IR.Source.SHA256, sourceDigest)
	}

	specOnDisk, err := os.ReadFile(filepath.Join("gottspec", "restartcap.lean"))
	if err != nil {
		t.Fatalf("read reviewed specification: %v", err)
	}
	if !bytes.Equal(binding.SpecBytes, specOnDisk) || !bytes.Equal(binding.SpecBytes, restartCapEmbeddedSpec) {
		t.Error("binding specification bytes differ from the checked-in/embedded specification")
	}
	specDigest := sha256.Sum256(specOnDisk)
	if got := restartCapHashHex(specDigest); got != restartCapSpecSHA256 {
		t.Errorf("reviewed specification SHA256 = %s, anchored constant = %s", got, restartCapSpecSHA256)
	}
	if binding.SpecSHA256 != specDigest {
		t.Errorf("specification hash = %x, file hash = %x", binding.SpecSHA256, specDigest)
	}
	if binding.MaxConstant != 3 || binding.ImplementationDeclaration != "GoTT.RestartCap.Implementation" {
		t.Errorf("fixed metadata = max %d, declaration %q", binding.MaxConstant, binding.ImplementationDeclaration)
	}
	domain := binding.Int64Domain
	// GoType is the source-level int; the remaining fields pin its checked
	// 64-bit signed representation and exact bounds.
	if domain.GoType != "int" || domain.LeanType != "Int" || domain.Width != 64 || !domain.Signed ||
		domain.Min != -9223372036854775808 || domain.Max != 9223372036854775807 {
		t.Errorf("Int64 domain = %+v, want source int with checked signed int64/Int bounds", domain)
	}
}

func TestRestartCapEntrypointBindingRejectsTrimpathBindingFile(t *testing.T) {
	tests := []struct {
		name        string
		bindingFile string
	}{
		{name: "relative", bindingFile: "internal/leanbridge/entrypoint_binding.go"},
		{name: "module-qualified", bindingFile: "github.com/DustinEwan/GoTT/internal/leanbridge/entrypoint_binding.go"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			// These are trimpath-style inputs. A CWD-based filepath.Abs fallback
			// would return a path; requiring an empty path and ErrUnsupported
			// proves that no CWD-dependent resolution is accepted.
			path, err := restartCapExpectedSourcePathForBindingFile(test.bindingFile)
			if path != "" {
				t.Errorf("path = %q, want empty on rejection", path)
			}
			if err == nil {
				t.Fatal("error = nil, want non-absolute binding file rejection")
			}
			if !errors.Is(err, ErrUnsupported) {
				t.Errorf("error = %v, want ErrUnsupported", err)
			}
			if !strings.Contains(err.Error(), "not absolute") {
				t.Errorf("error = %q, want non-absolute path stage", err)
			}
		})
	}
}

func TestRestartCapEntrypointBindingAcceptsAbsoluteBindingFile(t *testing.T) {
	bindingFile := filepath.Join(os.TempDir(), "GoTT", "internal", "leanbridge", "entrypoint_binding.go")
	if !filepath.IsAbs(bindingFile) {
		t.Fatalf("test binding file %q is not absolute", bindingFile)
	}
	got, err := restartCapExpectedSourcePathForBindingFile(bindingFile)
	if err != nil {
		t.Fatalf("absolute binding file rejected: %v", err)
	}
	repositoryRoot := filepath.Clean(filepath.Join(filepath.Dir(bindingFile), "..", ".."))
	want := filepath.Join(repositoryRoot, filepath.FromSlash(restartCapSourceRepositoryPath))
	if got != want {
		t.Errorf("path = %q, want %q", got, want)
	}
}

func TestRestartCapEntrypointBindingSupplementaryGoBoundaries(t *testing.T) {
	// These direct Go checks supplement the binding metadata only. They are not
	// a Lean proof and do not establish source-to-Lean equivalence.
	tests := []struct {
		name     string
		restarts int
		want     bool
	}{
		{name: "negative", restarts: -1, want: false},
		{name: "zero", restarts: 0, want: false},
		{name: "below cap", restarts: 2, want: false},
		{name: "at cap", restarts: 3, want: true},
		{name: "above cap", restarts: 4, want: true},
	}
	if strconv.IntSize == 64 {
		minInt64 := int64(-1 << 63)
		maxInt64 := int64(1<<63 - 1)
		tests = append(tests,
			struct {
				name     string
				restarts int
				want     bool
			}{name: "int64 minimum", restarts: int(minInt64), want: false},
			struct {
				name     string
				restarts int
				want     bool
			}{name: "int64 maximum", restarts: int(maxInt64), want: true},
		)
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if got := restartcap.RestartCapReached(test.restarts); got != test.want {
				t.Errorf("RestartCapReached(%d) = %t, want %t", test.restarts, got, test.want)
			}
		})
	}
}

func TestRestartCapEntrypointBindingWidthGate(t *testing.T) {
	for _, width := range []int{32, 0, 128} {
		t.Run(strconv.Itoa(width), func(t *testing.T) {
			resolveCalled := false
			readCalled := false
			operations := restartCapBindingOperationsForTest()
			operations.intSize = width
			// Tampered spec bytes and an invalid value make any incorrect order
			// visible: width must fail before either operation.
			operations.spec = []byte("tampered specification")
			operations.resolve = func(any) (*ResolvedFunction, error) {
				resolveCalled = true
				return nil, errors.New("resolver must not be called")
			}
			operations.readFile = func(string) ([]byte, error) {
				readCalled = true
				return nil, errors.New("reader must not be called")
			}
			binding, err := bindRestartCapEntrypointWithOperations(struct{}{}, GOTTRestartCapReachedSpecID, operations)
			requireRestartCapBindingFailure(t, binding, err, "IntSize")
			if resolveCalled || readCalled {
				t.Fatalf("width %d performed resolution=%t or source read=%t", width, resolveCalled, readCalled)
			}
		})
	}

	t.Run("64 reaches resolver", func(t *testing.T) {
		resolveCalled := false
		sentinel := errors.New("resolver reached")
		operations := restartCapBindingOperationsForTest()
		operations.intSize = 64
		operations.resolve = func(any) (*ResolvedFunction, error) {
			resolveCalled = true
			return nil, sentinel
		}
		binding, err := bindRestartCapEntrypointWithOperations(struct{}{}, GOTTRestartCapReachedSpecID, operations)
		requireRestartCapBindingFailure(t, binding, err, "resolve function")
		if !resolveCalled || !errors.Is(err, sentinel) {
			t.Fatalf("64-bit gate resolveCalled=%t, error=%v; want resolver sentinel", resolveCalled, err)
		}
	})
}

func TestRestartCapEntrypointBindingRejectsIdentityAndSignature(t *testing.T) {
	base, err := ResolveFunction(restartcap.RestartCapReached)
	if err != nil {
		t.Fatalf("ResolveFunction() error = %v", err)
	}
	sourceBytes, err := os.ReadFile(base.IR.Source.Path)
	if err != nil {
		t.Fatalf("read source: %v", err)
	}

	tests := []struct {
		name   string
		mutate func(*ResolvedFunction)
		want   string
	}{
		{
			name: "wrong function",
			mutate: func(resolved *ResolvedFunction) {
				resolved.IR.Name = "NotRestartCapReached"
			},
			want: "IR identity",
		},
		{
			name: "wrong package",
			mutate: func(resolved *ResolvedFunction) {
				resolved.IR.PackagePath = "example/wrong"
			},
			want: "IR identity",
		},
		{
			name: "wrong IR signature",
			mutate: func(resolved *ResolvedFunction) {
				resolved.IR.Signature.Params[0] = ir.TypeBool
			},
			want: "IR signature",
		},
		{
			name: "wrong SSA signature",
			mutate: func(resolved *ResolvedFunction) {
				wrongSSA := *resolved.Function
				wrongSSA.Signature = types.NewSignatureType(
					nil, nil, nil,
					types.NewTuple(types.NewVar(token.NoPos, nil, "restarts", types.Typ[types.Bool])),
					types.NewTuple(types.NewVar(token.NoPos, nil, "", types.Typ[types.Bool])), false,
				)
				resolved.Function = &wrongSSA
			},
			want: "SSA signature",
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			resolved := cloneRestartCapResolvedForBindingTest(base)
			test.mutate(resolved)
			operations := restartCapBindingOperationsForTest()
			operations.resolve = func(any) (*ResolvedFunction, error) { return resolved, nil }
			operations.readFile = func(string) ([]byte, error) { return sourceBytes, nil }
			binding, err := bindRestartCapEntrypointWithOperations(restartcap.RestartCapReached, GOTTRestartCapReachedSpecID, operations)
			requireRestartCapBindingFailure(t, binding, err, test.want)
		})
	}

	t.Run("wrong supplied function value", func(t *testing.T) {
		wrong := func(int) bool { return false }
		resolverCalled := false
		readCalled := false
		operations := restartCapBindingOperationsForTest()
		operations.resolve = func(any) (*ResolvedFunction, error) {
			resolverCalled = true
			return base, nil
		}
		operations.readFile = func(string) ([]byte, error) {
			readCalled = true
			return sourceBytes, nil
		}
		binding, err := bindRestartCapEntrypointWithOperations(wrong, GOTTRestartCapReachedSpecID, operations)
		requireRestartCapBindingFailure(t, binding, err, "supplied value identity")
		if !resolverCalled {
			t.Fatal("injected resolver was not called for the wrong supplied function")
		}
		if readCalled {
			t.Fatal("source was re-read before the supplied-value identity rejection")
		}
	})
	t.Run("wrong supplied signature", func(t *testing.T) {
		operations := restartCapBindingOperationsForTest()
		operations.resolve = func(any) (*ResolvedFunction, error) {
			return cloneRestartCapResolvedForBindingTest(base), nil
		}
		operations.readFile = func(string) ([]byte, error) { return sourceBytes, nil }
		binding, err := bindRestartCapEntrypointWithOperations(func(string) bool { return false }, GOTTRestartCapReachedSpecID, operations)
		requireRestartCapBindingFailure(t, binding, err, "supplied value")
	})
}

func TestRestartCapEntrypointBindingRejectsSourceStaleness(t *testing.T) {
	base, err := ResolveFunction(restartcap.RestartCapReached)
	if err != nil {
		t.Fatalf("ResolveFunction() error = %v", err)
	}
	sourceBytes, err := os.ReadFile(base.IR.Source.Path)
	if err != nil {
		t.Fatalf("read source: %v", err)
	}

	t.Run("resolved source hash", func(t *testing.T) {
		resolved := cloneRestartCapResolvedForBindingTest(base)
		resolved.IR.Source.SHA256 = sha256.Sum256([]byte("stale extraction"))
		operations := restartCapBindingOperationsForTest()
		operations.resolve = func(any) (*ResolvedFunction, error) { return resolved, nil }
		operations.readFile = func(string) ([]byte, error) { return sourceBytes, nil }
		binding, err := bindRestartCapEntrypointWithOperations(restartcap.RestartCapReached, GOTTRestartCapReachedSpecID, operations)
		requireRestartCapBindingFailure(t, binding, err, "resolved source hash")
	})
	t.Run("re-read source hash", func(t *testing.T) {
		resolved := cloneRestartCapResolvedForBindingTest(base)
		operations := restartCapBindingOperationsForTest()
		operations.resolve = func(any) (*ResolvedFunction, error) { return resolved, nil }
		operations.readFile = func(string) ([]byte, error) {
			return []byte("source changed after extraction"), nil
		}
		binding, err := bindRestartCapEntrypointWithOperations(restartcap.RestartCapReached, GOTTRestartCapReachedSpecID, operations)
		requireRestartCapBindingFailure(t, binding, err, "re-read source hash")
	})
	t.Run("source path", func(t *testing.T) {
		resolved := cloneRestartCapResolvedForBindingTest(base)
		resolved.IR.Source.Path = filepath.Join(filepath.Dir(base.IR.Source.Path), "stale.go")
		operations := restartCapBindingOperationsForTest()
		operations.resolve = func(any) (*ResolvedFunction, error) { return resolved, nil }
		operations.readFile = func(string) ([]byte, error) { return sourceBytes, nil }
		binding, err := bindRestartCapEntrypointWithOperations(restartcap.RestartCapReached, GOTTRestartCapReachedSpecID, operations)
		requireRestartCapBindingFailure(t, binding, err, "source path")
	})
}

func TestRestartCapEntrypointBindingRejectsSpecTamperAndUnknownID(t *testing.T) {
	t.Run("specification hash tamper", func(t *testing.T) {
		resolveCalled := false
		operations := restartCapBindingOperationsForTest()
		operations.spec = append([]byte(nil), restartCapEmbeddedSpec...)
		operations.spec[len(operations.spec)-1] ^= 1
		operations.resolve = func(any) (*ResolvedFunction, error) {
			resolveCalled = true
			return nil, errors.New("resolver must not be called for tampered spec")
		}
		binding, err := bindRestartCapEntrypointWithOperations(restartcap.RestartCapReached, GOTTRestartCapReachedSpecID, operations)
		requireRestartCapBindingFailure(t, binding, err, "specification hash")
		if resolveCalled {
			t.Fatal("resolution occurred before the tampered specification was rejected")
		}
	})
	t.Run("unknown spec ID", func(t *testing.T) {
		resolveCalled := false
		operations := restartCapBindingOperationsForTest()
		operations.resolve = func(any) (*ResolvedFunction, error) {
			resolveCalled = true
			return nil, errors.New("resolver must not be called for unknown spec")
		}
		binding, err := bindRestartCapEntrypointWithOperations(restartcap.RestartCapReached, "GOTT-UNKNOWN-SPEC", operations)
		requireRestartCapBindingFailure(t, binding, err, "does not recognize spec ID")
		if resolveCalled {
			t.Fatal("resolution occurred before the unknown specification ID was rejected")
		}
	})
}
