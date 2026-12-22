package leanbridge

import (
	"bytes"
	"crypto/sha256"
	"errors"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/micropi/restartcap"
	"github.com/DustinEwan/GoTT/internal/ir"
	"github.com/DustinEwan/GoTT/internal/leanbridge/leanexport"
)

func restartCapManifestTestBinding(t *testing.T) *restartCapEntrypointBinding {
	t.Helper()
	binding, err := bindRestartCapEntrypoint(restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
	if err != nil {
		t.Fatalf("bindRestartCapEntrypoint() error = %v", err)
	}
	return binding
}

// cloneRestartCapManifestBinding deep-copies the IR graph while retaining the
// read-only package and SSA identities from the real B1 resolution.
func cloneRestartCapManifestBinding(base *restartCapEntrypointBinding) *restartCapEntrypointBinding {
	if base == nil {
		return nil
	}
	out := *base
	out.SpecBytes = append([]byte(nil), base.SpecBytes...)
	resolved := *base.Function
	resolved.IR = cloneRestartCapManifestIR(base.Function.IR)
	out.Function = &resolved
	return &out
}

func cloneRestartCapManifestIR(function *ir.Function) *ir.Function {
	if function == nil {
		return nil
	}
	out := *function
	out.Values = nil
	out.Blocks = nil
	out.Signature.Params = append([]ir.Type(nil), function.Signature.Params...)
	out.Signature.Results = append([]ir.Type(nil), function.Signature.Results...)
	values := make(map[*ir.Value]*ir.Value, len(function.Values))
	for _, value := range function.Values {
		if value == nil {
			out.Values = append(out.Values, nil)
			continue
		}
		cloned := *value
		if value.Constant != nil {
			constant := *value.Constant
			cloned.Constant = &constant
		}
		values[value] = &cloned
		out.Values = append(out.Values, &cloned)
	}
	blocks := make(map[*ir.Block]*ir.Block, len(function.Blocks))
	for _, block := range function.Blocks {
		if block == nil {
			out.Blocks = append(out.Blocks, nil)
			continue
		}
		cloned := *block
		cloned.Successors = nil
		cloned.Instructions = nil
		blocks[block] = &cloned
		out.Blocks = append(out.Blocks, &cloned)
	}
	for original, cloned := range blocks {
		for _, successor := range original.Successors {
			cloned.Successors = append(cloned.Successors, blocks[successor])
		}
		for _, instruction := range original.Instructions {
			if instruction == nil {
				cloned.Instructions = append(cloned.Instructions, nil)
				continue
			}
			clonedInstruction := *instruction
			clonedInstruction.Operands = nil
			if instruction.Result != nil {
				clonedInstruction.Result = values[instruction.Result]
			}
			for _, operand := range instruction.Operands {
				clonedInstruction.Operands = append(clonedInstruction.Operands, values[operand])
			}
			if instruction.Phi != nil {
				phi := *instruction.Phi
				phi.Inputs = nil
				if instruction.Phi.Result != nil {
					phi.Result = values[instruction.Phi.Result]
				}
				for _, input := range instruction.Phi.Inputs {
					clonedInput := input
					if input.Value != nil {
						clonedInput.Value = values[input.Value]
					}
					if input.Block != nil {
						clonedInput.Block = blocks[input.Block]
					}
					phi.Inputs = append(phi.Inputs, clonedInput)
				}
				clonedInstruction.Phi = &phi
			}
			cloned.Instructions = append(cloned.Instructions, &clonedInstruction)
		}
	}
	if function.Entry != nil {
		out.Entry = blocks[function.Entry]
	}
	return &out
}

func requireRestartCapManifestFailure(t *testing.T, session *restartCapManifestSession, err error, want string, cause error) {
	t.Helper()
	if err == nil {
		t.Fatal("manifest generation error = nil, want failure")
	}
	if session != nil {
		t.Fatalf("manifest session = %#v on ordinary generation failure, want nil", session)
	}
	if !errors.Is(err, ErrUnsupported) {
		t.Fatalf("manifest error = %v, want ErrUnsupported", err)
	}
	if want != "" && !strings.Contains(err.Error(), want) {
		t.Fatalf("manifest error = %q, want substring %q", err, want)
	}
	if cause != nil && !errors.Is(err, cause) {
		t.Fatalf("manifest error = %v, want cause %v", err, cause)
	}
}

func restartCapManifestSessionForTest(t *testing.T, binding *restartCapEntrypointBinding, parent string, operations restartCapManifestOperations) *restartCapManifestSession {
	t.Helper()
	session, err := newRestartCapManifestSessionWithOperations(binding, parent, operations)
	if err != nil {
		t.Fatalf("newRestartCapManifestSessionWithOperations() error = %v", err)
	}
	if session == nil {
		t.Fatal("newRestartCapManifestSessionWithOperations() returned a nil session")
	}
	t.Cleanup(func() {
		if err := session.Close(); err != nil {
			t.Errorf("session cleanup: %v", err)
		}
	})
	return session
}

func TestRestartCapManifestPositiveSession(t *testing.T) {
	binding := restartCapManifestTestBinding(t)
	parent := t.TempDir()
	session := restartCapManifestSessionForTest(t, binding, parent, restartCapManifestOperationsForGeneration())

	dirInfo, err := os.Stat(session.dir)
	if err != nil {
		t.Fatalf("stat session directory: %v", err)
	}
	if !dirInfo.IsDir() || dirInfo.Mode().Perm() != 0o700 {
		t.Errorf("session directory mode = %v, want directory 0700", dirInfo.Mode())
	}
	manifestBytes, err := os.ReadFile(filepath.Join(session.dir, restartCapManifestFilename))
	if err != nil {
		t.Fatalf("read manifest: %v", err)
	}
	sessionBytes, err := session.Bytes()
	if err != nil {
		t.Fatalf("session.Bytes() error = %v", err)
	}
	if !bytes.Equal(manifestBytes, sessionBytes) {
		t.Error("session.Bytes() differs from Manifest.json")
	}
	manifest, err := session.Manifest()
	if err != nil {
		t.Fatalf("session.Manifest() error = %v", err)
	}
	if manifest.Schema != restartCapManifestSchema || manifest.Version != restartCapManifestVersion ||
		manifest.SpecID != GOTTRestartCapReachedSpecID || manifest.SpecificationDeclaration != restartCapSpecificationDecl {
		t.Errorf("manifest identity = schema %q version %d spec %q/%q", manifest.Schema, manifest.Version, manifest.SpecID, manifest.SpecificationDeclaration)
	}
	if manifest.Function.ID != binding.Function.IR.ID || manifest.Function.PackagePath != restartCapPackagePath ||
		manifest.Function.PackageName != restartCapPackageName || manifest.Function.Name != restartCapFunctionName {
		t.Errorf("manifest function identity = %+v", manifest.Function)
	}
	if len(manifest.Function.Signature.Params) != 1 || manifest.Function.Signature.Params[0] != ir.TypeInt.String() ||
		len(manifest.Function.Signature.Results) != 1 || manifest.Function.Signature.Results[0] != ir.TypeBool.String() {
		t.Errorf("manifest signature = %+v", manifest.Function.Signature)
	}
	if manifest.Source.Path != restartCapSourceRepositoryPath || filepath.IsAbs(manifest.Source.Path) {
		t.Errorf("manifest source path = %q, want normalized repository path", manifest.Source.Path)
	}

	sourceBytes, err := os.ReadFile(binding.SourcePath)
	if err != nil {
		t.Fatalf("read source: %v", err)
	}
	implementation, err := leanexport.ExportSigned64Geq(binding.Function.IR, binding.ImplementationDeclaration)
	if err != nil {
		t.Fatalf("ExportSigned64Geq() error = %v", err)
	}
	canonical, err := restartCapCanonicalSupportedIRJSON(binding.Function.IR)
	if err != nil {
		t.Fatalf("canonical IR error = %v", err)
	}
	expectedHashes := map[string]string{
		"source":         restartCapHashHex(sha256.Sum256(sourceBytes)),
		"canonical_ir":   restartCapHashHex(sha256.Sum256(canonical)),
		"implementation": restartCapHashHex(sha256.Sum256(implementation)),
		"specification":  restartCapHashHex(sha256.Sum256(restartCapEmbeddedSpec)),
	}
	if manifest.Hashes.Source != expectedHashes["source"] || manifest.Source.SHA256 != expectedHashes["source"] ||
		manifest.Hashes.CanonicalIR != expectedHashes["canonical_ir"] ||
		manifest.Hashes.Implementation != expectedHashes["implementation"] ||
		manifest.Hashes.Specification != expectedHashes["specification"] {
		t.Errorf("manifest hashes = %+v, want %+v", manifest.Hashes, expectedHashes)
	}
	if manifest.Hashes.Source != restartCapSourceSHA256 || manifest.Hashes.CanonicalIR != restartCapCanonicalIRSHA256 ||
		manifest.Hashes.Implementation != restartCapImplementationSHA256 || manifest.Hashes.Specification != restartCapSpecSHA256 {
		t.Errorf("manifest hashes are not anchored to reviewed constants: %+v", manifest.Hashes)
	}

	domain := manifest.Domain
	if domain.GoType != "int" || domain.LeanType != "Int" || domain.Representation != "signed-int64" ||
		domain.Width != 64 || !domain.Signed || domain.Range != restartCapManifestInt64Range ||
		domain.Min != "-9223372036854775808" || domain.Max != "9223372036854775807" {
		t.Errorf("manifest domain = %+v", domain)
	}
	if manifest.Constant != 3 || manifest.Lowering.Operation != ">=" || !manifest.Lowering.Signed ||
		manifest.Lowering.Left != "arg0" || manifest.Lowering.Right != "3" ||
		manifest.Lowering.ResultType != "Bool" || manifest.Lowering.Body != restartCapManifestLoweringBody {
		t.Errorf("manifest constant/lowering = %d/%+v", manifest.Constant, manifest.Lowering)
	}
	if manifest.ImplementationDeclaration != restartCapImplementationDecl {
		t.Errorf("implementation declaration = %q", manifest.ImplementationDeclaration)
	}
	if manifest.TCB.Resolver == "" || manifest.TCB.Extractor == "" || manifest.TCB.Exporter == "" ||
		manifest.TCB.ManifestGenerator == "" || manifest.TCB.FormalSemantics == "" ||
		manifest.TCB.Runner == "" || manifest.TCB.LeanToolchain != PinnedLeanToolchain {
		t.Errorf("manifest TCB = %+v", manifest.TCB)
	}

	artifacts := []struct {
		name string
		want []byte
	}{
		{name: restartCapManifestSourceFilename, want: sourceBytes},
		{name: restartCapManifestSpecFilename, want: restartCapEmbeddedSpec},
		{name: restartCapManifestImplFilename, want: implementation},
		{name: restartCapManifestFilename, want: manifestBytes},
	}
	for _, artifact := range artifacts {
		path := filepath.Join(session.dir, artifact.name)
		info, err := os.Stat(path)
		if err != nil {
			t.Errorf("stat %s: %v", artifact.name, err)
			continue
		}
		if !info.Mode().IsRegular() || info.Mode().Perm() != 0o600 {
			t.Errorf("%s mode = %v, want regular 0600", artifact.name, info.Mode())
		}
		got, err := os.ReadFile(path)
		if err != nil {
			t.Errorf("read %s: %v", artifact.name, err)
			continue
		}
		if !bytes.Equal(got, artifact.want) || sha256.Sum256(got) != sha256.Sum256(artifact.want) {
			t.Errorf("%s read-back differs from generated bytes", artifact.name)
		}
	}

	for _, forbidden := range []string{binding.SourcePath, parent, "Lake", "GOTT_MICROPI_DIR", "GenerateManifest"} {
		if bytes.Contains(manifestBytes, []byte(forbidden)) {
			t.Errorf("manifest contains forbidden path/metadata %q", forbidden)
		}
	}
	if bytes.Contains(canonical, []byte(binding.SourcePath)) {
		t.Error("canonical IR contains the absolute checkout source path")
	}

	if err := session.Close(); err != nil {
		t.Fatalf("Close() error = %v", err)
	}
	if err := session.Close(); err != nil {
		t.Fatalf("second Close() error = %v", err)
	}
	if _, err := os.Stat(session.dir); !os.IsNotExist(err) {
		t.Errorf("session directory still exists after Close: %v", err)
	}
	if _, err := session.Bytes(); err == nil {
		t.Error("Bytes() succeeded after Close")
	}
}

func TestRestartCapManifestDeterministicAcrossTempDirs(t *testing.T) {
	binding := restartCapManifestTestBinding(t)
	first := restartCapManifestSessionForTest(t, binding, t.TempDir(), restartCapManifestOperationsForGeneration())
	second := restartCapManifestSessionForTest(t, binding, t.TempDir(), restartCapManifestOperationsForGeneration())
	if first.dir == second.dir {
		t.Fatal("two sessions unexpectedly share a temporary directory")
	}
	firstBytes, err := first.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	secondBytes, err := second.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(firstBytes, secondBytes) {
		t.Errorf("manifest bytes differ across temp dirs\nfirst: %s\nsecond: %s", firstBytes, secondBytes)
	}
	for _, name := range []string{restartCapManifestSourceFilename, restartCapManifestSpecFilename, restartCapManifestImplFilename} {
		firstBytes, err := os.ReadFile(filepath.Join(first.dir, name))
		if err != nil {
			t.Fatal(err)
		}
		secondBytes, err := os.ReadFile(filepath.Join(second.dir, name))
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(firstBytes, secondBytes) {
			t.Errorf("%s differs across temp dirs", name)
		}
	}

	// Value slice order is not a role or pointer encoding. Reordering the
	// actual values must not change the canonical representation or manifest.
	reordered := cloneRestartCapManifestBinding(binding)
	reordered.Function.IR.Values[0], reordered.Function.IR.Values[1] = reordered.Function.IR.Values[1], reordered.Function.IR.Values[0]
	third := restartCapManifestSessionForTest(t, reordered, t.TempDir(), restartCapManifestOperationsForGeneration())
	thirdBytes, err := third.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(firstBytes, thirdBytes) {
		t.Error("role-based canonicalization changed when value slice order changed")
	}
}

func TestRestartCapManifestRejectsTamperingBeforeAcceptance(t *testing.T) {
	base := restartCapManifestTestBinding(t)

	t.Run("source bytes", func(t *testing.T) {
		operations := restartCapManifestOperationsForGeneration()
		operations.readFile = func(path string) ([]byte, error) {
			if path == base.SourcePath {
				return []byte("tampered Go source\n"), nil
			}
			return os.ReadFile(path)
		}
		session, err := newRestartCapManifestSessionWithOperations(cloneRestartCapManifestBinding(base), t.TempDir(), operations)
		requireRestartCapManifestFailure(t, session, err, "source hash", nil)
	})
	t.Run("source binding hash", func(t *testing.T) {
		binding := cloneRestartCapManifestBinding(base)
		binding.SourceSHA256[0] ^= 1
		session, err := newRestartCapManifestSessionWithOperations(binding, t.TempDir(), restartCapManifestOperationsForGeneration())
		requireRestartCapManifestFailure(t, session, err, "source hash", nil)
	})
	t.Run("specification bytes", func(t *testing.T) {
		binding := cloneRestartCapManifestBinding(base)
		binding.SpecBytes[len(binding.SpecBytes)-1] ^= 1
		session, err := newRestartCapManifestSessionWithOperations(binding, t.TempDir(), restartCapManifestOperationsForGeneration())
		requireRestartCapManifestFailure(t, session, err, "specification", nil)
	})
	t.Run("specification binding hash", func(t *testing.T) {
		binding := cloneRestartCapManifestBinding(base)
		binding.SpecSHA256[0] ^= 1
		session, err := newRestartCapManifestSessionWithOperations(binding, t.TempDir(), restartCapManifestOperationsForGeneration())
		requireRestartCapManifestFailure(t, session, err, "specification", nil)
	})
	t.Run("implementation bytes", func(t *testing.T) {
		operations := restartCapManifestOperationsForGeneration()
		operations.export = func(*ir.Function, string) ([]byte, error) {
			return []byte("tampered implementation\n"), nil
		}
		session, err := newRestartCapManifestSessionWithOperations(cloneRestartCapManifestBinding(base), t.TempDir(), operations)
		requireRestartCapManifestFailure(t, session, err, "implementation hash", nil)
	})
	t.Run("canonical IR identity", func(t *testing.T) {
		binding := cloneRestartCapManifestBinding(base)
		binding.Function.IR.ID += "-tampered"
		session, err := newRestartCapManifestSessionWithOperations(binding, t.TempDir(), restartCapManifestOperationsForGeneration())
		requireRestartCapManifestFailure(t, session, err, "canonical RestartCap IR hash", nil)
	})
}

func TestRestartCapManifestRejectsWrongCanonicalShape(t *testing.T) {
	base := restartCapManifestTestBinding(t)
	tests := []struct {
		name   string
		mutate func(*ir.Function)
	}{
		{name: "operand order", mutate: func(function *ir.Function) {
			operands := function.Entry.Instructions[0].Operands
			operands[0], operands[1] = operands[1], operands[0]
		}},
		{name: "extra value", mutate: func(function *ir.Function) {
			function.Values = append(function.Values, &ir.Value{
				ID: "extra", Type: ir.TypeBool, Kind: ir.ValueConstant,
				Constant: &ir.Constant{Type: ir.TypeBool, Bool: true},
			})
		}},
		{name: "wrong return result", mutate: func(function *ir.Function) {
			function.Entry.Instructions[1].Operands[0] = function.Values[0]
		}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			binding := cloneRestartCapManifestBinding(base)
			test.mutate(binding.Function.IR)
			if _, err := restartCapCanonicalSupportedIRJSON(binding.Function.IR); err == nil {
				t.Fatal("canonical supported IR accepted a wrong shape")
			}
			session, err := newRestartCapManifestSessionWithOperations(binding, t.TempDir(), restartCapManifestOperationsForGeneration())
			requireRestartCapManifestFailure(t, session, err, "", nil)
		})
	}
}

func TestRestartCapManifestRejectsWrongWidthAndBackend(t *testing.T) {
	binding := restartCapManifestTestBinding(t)
	t.Run("width", func(t *testing.T) {
		operations := restartCapManifestOperationsForGeneration()
		operations.intSize = 32
		operations.export = func(*ir.Function, string) ([]byte, error) {
			t.Fatal("exporter called after width rejection")
			return nil, nil
		}
		session, err := newRestartCapManifestSessionWithOperations(binding, t.TempDir(), operations)
		requireRestartCapManifestFailure(t, session, err, "64-bit", nil)
	})
	t.Run("exporter backend", func(t *testing.T) {
		sentinel := errors.New("injected exporter failure")
		operations := restartCapManifestOperationsForGeneration()
		operations.export = func(*ir.Function, string) ([]byte, error) { return nil, sentinel }
		session, err := newRestartCapManifestSessionWithOperations(binding, t.TempDir(), operations)
		requireRestartCapManifestFailure(t, session, err, "export signed", sentinel)
	})
}

func TestRestartCapManifestParentFailures(t *testing.T) {
	binding := restartCapManifestTestBinding(t)
	t.Run("missing parent", func(t *testing.T) {
		missing := filepath.Join(t.TempDir(), "missing")
		session, err := newRestartCapManifestSessionWithOperations(binding, missing, restartCapManifestOperationsForGeneration())
		requireRestartCapManifestFailure(t, session, err, "temp parent", nil)
	})
	t.Run("parent is file", func(t *testing.T) {
		path := filepath.Join(t.TempDir(), "not-a-directory")
		if err := os.WriteFile(path, []byte("x"), 0o600); err != nil {
			t.Fatal(err)
		}
		session, err := newRestartCapManifestSessionWithOperations(binding, path, restartCapManifestOperationsForGeneration())
		requireRestartCapManifestFailure(t, session, err, "not a directory", nil)
	})
	t.Run("unwritable parent", func(t *testing.T) {
		sentinel := fs.ErrPermission
		operations := restartCapManifestOperationsForGeneration()
		operations.mkdirTemp = func(string, string) (string, error) { return "", sentinel }
		session, err := newRestartCapManifestSessionWithOperations(binding, t.TempDir(), operations)
		requireRestartCapManifestFailure(t, session, err, "create RestartCap manifest temp directory", sentinel)
	})
}

func TestRestartCapManifestWriteAndReadBackFailuresCleanUp(t *testing.T) {
	binding := restartCapManifestTestBinding(t)
	for _, test := range []struct {
		name      string
		operation string
	}{
		{name: "write", operation: "write"},
		{name: "read back", operation: "read"},
	} {
		t.Run(test.name, func(t *testing.T) {
			sentinel := errors.New("injected " + test.operation + " failure")
			operations := restartCapManifestOperationsForGeneration()
			var created string
			operations.mkdirTemp = func(parent, pattern string) (string, error) {
				dir, err := os.MkdirTemp(parent, pattern)
				created = dir
				return dir, err
			}
			if test.operation == "write" {
				operations.writeFile = func(path string, data []byte, mode fs.FileMode) error {
					if filepath.Base(path) == restartCapManifestImplFilename {
						return sentinel
					}
					return os.WriteFile(path, data, mode)
				}
			} else {
				operations.readFile = func(path string) ([]byte, error) {
					if filepath.Base(path) == restartCapManifestFilename {
						return nil, sentinel
					}
					return os.ReadFile(path)
				}
			}
			session, err := newRestartCapManifestSessionWithOperations(binding, t.TempDir(), operations)
			requireRestartCapManifestFailure(t, session, err, test.operation, sentinel)
			if created == "" {
				t.Fatal("fault injection did not create a session directory")
			}
			if _, statErr := os.Stat(created); !os.IsNotExist(statErr) {
				t.Errorf("session directory %q remains after %s failure: %v", created, test.operation, statErr)
			}
		})
	}
}

func TestRestartCapManifestCleanupRetries(t *testing.T) {
	binding := restartCapManifestTestBinding(t)
	sentinel := errors.New("injected removal failure")
	operations := restartCapManifestOperationsForGeneration()
	removals := 0
	operations.removeAll = func(path string) error {
		removals++
		if removals == 1 {
			return sentinel
		}
		return os.RemoveAll(path)
	}
	session, err := newRestartCapManifestSessionWithOperations(binding, t.TempDir(), operations)
	if err != nil {
		t.Fatalf("generation error = %v", err)
	}
	if err := session.Close(); !errors.Is(err, sentinel) || !errors.Is(err, ErrUnsupported) {
		t.Fatalf("first Close() error = %v, want removal failure and ErrUnsupported", err)
	}
	if err := session.Close(); err != nil {
		t.Fatalf("retry Close() error = %v", err)
	}
	if err := session.Close(); err != nil {
		t.Fatalf("third Close() error = %v", err)
	}
	if removals != 2 {
		t.Errorf("removal calls = %d, want one failure and one successful retry", removals)
	}
}
