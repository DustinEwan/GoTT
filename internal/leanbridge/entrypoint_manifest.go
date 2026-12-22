package leanbridge

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"reflect"
	"strconv"
	"sync"
	"unicode/utf8"

	"github.com/DustinEwan/GoTT/internal/ir"
	"github.com/DustinEwan/GoTT/internal/leanbridge/leanexport"
)

const (
	restartCapManifestSchema         = "gott.restartcap.entrypoint"
	restartCapManifestVersion        = 1
	restartCapCanonicalIRShape       = "supported-shape/v1"
	restartCapManifestFilename       = "Manifest.json"
	restartCapManifestSourceFilename = "Source.go"
	restartCapManifestSpecFilename   = "Specification.lean"
	restartCapManifestImplFilename   = "Implementation.lean"
	restartCapManifestTempPattern    = "gott-restartcap-entrypoint-"
	restartCapSpecificationDecl      = "GoTT.RestartCap.Specification"
	restartCapImplementationSHA256   = "ab49b0d5de75b3a548eaf87be18551930f983f5abafe1076caf8a7260f9b6740"
	restartCapCanonicalIRSHA256      = "c3198d09235f0cff5dd8df920ee65a113e7eedefbfb54606298d0cf1a12a792b"
	restartCapManifestResolverTCB    = "github.com/DustinEwan/GoTT/internal/leanbridge.ResolveFunction"
	restartCapManifestExtractorTCB   = "github.com/DustinEwan/GoTT/internal/ssaextract.ExtractFunction"
	restartCapManifestExporterTCB    = "github.com/DustinEwan/GoTT/internal/leanbridge/leanexport.ExportSigned64Geq"
	restartCapManifestGeneratorTCB   = "github.com/DustinEwan/GoTT/internal/leanbridge.newRestartCapManifestSession"
	restartCapManifestRunnerTCB      = "github.com/DustinEwan/GoTT/internal/leanbridge.runPinnedLean (pinnedLeanRunner; import-only #print axioms audit)"
	restartCapManifestSemanticsTCB   = "signed Lean Int with explicit signed int64 bounds"
	restartCapManifestLoweringBody   = "if arg0 >= (3 : Int) then true else false"
	restartCapManifestInt64Range     = "[-9223372036854775808, 9223372036854775807]"
	restartCapManifestInt64MinString = "-9223372036854775808"
	restartCapManifestInt64MaxString = "9223372036854775807"
)

// restartCapEntrypointManifest is the deterministic, ephemeral description of
// the exact bytes in one session. Paths in it are repository-relative or file
// names; the session's temporary directory is deliberately not serialized.
type restartCapEntrypointManifest struct {
	Schema                    string                      `json:"schema"`
	Version                   int                         `json:"version"`
	SpecID                    string                      `json:"spec_id"`
	SpecificationDeclaration  string                      `json:"specification_declaration"`
	Function                  restartCapManifestFunction  `json:"function"`
	Source                    restartCapManifestSource    `json:"source"`
	Hashes                    restartCapManifestHashes    `json:"hashes"`
	Domain                    restartCapManifestDomain    `json:"domain"`
	Constant                  int64                       `json:"constant"`
	Lowering                  restartCapManifestLowering  `json:"lowering"`
	ImplementationDeclaration string                      `json:"implementation_declaration"`
	TCB                       restartCapManifestTCB       `json:"tcb"`
	Artifacts                 restartCapManifestArtifacts `json:"artifacts"`
}

type restartCapManifestFunction struct {
	ID          string                      `json:"id"`
	PackagePath string                      `json:"package_path"`
	PackageName string                      `json:"package_name"`
	Name        string                      `json:"name"`
	Signature   restartCapManifestSignature `json:"signature"`
}

type restartCapManifestSignature struct {
	Params  []string `json:"params"`
	Results []string `json:"results"`
}

type restartCapManifestSource struct {
	Path   string `json:"path"`
	SHA256 string `json:"sha256"`
}

type restartCapManifestHashes struct {
	Source         string `json:"source"`
	CanonicalIR    string `json:"canonical_ir"`
	Implementation string `json:"implementation"`
	Specification  string `json:"specification"`
}

type restartCapManifestDomain struct {
	GoType         string `json:"go_type"`
	LeanType       string `json:"lean_type"`
	Representation string `json:"representation"`
	Width          int    `json:"width"`
	Signed         bool   `json:"signed"`
	Range          string `json:"range"`
	Min            string `json:"min"`
	Max            string `json:"max"`
}

type restartCapManifestLowering struct {
	Operation  string `json:"operation"`
	Signed     bool   `json:"signed"`
	Left       string `json:"left"`
	Right      string `json:"right"`
	ResultType string `json:"result_type"`
	Body       string `json:"body"`
}

type restartCapManifestTCB struct {
	Resolver          string `json:"resolver"`
	Extractor         string `json:"extractor"`
	Exporter          string `json:"exporter"`
	ManifestGenerator string `json:"manifest_generator"`
	FormalSemantics   string `json:"formal_semantics"`
	Runner            string `json:"runner"`
	LeanToolchain     string `json:"lean_toolchain"`
}

type restartCapManifestArtifacts struct {
	Manifest       string `json:"manifest"`
	Source         string `json:"source"`
	Specification  string `json:"specification"`
	Implementation string `json:"implementation"`
}

// The canonical IR below is a role-based, pointer-free view of precisely the
// shape accepted by ExportSigned64Geq. In particular, source positions and
// absolute paths are not part of this representation.
type restartCapCanonicalSupportedIR struct {
	Shape     string                      `json:"shape"`
	Function  restartCapCanonicalFunction `json:"function"`
	Block     restartCapCanonicalBlock    `json:"block"`
	Parameter restartCapCanonicalValue    `json:"parameter"`
	Constant  restartCapCanonicalValue    `json:"constant"`
	Result    restartCapCanonicalValue    `json:"result"`
	Geq       restartCapCanonicalGeq      `json:"geq"`
	Return    restartCapCanonicalReturn   `json:"return"`
}

type restartCapCanonicalFunction struct {
	ID           string                      `json:"id"`
	PackagePath  string                      `json:"package_path"`
	Name         string                      `json:"name"`
	Signature    restartCapManifestSignature `json:"signature"`
	SourceSHA256 string                      `json:"source_sha256"`
}

type restartCapCanonicalBlock struct {
	ID string `json:"id"`
}

type restartCapCanonicalValue struct {
	ID      string                       `json:"id"`
	Kind    string                       `json:"kind"`
	Type    string                       `json:"type"`
	Payload *restartCapCanonicalConstant `json:"payload"`
}

type restartCapCanonicalConstant struct {
	Type string `json:"type"`
	Int  string `json:"int"`
}

type restartCapCanonicalGeq struct {
	Op         string   `json:"op"`
	ResultID   string   `json:"result_id"`
	OperandIDs []string `json:"operand_ids"`
}

type restartCapCanonicalReturn struct {
	Op       string `json:"op"`
	ResultID string `json:"result_id"`
}

// restartCapManifestOperations is an internal fault-injection seam. Production
// uses the fixed filesystem and exporter operations; no caller can install a
// registry, proof, or backend through this type.
type restartCapManifestOperations struct {
	intSize   int
	readFile  func(string) ([]byte, error)
	export    func(*ir.Function, string) ([]byte, error)
	mkdirTemp func(string, string) (string, error)
	writeFile func(string, []byte, fs.FileMode) error
	chmod     func(string, fs.FileMode) error
	stat      func(string) (os.FileInfo, error)
	removeAll func(string) error
}

func restartCapManifestOperationsForGeneration() restartCapManifestOperations {
	return restartCapManifestOperations{
		intSize:   strconv.IntSize,
		readFile:  os.ReadFile,
		export:    leanexport.ExportSigned64Geq,
		mkdirTemp: os.MkdirTemp,
		writeFile: os.WriteFile,
		chmod:     os.Chmod,
		stat:      os.Stat,
		removeAll: os.RemoveAll,
	}
}

// restartCapManifestSession owns one private temporary directory. Bytes and
// Manifest are unavailable after Close; Close is idempotent after successful
// removal and retries after a failed removal.
type restartCapManifestSession struct {
	mu        sync.Mutex
	dir       string
	data      []byte
	closed    bool
	closeErr  error
	removeAll func(string) error
}

func (s *restartCapManifestSession) Bytes() ([]byte, error) {
	if s == nil {
		return nil, verificationUnsupportedMessage("RestartCap manifest session is nil")
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed {
		return nil, verificationUnsupportedMessage("RestartCap manifest session is closed")
	}
	return append([]byte(nil), s.data...), nil
}

func (s *restartCapManifestSession) Manifest() (*restartCapEntrypointManifest, error) {
	data, err := s.Bytes()
	if err != nil {
		return nil, err
	}
	var manifest restartCapEntrypointManifest
	if err := json.Unmarshal(data, &manifest); err != nil {
		return nil, verificationUnsupportedError("decode RestartCap manifest session", err)
	}
	return &manifest, nil
}

func (s *restartCapManifestSession) Close() error {
	if s == nil {
		return nil
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	if s.closed && s.closeErr == nil {
		return nil
	}
	s.closed = true
	if s.dir == "" {
		s.closeErr = nil
		return nil
	}
	removeAll := s.removeAll
	if removeAll == nil {
		removeAll = os.RemoveAll
	}
	if err := removeAll(s.dir); err != nil {
		s.closeErr = verificationUnsupportedError("remove RestartCap manifest session", err)
		return s.closeErr
	}
	s.closeErr = nil
	return nil
}

// newRestartCapManifestSession generates only the fixed B1 binding's ephemeral
// mechanics session. It does not run a verifier or execute Lean.
func newRestartCapManifestSession(binding *restartCapEntrypointBinding, tempParent string) (*restartCapManifestSession, error) {
	return newRestartCapManifestSessionWithOperations(binding, tempParent, restartCapManifestOperationsForGeneration())
}

// newRestartCapManifestSessionWithOperations is the testable implementation of
// newRestartCapManifestSession. Every failure wraps ErrUnsupported. If cleanup
// itself fails after a generation error, the closed session is returned so a
// caller can retry Close; otherwise no session is returned on error.
func newRestartCapManifestSessionWithOperations(binding *restartCapEntrypointBinding, tempParent string, operations restartCapManifestOperations) (out *restartCapManifestSession, err error) {
	var session *restartCapManifestSession
	defer func() {
		if err == nil {
			return
		}
		if session == nil {
			out = nil
			return
		}
		cleanupErr := session.Close()
		if cleanupErr != nil {
			err = verificationUnsupportedError("cleanup failed RestartCap manifest generation", errors.Join(err, cleanupErr))
			out = session
			return
		}
		out = nil
	}()

	if operations.intSize != 64 {
		return nil, verificationUnsupportedMessage("RestartCap manifest requires 64-bit Go int; got %d", operations.intSize)
	}
	if operations.readFile == nil || operations.export == nil || operations.mkdirTemp == nil ||
		operations.writeFile == nil || operations.chmod == nil || operations.stat == nil || operations.removeAll == nil {
		return nil, verificationUnsupportedMessage("RestartCap manifest operations are incomplete")
	}
	if binding == nil || binding.Function == nil || binding.Function.IR == nil || binding.Function.Package == nil {
		return nil, verificationUnsupportedMessage("RestartCap manifest binding is incomplete")
	}
	if binding.SpecID != GOTTRestartCapReachedSpecID || binding.MaxConstant != restartCapMaxConstant ||
		binding.ImplementationDeclaration != restartCapImplementationDecl {
		return nil, verificationUnsupportedMessage("RestartCap manifest binding is not the reviewed entrypoint binding")
	}
	domain := binding.Int64Domain
	if domain.GoType != "int" || domain.LeanType != "Int" || domain.Width != 64 || !domain.Signed ||
		domain.Min != restartCapInt64Min || domain.Max != restartCapInt64Max {
		return nil, verificationUnsupportedMessage("RestartCap manifest binding has an invalid signed int64 domain")
	}
	// Reuse B1's identity checks without accepting a caller-supplied function
	// value. The typed nil only supplies the fixed Go signature type.
	if _, err := validateRestartCapResolvedFunction((func(int) bool)(nil), binding.Function); err != nil {
		return nil, verificationUnsupportedError("RestartCap manifest binding identity", err)
	}
	expectedSourcePath, err := restartCapExpectedSourcePath()
	if err != nil {
		return nil, verificationUnsupportedError("RestartCap manifest source identity", err)
	}
	if binding.SourcePath != expectedSourcePath || binding.Function.IR.Source.Path != expectedSourcePath ||
		binding.Function.IR.Position.File != expectedSourcePath {
		return nil, verificationUnsupportedMessage("RestartCap manifest binding source path is not the fixed repository source")
	}

	sourceBytes, err := operations.readFile(expectedSourcePath)
	if err != nil {
		return nil, verificationUnsupportedError("re-read fixed RestartCap Go source", err)
	}
	sourceDigest := sha256.Sum256(sourceBytes)
	sourceHash := restartCapHashHex(sourceDigest)
	if sourceHash != restartCapSourceSHA256 || binding.SourceSHA256 != sourceDigest ||
		binding.Function.IR.Source.SHA256 != sourceDigest {
		return nil, verificationUnsupportedMessage("RestartCap manifest source hash does not match the reviewed source")
	}

	specBytes := append([]byte(nil), binding.SpecBytes...)
	specDigest := sha256.Sum256(specBytes)
	if !bytes.Equal(specBytes, restartCapEmbeddedSpec) || restartCapHashHex(specDigest) != restartCapSpecSHA256 ||
		binding.SpecSHA256 != specDigest {
		return nil, verificationUnsupportedMessage("RestartCap manifest specification bytes or hash do not match the reviewed specification")
	}

	implementation, err := operations.export(binding.Function.IR, binding.ImplementationDeclaration)
	if err != nil {
		return nil, verificationUnsupportedError("export signed RestartCap implementation", err)
	}
	implementationDigest := sha256.Sum256(implementation)
	if restartCapHashHex(implementationDigest) != restartCapImplementationSHA256 {
		return nil, verificationUnsupportedMessage("generated RestartCap implementation hash does not match the reviewed implementation")
	}

	canonicalJSON, err := restartCapCanonicalSupportedIRJSON(binding.Function.IR)
	if err != nil {
		return nil, verificationUnsupportedError("canonicalize supported RestartCap IR", err)
	}
	canonicalDigest := sha256.Sum256(canonicalJSON)
	if restartCapHashHex(canonicalDigest) != restartCapCanonicalIRSHA256 {
		return nil, verificationUnsupportedMessage("canonical RestartCap IR hash does not match the reviewed shape")
	}

	if tempParent == "" || !filepath.IsAbs(tempParent) || filepath.Clean(tempParent) != tempParent {
		return nil, verificationUnsupportedMessage("RestartCap manifest temp parent must be a clean absolute path")
	}
	parentInfo, err := operations.stat(tempParent)
	if err != nil {
		return nil, verificationUnsupportedError("inspect RestartCap manifest temp parent", err)
	}
	if !parentInfo.IsDir() {
		return nil, verificationUnsupportedMessage("RestartCap manifest temp parent is not a directory")
	}

	manifest := restartCapEntrypointManifest{
		Schema:                   restartCapManifestSchema,
		Version:                  restartCapManifestVersion,
		SpecID:                   binding.SpecID,
		SpecificationDeclaration: restartCapSpecificationDecl,
		Function: restartCapManifestFunction{
			ID:          binding.Function.IR.ID,
			PackagePath: binding.Function.IR.PackagePath,
			PackageName: binding.Function.Package.Name,
			Name:        binding.Function.IR.Name,
			Signature: restartCapManifestSignature{
				Params:  []string{binding.Function.IR.Signature.Params[0].String()},
				Results: []string{binding.Function.IR.Signature.Results[0].String()},
			},
		},
		Source: restartCapManifestSource{
			Path:   restartCapSourceRepositoryPath,
			SHA256: sourceHash,
		},
		Hashes: restartCapManifestHashes{
			Source:         sourceHash,
			CanonicalIR:    restartCapHashHex(canonicalDigest),
			Implementation: restartCapHashHex(implementationDigest),
			Specification:  restartCapHashHex(specDigest),
		},
		Domain: restartCapManifestDomain{
			GoType:         domain.GoType,
			LeanType:       domain.LeanType,
			Representation: "signed-int64",
			Width:          domain.Width,
			Signed:         domain.Signed,
			Range:          restartCapManifestInt64Range,
			Min:            restartCapManifestInt64MinString,
			Max:            restartCapManifestInt64MaxString,
		},
		Constant: binding.MaxConstant,
		Lowering: restartCapManifestLowering{
			Operation:  ">=",
			Signed:     true,
			Left:       "arg0",
			Right:      "3",
			ResultType: "Bool",
			Body:       restartCapManifestLoweringBody,
		},
		ImplementationDeclaration: binding.ImplementationDeclaration,
		TCB: restartCapManifestTCB{
			Resolver:          restartCapManifestResolverTCB,
			Extractor:         restartCapManifestExtractorTCB,
			Exporter:          restartCapManifestExporterTCB,
			ManifestGenerator: restartCapManifestGeneratorTCB,
			FormalSemantics:   restartCapManifestSemanticsTCB,
			Runner:            restartCapManifestRunnerTCB,
			LeanToolchain:     PinnedLeanToolchain,
		},
		Artifacts: restartCapManifestArtifacts{
			Manifest:       restartCapManifestFilename,
			Source:         restartCapManifestSourceFilename,
			Specification:  restartCapManifestSpecFilename,
			Implementation: restartCapManifestImplFilename,
		},
	}
	manifestJSON, err := json.Marshal(manifest)
	if err != nil {
		return nil, verificationUnsupportedError("encode RestartCap manifest", err)
	}
	manifestJSON = append(manifestJSON, '\n')
	manifestDigest := sha256.Sum256(manifestJSON)

	dir, mkdirErr := operations.mkdirTemp(tempParent, restartCapManifestTempPattern)
	if dir != "" {
		session = &restartCapManifestSession{dir: dir, data: manifestJSON, removeAll: operations.removeAll}
	}
	if mkdirErr != nil {
		return nil, verificationUnsupportedError("create RestartCap manifest temp directory", mkdirErr)
	}
	if dir == "" || !filepath.IsAbs(dir) || filepath.Clean(dir) != dir || filepath.Dir(dir) != tempParent {
		return nil, verificationUnsupportedError("validate RestartCap manifest temp directory", fmt.Errorf("invalid temporary directory %q", dir))
	}
	if err := operations.chmod(dir, 0o700); err != nil {
		return nil, verificationUnsupportedError("set RestartCap manifest temp directory mode", err)
	}
	dirInfo, err := operations.stat(dir)
	if err != nil {
		return nil, verificationUnsupportedError("inspect RestartCap manifest temp directory", err)
	}
	if !dirInfo.IsDir() || dirInfo.Mode().Perm() != 0o700 {
		return nil, verificationUnsupportedMessage("RestartCap manifest temp directory is not mode 0700")
	}

	artifacts := []struct {
		name string
		data []byte
		hash [sha256.Size]byte
	}{
		{name: restartCapManifestSourceFilename, data: sourceBytes, hash: sourceDigest},
		{name: restartCapManifestSpecFilename, data: specBytes, hash: specDigest},
		{name: restartCapManifestImplFilename, data: implementation, hash: implementationDigest},
		{name: restartCapManifestFilename, data: manifestJSON, hash: manifestDigest},
	}
	for _, artifact := range artifacts {
		path := filepath.Join(dir, artifact.name)
		if err := operations.writeFile(path, artifact.data, 0o600); err != nil {
			return nil, verificationUnsupportedError("write RestartCap manifest artifact "+artifact.name, err)
		}
		if err := operations.chmod(path, 0o600); err != nil {
			return nil, verificationUnsupportedError("set RestartCap manifest artifact mode "+artifact.name, err)
		}
		info, err := operations.stat(path)
		if err != nil {
			return nil, verificationUnsupportedError("inspect RestartCap manifest artifact "+artifact.name, err)
		}
		if !info.Mode().IsRegular() || info.Mode().Perm() != 0o600 {
			return nil, verificationUnsupportedMessage("RestartCap manifest artifact %s is not a regular mode-0600 file", artifact.name)
		}
		got, err := operations.readFile(path)
		if err != nil {
			return nil, verificationUnsupportedError("read back RestartCap manifest artifact "+artifact.name, err)
		}
		gotDigest := sha256.Sum256(got)
		if !bytes.Equal(got, artifact.data) || gotDigest != artifact.hash {
			return nil, verificationUnsupportedMessage("read-back bytes or hash differ for RestartCap manifest artifact %s", artifact.name)
		}
	}

	return session, nil
}

// restartCapCanonicalSupportedIRJSON returns deterministic JSON for exactly
// the exporter-approved signed comparison shape. It never serializes pointers,
// maps, source paths, positions, or graph edges.
func restartCapCanonicalSupportedIRJSON(function *ir.Function) ([]byte, error) {
	canonical, err := restartCapCanonicalSupportedIRFromFunction(function)
	if err != nil {
		return nil, err
	}
	data, err := json.Marshal(canonical)
	if err != nil {
		return nil, fmt.Errorf("marshal canonical supported IR: %w", err)
	}
	return data, nil
}

func restartCapCanonicalSupportedIRFromFunction(function *ir.Function) (*restartCapCanonicalSupportedIR, error) {
	if function == nil {
		return nil, fmt.Errorf("canonical supported IR function is nil")
	}
	if err := ir.ValidateFunction(function); err != nil {
		return nil, fmt.Errorf("canonical supported IR validation: %w", err)
	}
	if function.ID == "" || function.PackagePath == "" || function.Name == "" {
		return nil, fmt.Errorf("canonical supported IR function identity is incomplete")
	}
	if len(function.Signature.Params) != 1 || function.Signature.Params[0] != ir.TypeInt ||
		len(function.Signature.Results) != 1 || function.Signature.Results[0] != ir.TypeBool {
		return nil, fmt.Errorf("canonical supported IR signature is not (int) -> bool")
	}
	if len(function.Blocks) != 1 || function.Entry == nil || function.Entry != function.Blocks[0] ||
		function.Entry.ID == "" || len(function.Entry.Successors) != 0 {
		return nil, fmt.Errorf("canonical supported IR must have one entry block and no successors")
	}
	if len(function.Values) != 3 || len(function.Entry.Instructions) != 2 {
		return nil, fmt.Errorf("canonical supported IR must have three values and two instructions")
	}

	var parameter, constant, result *ir.Value
	for _, value := range function.Values {
		if value == nil {
			return nil, fmt.Errorf("canonical supported IR contains a nil value")
		}
		switch value.Kind {
		case ir.ValueParameter:
			if parameter != nil {
				return nil, fmt.Errorf("canonical supported IR has multiple parameters")
			}
			parameter = value
		case ir.ValueConstant:
			if constant != nil {
				return nil, fmt.Errorf("canonical supported IR has multiple constants")
			}
			constant = value
		case ir.ValueInstruction:
			if result != nil {
				return nil, fmt.Errorf("canonical supported IR has multiple instruction results")
			}
			result = value
		default:
			return nil, fmt.Errorf("canonical supported IR contains unsupported value kind %s", value.Kind)
		}
	}
	if parameter == nil || constant == nil || result == nil {
		return nil, fmt.Errorf("canonical supported IR must contain parameter, constant, and result roles")
	}
	if parameter.ID == "" || parameter.Type != ir.TypeInt || parameter.Constant != nil {
		return nil, fmt.Errorf("canonical supported IR parameter is not an Int parameter")
	}
	if constant.ID == "" || constant.Type != ir.TypeInt || constant.Constant == nil ||
		constant.Constant.Type != ir.TypeInt || constant.Constant.Int != restartCapMaxConstant {
		return nil, fmt.Errorf("canonical supported IR constant is not Int 3")
	}
	if result.ID == "" || result.Type != ir.TypeBool || result.Constant != nil {
		return nil, fmt.Errorf("canonical supported IR result is not a Bool instruction value")
	}

	geq := function.Entry.Instructions[0]
	ret := function.Entry.Instructions[1]
	if geq == nil || ret == nil || geq.Op != ir.OpGeq || geq.Phi != nil || geq.Result != result ||
		len(geq.Operands) != 2 || geq.Operands[0] != parameter || geq.Operands[1] != constant {
		return nil, fmt.Errorf("canonical supported IR Geq shape is invalid")
	}
	if ret.Op != ir.OpReturn || ret.Phi != nil || ret.Result != nil || len(ret.Operands) != 1 || ret.Operands[0] != result {
		return nil, fmt.Errorf("canonical supported IR Return shape is invalid")
	}

	canonicalValue := func(value *ir.Value) restartCapCanonicalValue {
		canonical := restartCapCanonicalValue{ID: string(value.ID), Kind: value.Kind.String(), Type: value.Type.String()}
		if value.Constant != nil {
			canonical.Payload = &restartCapCanonicalConstant{Type: value.Constant.Type.String(), Int: strconv.FormatInt(value.Constant.Int, 10)}
		}
		return canonical
	}
	return &restartCapCanonicalSupportedIR{
		Shape: restartCapCanonicalIRShape,
		Function: restartCapCanonicalFunction{
			ID:          function.ID,
			PackagePath: function.PackagePath,
			Name:        function.Name,
			Signature: restartCapManifestSignature{
				Params:  []string{function.Signature.Params[0].String()},
				Results: []string{function.Signature.Results[0].String()},
			},
			SourceSHA256: restartCapHashHex(function.Source.SHA256),
		},
		Block:     restartCapCanonicalBlock{ID: string(function.Entry.ID)},
		Parameter: canonicalValue(parameter),
		Constant:  canonicalValue(constant),
		Result:    canonicalValue(result),
		Geq: restartCapCanonicalGeq{
			Op:         string(geq.Op),
			ResultID:   string(geq.Result.ID),
			OperandIDs: []string{string(geq.Operands[0].ID), string(geq.Operands[1].ID)},
		},
		Return: restartCapCanonicalReturn{Op: string(ret.Op), ResultID: string(ret.Operands[0].ID)},
	}, nil
}

// SpecBinding is the internal app-owned specification binding. SpecFile is
// exact Lean source text, never a path. U1's public SpecBinding is converted
// to this type at the facade boundary.
type SpecBinding struct {
	ID         string
	SpecFile   string
	SpecSHA256 string
}

// appSemanticDomain is the complete, explicit domain checked by the only
// generalized lowering. Its JSON representation is hashed before export.
type appSemanticDomain struct {
	GoType         string `json:"go_type"`
	LeanType       string `json:"lean_type"`
	Representation string `json:"representation"`
	Width          int    `json:"width"`
	Signed         bool   `json:"signed"`
	Min            string `json:"min"`
	Max            string `json:"max"`
}

// appEntrypointBinding is authenticated by bindAppEntrypoint before any
// manifest or Lean artifact is generated. DomainSHA256 pins json.Marshal(Domain)
// exactly; the comparison constant is derived from the authenticated spec/IR,
// not accepted as a separate caller-controlled field.
type appEntrypointBinding struct {
	Spec                      SpecBinding
	Implementation            any
	Resolved                  *ResolvedFunction
	SpecBytes                 []byte
	Domain                    appSemanticDomain
	DomainSHA256              [sha256.Size]byte
	SpecificationDeclaration  string
	ImplementationDeclaration string
	ProofDeclaration          string
}

// appEntrypointEvidence is the complete internal evidence returned after the
// pinned runner succeeds. Every variable-length field is copied on return.
type appEntrypointEvidence struct {
	SpecID               string
	Source               []byte
	CanonicalIR          []byte
	Spec                 []byte
	DomainBytes          []byte
	Implementation       []byte
	Manifest             []byte
	Domain               appSemanticDomain
	SourceSHA256         [sha256.Size]byte
	CanonicalIRSHA256    [sha256.Size]byte
	SpecSHA256           [sha256.Size]byte
	DomainSHA256         [sha256.Size]byte
	ImplementationSHA256 [sha256.Size]byte
	ManifestSHA256       [sha256.Size]byte
	CombinedSourceSHA256 [sha256.Size]byte
	Lowering             string
	Toolchain            string
	AuditStdout          []byte
	AuditStderr          []byte
	TCB                  appEntrypointTCB
	Closure              []string
	Axioms               map[string][]string
}

// appEntrypointTCB records every stage and the authenticated Lean executable
// boundary. No field is inferred from spec text or from a caller registry.
type appEntrypointTCB struct {
	FunctionResolution     string
	SSAExtraction          string
	ManifestGeneration     string
	Export                 string
	LeanToolchain          string
	LeanRunner             string
	LeanExecutable         string
	LeanExecutableSHA256   string
	StandardAxioms         []string
	ObservedStandardAxioms []string
}

const (
	appEntrypointManifestSchema          = "gott.app-entrypoint"
	appEntrypointManifestVersion         = 1
	appEntrypointCanonicalIRShape        = "app-supported-signed64-geq/v1"
	appEntrypointManifestFilename        = "AppEntrypointManifest.json"
	appEntrypointSourceFilename          = "Source.go"
	appEntrypointSpecFilename            = "Specification.lean"
	appEntrypointImplementationFilename  = "Implementation.lean"
	appEntrypointCanonicalIRFilename     = "CanonicalIR.json"
	appEntrypointDomainFilename          = "Domain.json"
	appEntrypointLowering                = "signed-int64-geq"
	appEntrypointTempPattern             = "gott-app-entrypoint-"
	appEntrypointVerificationTempPattern = "gott-app-verification-"
	appEntrypointManifestGeneratorTCB    = "github.com/DustinEwan/GoTT/internal/leanbridge.newAppEntrypointManifestSession"
	appEntrypointExporterTCB             = "github.com/DustinEwan/GoTT/internal/leanbridge/leanexport.ExportSigned64GeqConstant"
	appEntrypointRunnerTCB               = "github.com/DustinEwan/GoTT/internal/leanbridge.runSigned64GeqEntrypoint (pinnedLeanRunner; import-only Lean source)"
)

type appEntrypointManifestSource struct {
	SHA256 string `json:"sha256"`
}

type appEntrypointManifestHashes struct {
	CanonicalIR    string `json:"canonical_ir"`
	Implementation string `json:"implementation"`
	Specification  string `json:"specification"`
	Domain         string `json:"domain"`
}

type appEntrypointManifestArtifacts struct {
	Manifest       string `json:"manifest"`
	Source         string `json:"source"`
	Specification  string `json:"specification"`
	Implementation string `json:"implementation"`
	CanonicalIR    string `json:"canonical_ir"`
	Domain         string `json:"domain"`
}

// appEntrypointManifest contains no absolute source path, temporary path,
// timestamp, random identifier, registry entry, or persistent manifest name.
type appEntrypointManifest struct {
	Schema                    string                         `json:"schema"`
	Version                   int                            `json:"version"`
	SpecID                    string                         `json:"spec_id"`
	Function                  restartCapManifestFunction     `json:"function"`
	Source                    appEntrypointManifestSource    `json:"source"`
	Hashes                    appEntrypointManifestHashes    `json:"hashes"`
	Domain                    appSemanticDomain              `json:"domain"`
	Constant                  int64                          `json:"constant"`
	Lowering                  restartCapManifestLowering     `json:"lowering"`
	ImplementationDeclaration string                         `json:"implementation_declaration"`
	SpecificationDeclaration  string                         `json:"specification_declaration"`
	ProofDeclaration          string                         `json:"proof_declaration"`
	Toolchain                 string                         `json:"toolchain"`
	TCB                       restartCapManifestTCB          `json:"tcb"`
	Artifacts                 appEntrypointManifestArtifacts `json:"artifacts"`
}

type appPreparedEntrypointBinding struct {
	specID       string
	resolved     *ResolvedFunction
	exportIR     *ir.Function
	source       []byte
	canonicalIR  []byte
	spec         []byte
	domainBytes  []byte
	domain       appSemanticDomain
	sourceSHA    [sha256.Size]byte
	canonicalSHA [sha256.Size]byte
	specSHA      [sha256.Size]byte
	domainSHA    [sha256.Size]byte
	constant     int64
	metadata     appOwnedSpecMetadata
}

type appEntrypointManifestOperations struct {
	intSize        int
	readFile       func(string) ([]byte, error)
	exportConstant func(*ir.Function, string, int64) ([]byte, error)
	mkdirTemp      func(string, string) (string, error)
	chmod          func(string, os.FileMode) error
	writeFile      func(string, []byte, os.FileMode) error
	stat           func(string) (os.FileInfo, error)
	removeAll      func(string) error
}

func appEntrypointManifestOperationsForProduction() appEntrypointManifestOperations {
	return appEntrypointManifestOperations{
		intSize:        strconv.IntSize,
		readFile:       readManifestRegularFile,
		exportConstant: leanexport.ExportSigned64GeqConstant,
		mkdirTemp:      os.MkdirTemp,
		chmod:          os.Chmod,
		writeFile:      writeAppEntrypointArtifact,
		stat:           os.Stat,
		removeAll:      os.RemoveAll,
	}
}

// appSemanticDomainJSON returns the exact canonical domain bytes pinned by
// appEntrypointBinding.DomainSHA256. There is no trailing newline.
func appSemanticDomainJSON(domain appSemanticDomain) ([]byte, error) {
	return json.Marshal(domain)
}

// appSemanticDomainDigest is shared with the binding layer so it can pin the
// same bytes before manifest generation.
func appSemanticDomainDigest(domain appSemanticDomain) [sha256.Size]byte {
	data, _ := json.Marshal(domain)
	return sha256.Sum256(data)
}

func prepareAppEntrypointBinding(binding *appEntrypointBinding, operations appEntrypointManifestOperations) (*appPreparedEntrypointBinding, error) {
	if binding == nil {
		return nil, fmt.Errorf("app entrypoint binding is nil")
	}
	if operations.intSize != 64 {
		return nil, fmt.Errorf("app manifest requires strconv.IntSize == 64, got %d", operations.intSize)
	}
	if operations.readFile == nil {
		return nil, fmt.Errorf("app manifest source reader is nil")
	}
	if !bytes.Equal(binding.SpecBytes, []byte(binding.Spec.SpecFile)) {
		return nil, fmt.Errorf("cached spec bytes differ from SpecFile text")
	}
	metadata, err := authenticateAppOwnedSpec(binding.Spec, binding.SpecBytes)
	if err != nil {
		return nil, fmt.Errorf("authenticate app specification: %w", err)
	}
	if binding.SpecificationDeclaration != metadata.specificationDeclaration ||
		binding.ImplementationDeclaration != metadata.implementationDeclaration ||
		binding.ProofDeclaration != metadata.proofDeclaration || binding.Domain != metadata.domain {
		return nil, fmt.Errorf("binding declarations or domain differ from the authenticated spec")
	}
	domainBytes, err := appSemanticDomainJSON(binding.Domain)
	if err != nil {
		return nil, fmt.Errorf("encode app semantic domain: %w", err)
	}
	domainSHA := sha256.Sum256(domainBytes)
	if binding.DomainSHA256 != domainSHA {
		return nil, fmt.Errorf("app semantic domain hash is stale or tampered")
	}
	if err := validateAppOwnedResolvedFunction(binding.Implementation, binding.Resolved, metadata); err != nil {
		return nil, fmt.Errorf("revalidate app source/SSA binding: %w", err)
	}
	if binding.Resolved.Package.Name == "" || binding.Resolved.IR.Name == "" {
		return nil, fmt.Errorf("resolved app package or function name is empty")
	}
	sourceBytes, err := operations.readFile(binding.Resolved.IR.Source.Path)
	if err != nil {
		return nil, fmt.Errorf("read bound Go source without following links: %w", err)
	}
	sourceSHA := sha256.Sum256(sourceBytes)
	if len(sourceBytes) == 0 || sourceSHA != binding.Resolved.IR.Source.SHA256 {
		return nil, fmt.Errorf("bound Go source is empty, stale, or tampered")
	}
	canonicalIR, constant, err := appCanonicalSupportedIRFromFunction(binding.Resolved.IR, metadata.constant)
	if err != nil {
		return nil, fmt.Errorf("canonicalize app supported IR: %w", err)
	}
	exportIR, err := cloneAppSupportedIR(binding.Resolved.IR)
	if err != nil {
		return nil, fmt.Errorf("snapshot app supported IR: %w", err)
	}
	clonedCanonical, clonedConstant, err := appCanonicalSupportedIRFromFunction(exportIR, metadata.constant)
	if err != nil || clonedConstant != constant || !bytes.Equal(canonicalIR, clonedCanonical) {
		return nil, fmt.Errorf("IR snapshot differs from authenticated source/SSA evidence")
	}
	return &appPreparedEntrypointBinding{
		specID:       binding.Spec.ID,
		resolved:     binding.Resolved,
		exportIR:     exportIR,
		source:       append([]byte(nil), sourceBytes...),
		canonicalIR:  append([]byte(nil), canonicalIR...),
		spec:         append([]byte(nil), binding.SpecBytes...),
		domainBytes:  append([]byte(nil), domainBytes...),
		domain:       binding.Domain,
		sourceSHA:    sourceSHA,
		canonicalSHA: sha256.Sum256(canonicalIR),
		specSHA:      sha256.Sum256(binding.SpecBytes),
		domainSHA:    domainSHA,
		constant:     constant,
		metadata:     metadata,
	}, nil
}

// appCanonicalSupportedIRFromFunction is the app-owned counterpart of the
// fixed RestartCap canonicalization. It accepts the authenticated spec constant
// rather than the fixed RestartCap constant 3, while retaining role-based
// canonical JSON independent of value/instruction slice order within the
// validated two-instruction shape.
func appCanonicalSupportedIRFromFunction(function *ir.Function, constant int64) ([]byte, int64, error) {
	if err := validateAppOwnedSupportedIR(function, constant); err != nil {
		return nil, 0, err
	}
	if len(function.Entry.Successors) != 0 {
		return nil, 0, fmt.Errorf("supported app IR entry must not have successors")
	}
	var parameter, constantValue, result *ir.Value
	for _, value := range function.Values {
		switch value.Kind {
		case ir.ValueParameter:
			parameter = value
		case ir.ValueConstant:
			constantValue = value
		case ir.ValueInstruction:
			result = value
		}
	}
	geq := function.Entry.Instructions[0]
	ret := function.Entry.Instructions[1]
	canonicalValue := func(value *ir.Value) restartCapCanonicalValue {
		canonical := restartCapCanonicalValue{ID: string(value.ID), Kind: value.Kind.String(), Type: value.Type.String()}
		if value.Constant != nil {
			canonical.Payload = &restartCapCanonicalConstant{Type: value.Constant.Type.String(), Int: strconv.FormatInt(value.Constant.Int, 10)}
		}
		return canonical
	}
	canonical := &restartCapCanonicalSupportedIR{
		Shape: appEntrypointCanonicalIRShape,
		Function: restartCapCanonicalFunction{
			ID: function.ID, PackagePath: function.PackagePath, Name: function.Name,
			Signature: restartCapManifestSignature{
				Params: []string{function.Signature.Params[0].String()}, Results: []string{function.Signature.Results[0].String()},
			},
			SourceSHA256: restartCapHashHex(function.Source.SHA256),
		},
		Block:     restartCapCanonicalBlock{ID: string(function.Entry.ID)},
		Parameter: canonicalValue(parameter),
		Constant:  canonicalValue(constantValue),
		Result:    canonicalValue(result),
		Geq: restartCapCanonicalGeq{
			Op: string(geq.Op), ResultID: string(geq.Result.ID),
			OperandIDs: []string{string(geq.Operands[0].ID), string(geq.Operands[1].ID)},
		},
		Return: restartCapCanonicalReturn{Op: string(ret.Op), ResultID: string(ret.Operands[0].ID)},
	}
	encoded, err := json.Marshal(canonical)
	if err != nil {
		return nil, 0, err
	}
	return encoded, constantValue.Constant.Int, nil
}

// cloneAppSupportedIR gives the exporter a private IR snapshot. The supported
// shape has no phi or block edges, so all pointer roles can be copied exactly.
func cloneAppSupportedIR(function *ir.Function) (*ir.Function, error) {
	if function == nil || len(function.Values) == 0 || len(function.Blocks) != 1 || function.Entry == nil || function.Entry != function.Blocks[0] {
		return nil, fmt.Errorf("invalid supported app IR snapshot shape")
	}
	if len(function.Entry.Successors) != 0 || len(function.Entry.Instructions) != 2 {
		return nil, fmt.Errorf("unsupported app IR edges or instruction count")
	}
	cloned := *function
	cloned.Signature.Params = append([]ir.Type(nil), function.Signature.Params...)
	cloned.Signature.Results = append([]ir.Type(nil), function.Signature.Results...)
	cloned.Values = make([]*ir.Value, len(function.Values))
	values := make(map[*ir.Value]*ir.Value, len(function.Values))
	for index, value := range function.Values {
		if value == nil {
			return nil, fmt.Errorf("nil app IR value")
		}
		copyValue := *value
		if value.Constant != nil {
			constant := *value.Constant
			copyValue.Constant = &constant
		}
		cloned.Values[index] = &copyValue
		values[value] = &copyValue
	}
	oldBlock := function.Entry
	newBlock := &ir.Block{ID: oldBlock.ID}
	cloned.Blocks = []*ir.Block{newBlock}
	cloned.Entry = newBlock
	newBlock.Instructions = make([]*ir.Instruction, len(oldBlock.Instructions))
	for index, instruction := range oldBlock.Instructions {
		if instruction == nil || instruction.Phi != nil {
			return nil, fmt.Errorf("unsupported app IR instruction or phi")
		}
		copyInstruction := *instruction
		copyInstruction.Operands = make([]*ir.Value, len(instruction.Operands))
		for operandIndex, operand := range instruction.Operands {
			mapped := values[operand]
			if mapped == nil {
				return nil, fmt.Errorf("app IR operand is outside the registered values")
			}
			copyInstruction.Operands[operandIndex] = mapped
		}
		if instruction.Result != nil {
			mapped := values[instruction.Result]
			if mapped == nil {
				return nil, fmt.Errorf("app IR result is outside the registered values")
			}
			copyInstruction.Result = mapped
		}
		newBlock.Instructions[index] = &copyInstruction
	}
	return &cloned, nil
}

func expectedAppEntrypointImplementation(declaration string, constant int64) []byte {
	return []byte(fmt.Sprintf("def %s (arg0 : Int) : Bool :=\n  if arg0 >= (%d : Int) then true else false\n", declaration, constant))
}

func expectedAppEntrypointManifest(prepared *appPreparedEntrypointBinding, implementation []byte) appEntrypointManifest {
	return appEntrypointManifest{
		Schema:  appEntrypointManifestSchema,
		Version: appEntrypointManifestVersion,
		SpecID:  prepared.specID,
		Function: restartCapManifestFunction{
			ID: prepared.resolved.IR.ID, PackagePath: prepared.resolved.IR.PackagePath,
			PackageName: prepared.resolved.Package.Name, Name: prepared.resolved.IR.Name,
			Signature: restartCapManifestSignature{
				Params:  []string{prepared.resolved.IR.Signature.Params[0].String()},
				Results: []string{prepared.resolved.IR.Signature.Results[0].String()},
			},
		},
		Source: appEntrypointManifestSource{SHA256: restartCapHashHex(prepared.sourceSHA)},
		Hashes: appEntrypointManifestHashes{
			CanonicalIR: restartCapHashHex(prepared.canonicalSHA), Implementation: restartCapHashHex(sha256.Sum256(implementation)),
			Specification: restartCapHashHex(prepared.specSHA), Domain: restartCapHashHex(prepared.domainSHA),
		},
		Domain: prepared.domain, Constant: prepared.constant,
		Lowering: restartCapManifestLowering{
			Operation: appEntrypointLowering, Signed: true, Left: "arg0", Right: strconv.FormatInt(prepared.constant, 10), ResultType: "Bool",
			Body: fmt.Sprintf("if arg0 >= (%d : Int) then true else false", prepared.constant),
		},
		ImplementationDeclaration: prepared.metadata.implementationDeclaration,
		SpecificationDeclaration:  prepared.metadata.specificationDeclaration,
		ProofDeclaration:          prepared.metadata.proofDeclaration,
		Toolchain:                 PinnedLeanToolchain,
		TCB: restartCapManifestTCB{
			Resolver: restartCapManifestResolverTCB, Extractor: restartCapManifestExtractorTCB,
			ManifestGenerator: appEntrypointManifestGeneratorTCB, Exporter: appEntrypointExporterTCB,
			LeanToolchain: PinnedLeanToolchain, FormalSemantics: restartCapManifestSemanticsTCB, Runner: appEntrypointRunnerTCB,
		},
		Artifacts: appEntrypointManifestArtifacts{
			Manifest: appEntrypointManifestFilename, Source: appEntrypointSourceFilename, Specification: appEntrypointSpecFilename,
			Implementation: appEntrypointImplementationFilename, CanonicalIR: appEntrypointCanonicalIRFilename, Domain: appEntrypointDomainFilename,
		},
	}
}

func encodeAppEntrypointManifest(manifest appEntrypointManifest) ([]byte, error) {
	encoded, err := json.Marshal(manifest)
	if err != nil {
		return nil, err
	}
	return append(encoded, '\n'), nil
}

func decodeAppEntrypointManifestStrict(encoded []byte) (appEntrypointManifest, error) {
	var manifest appEntrypointManifest
	if len(encoded) == 0 || !utf8.Valid(encoded) {
		return manifest, fmt.Errorf("app manifest is empty or not UTF-8")
	}
	decoder := json.NewDecoder(bytes.NewReader(encoded))
	decoder.DisallowUnknownFields()
	if err := decoder.Decode(&manifest); err != nil {
		return manifest, fmt.Errorf("decode app manifest: %w", err)
	}
	var extra any
	if err := decoder.Decode(&extra); err != io.EOF {
		if err == nil {
			return manifest, fmt.Errorf("app manifest contains a trailing JSON value")
		}
		return manifest, fmt.Errorf("decode trailing app manifest data: %w", err)
	}
	return manifest, nil
}

func appEntrypointEvidenceFromPrepared(prepared *appPreparedEntrypointBinding, implementation, manifest []byte) appEntrypointEvidence {
	return appEntrypointEvidence{
		SpecID: prepared.specID, Source: append([]byte(nil), prepared.source...),
		CanonicalIR: append([]byte(nil), prepared.canonicalIR...), Spec: append([]byte(nil), prepared.spec...),
		DomainBytes: append([]byte(nil), prepared.domainBytes...), Implementation: append([]byte(nil), implementation...),
		Manifest: append([]byte(nil), manifest...), Domain: prepared.domain,
		SourceSHA256: prepared.sourceSHA, CanonicalIRSHA256: prepared.canonicalSHA, SpecSHA256: prepared.specSHA,
		DomainSHA256: prepared.domainSHA, ImplementationSHA256: sha256.Sum256(implementation), ManifestSHA256: sha256.Sum256(manifest),
		Lowering: appEntrypointLowering, Toolchain: PinnedLeanToolchain,
		TCB: appEntrypointTCB{
			FunctionResolution: restartCapManifestResolverTCB, SSAExtraction: restartCapManifestExtractorTCB,
			ManifestGeneration: appEntrypointManifestGeneratorTCB, Export: appEntrypointExporterTCB,
			LeanToolchain: PinnedLeanToolchain, LeanRunner: appEntrypointRunnerTCB,
		},
		Closure: []string{prepared.metadata.implementationDeclaration, prepared.metadata.specificationDeclaration, prepared.metadata.proofDeclaration},
	}
}

func appEntrypointArtifactNames() []string {
	return []string{
		appEntrypointSourceFilename, appEntrypointSpecFilename, appEntrypointImplementationFilename,
		appEntrypointCanonicalIRFilename, appEntrypointDomainFilename, appEntrypointManifestFilename,
	}
}

func writeAppEntrypointArtifact(path string, data []byte, mode os.FileMode) (retErr error) {
	if mode != 0o600 {
		return fmt.Errorf("app artifact mode must be exactly 0600")
	}
	file, err := os.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_EXCL, mode)
	if err != nil {
		return err
	}
	defer func() {
		if err := file.Close(); err != nil {
			retErr = errors.Join(retErr, err)
		}
	}()
	written, err := file.Write(data)
	if err != nil {
		return err
	}
	if written != len(data) {
		return io.ErrShortWrite
	}
	return nil
}

// appEntrypointManifestSession owns one private ephemeral artifact directory.
// Its in-memory evidence is a template until the pinned runner returns audit
// evidence; no session method installs a verification result.
type appEntrypointManifestSession struct {
	mu         sync.Mutex
	dir        string
	data       []byte
	manifest   appEntrypointManifest
	evidence   appEntrypointEvidence
	artifacts  map[string][]byte
	function   *ResolvedFunction
	constant   int64
	operations appEntrypointManifestOperations
	closed     bool
	closeErr   error
}

func newAppEntrypointManifestSession(binding *appEntrypointBinding, tempParent string) (*appEntrypointManifestSession, error) {
	return newAppEntrypointManifestSessionWithOperations(binding, tempParent, appEntrypointManifestOperationsForProduction())
}

func newAppEntrypointManifestSessionWithOperations(binding *appEntrypointBinding, tempParent string, operations appEntrypointManifestOperations) (session *appEntrypointManifestSession, retErr error) {
	var dir string
	defer func() {
		if recovered := recover(); recovered != nil {
			session = nil
			retErr = fmt.Errorf("app manifest generation panic: %v", recovered)
		}
		if retErr != nil {
			session = nil
			if dir != "" && operations.removeAll != nil {
				if err := operations.removeAll(dir); err != nil {
					retErr = errors.Join(retErr, fmt.Errorf("cleanup app manifest directory: %w", err))
				}
			}
		}
	}()
	if operations.intSize == 0 || operations.readFile == nil || operations.exportConstant == nil ||
		operations.mkdirTemp == nil || operations.chmod == nil || operations.writeFile == nil ||
		operations.stat == nil || operations.removeAll == nil {
		return nil, fmt.Errorf("app manifest operations are incomplete")
	}
	prepared, err := prepareAppEntrypointBinding(binding, operations)
	if err != nil {
		return nil, err
	}
	implementation, err := operations.exportConstant(prepared.exportIR, prepared.metadata.implementationDeclaration, prepared.constant)
	if err != nil {
		return nil, fmt.Errorf("export authenticated app implementation: %w", err)
	}
	if !bytes.Equal(implementation, expectedAppEntrypointImplementation(prepared.metadata.implementationDeclaration, prepared.constant)) ||
		!utf8ValidLeanSource(implementation) || rejectExistingAxiomCommands(implementation) != nil {
		return nil, fmt.Errorf("exported app implementation is not the exact authenticated lowering")
	}
	manifest := expectedAppEntrypointManifest(prepared, implementation)
	manifestBytes, err := encodeAppEntrypointManifest(manifest)
	if err != nil {
		return nil, fmt.Errorf("encode app manifest: %w", err)
	}
	canonicalParent, err := manifestCanonicalTempParent(tempParent)
	if err != nil || canonicalParent != tempParent {
		if err == nil {
			err = fmt.Errorf("temporary parent path is an alias")
		}
		return nil, fmt.Errorf("validate app temporary parent: %w", err)
	}
	dir, err = operations.mkdirTemp(canonicalParent, appEntrypointTempPattern)
	if err != nil {
		return nil, fmt.Errorf("create private app manifest directory: %w", err)
	}
	if dir == "" || !filepath.IsAbs(dir) || filepath.Clean(dir) != dir || filepath.Dir(dir) != canonicalParent {
		return nil, fmt.Errorf("app manifest directory is not a canonical child of the temporary parent")
	}
	if err := operations.chmod(dir, 0o700); err != nil {
		return nil, fmt.Errorf("set private app manifest directory mode: %w", err)
	}
	if canonicalDir, err := manifestCanonicalTempParent(dir); err != nil || canonicalDir != dir {
		if err == nil {
			err = fmt.Errorf("directory path is an alias")
		}
		return nil, fmt.Errorf("validate private app manifest directory: %w", err)
	}
	info, err := operations.stat(dir)
	if err != nil || !info.IsDir() || info.Mode().Perm() != 0o700 {
		if err == nil {
			err = fmt.Errorf("mode is not exactly 0700")
		}
		return nil, fmt.Errorf("inspect private app manifest directory: %w", err)
	}
	artifacts := map[string][]byte{
		appEntrypointSourceFilename: prepared.source, appEntrypointSpecFilename: prepared.spec,
		appEntrypointImplementationFilename: implementation, appEntrypointCanonicalIRFilename: prepared.canonicalIR,
		appEntrypointDomainFilename: prepared.domainBytes, appEntrypointManifestFilename: manifestBytes,
	}
	for _, name := range appEntrypointArtifactNames() {
		path := filepath.Join(dir, name)
		data := artifacts[name]
		if err := operations.writeFile(path, data, 0o600); err != nil {
			return nil, fmt.Errorf("write app artifact %s: %w", name, err)
		}
		info, err := operations.stat(path)
		if err != nil || !info.Mode().IsRegular() || info.Mode().Perm() != 0o600 || info.Size() != int64(len(data)) {
			if err == nil {
				err = fmt.Errorf("artifact identity or mode differs from 0600 regular file")
			}
			return nil, fmt.Errorf("inspect app artifact %s: %w", name, err)
		}
		actual, err := operations.readFile(path)
		if err != nil || !bytes.Equal(actual, data) {
			if err == nil {
				err = fmt.Errorf("readback bytes differ")
			}
			return nil, fmt.Errorf("authenticate app artifact %s: %w", name, err)
		}
	}
	decoded, err := decodeAppEntrypointManifestStrict(artifacts[appEntrypointManifestFilename])
	if err != nil || !reflect.DeepEqual(decoded, manifest) {
		if err == nil {
			err = fmt.Errorf("decoded manifest differs from generated manifest")
		}
		return nil, err
	}
	evidence := appEntrypointEvidenceFromPrepared(prepared, implementation, manifestBytes)
	session = &appEntrypointManifestSession{
		dir: dir, data: append([]byte(nil), manifestBytes...), manifest: manifest, evidence: evidence,
		artifacts: artifacts, constant: prepared.constant, operations: operations,
		function: &ResolvedFunction{Package: prepared.resolved.Package, Function: prepared.resolved.Function, IR: prepared.exportIR},
	}
	for name, data := range artifacts {
		session.artifacts[name] = append([]byte(nil), data...)
	}
	return session, nil
}

func (session *appEntrypointManifestSession) Bytes() ([]byte, error) {
	if session == nil {
		return nil, fmt.Errorf("app manifest session is nil")
	}
	session.mu.Lock()
	defer session.mu.Unlock()
	if session.closed {
		return nil, fmt.Errorf("app manifest session is closed")
	}
	return append([]byte(nil), session.data...), nil
}

func (session *appEntrypointManifestSession) Manifest() (*appEntrypointManifest, error) {
	if session == nil {
		return nil, fmt.Errorf("app manifest session is nil")
	}
	session.mu.Lock()
	defer session.mu.Unlock()
	if session.closed {
		return nil, fmt.Errorf("app manifest session is closed")
	}
	manifest, err := decodeAppEntrypointManifestStrict(session.data)
	if err != nil || !reflect.DeepEqual(manifest, session.manifest) {
		if err == nil {
			err = fmt.Errorf("in-memory manifest differs from authenticated session manifest")
		}
		return nil, err
	}
	return &manifest, nil
}

// Authenticate revalidates the supplied function, source, spec, domain and IR;
// re-exports the implementation; and compares every on-disk artifact byte for
// byte with the original session. It never follows artifact symlinks in
// production and returns an independent evidence copy.
func (session *appEntrypointManifestSession) Authenticate(binding *appEntrypointBinding) (appEntrypointEvidence, error) {
	if session == nil {
		return appEntrypointEvidence{}, fmt.Errorf("app manifest session is nil")
	}
	session.mu.Lock()
	defer session.mu.Unlock()
	if session.closed {
		return appEntrypointEvidence{}, fmt.Errorf("app manifest session is closed")
	}
	prepared, err := prepareAppEntrypointBinding(binding, session.operations)
	if err != nil {
		return appEntrypointEvidence{}, err
	}
	implementation, err := session.operations.exportConstant(prepared.exportIR, prepared.metadata.implementationDeclaration, prepared.constant)
	if err != nil {
		return appEntrypointEvidence{}, fmt.Errorf("re-export app implementation during authentication: %w", err)
	}
	if !bytes.Equal(implementation, expectedAppEntrypointImplementation(prepared.metadata.implementationDeclaration, prepared.constant)) {
		return appEntrypointEvidence{}, fmt.Errorf("re-exported app implementation differs from the approved lowering")
	}
	manifest := expectedAppEntrypointManifest(prepared, implementation)
	manifestBytes, err := encodeAppEntrypointManifest(manifest)
	if err != nil || !reflect.DeepEqual(manifest, session.manifest) || !bytes.Equal(manifestBytes, session.data) {
		if err == nil {
			err = fmt.Errorf("revalidated manifest differs from the session")
		}
		return appEntrypointEvidence{}, err
	}
	expectedEvidence := appEntrypointEvidenceFromPrepared(prepared, implementation, manifestBytes)
	if !reflect.DeepEqual(expectedEvidence, session.evidence) {
		return appEntrypointEvidence{}, fmt.Errorf("revalidated source/spec/domain/hash evidence differs from the session")
	}
	for _, name := range appEntrypointArtifactNames() {
		actual, err := session.operations.readFile(filepath.Join(session.dir, name))
		if err != nil {
			return appEntrypointEvidence{}, fmt.Errorf("read app artifact %s without following links: %w", name, err)
		}
		if !bytes.Equal(actual, session.artifacts[name]) {
			return appEntrypointEvidence{}, fmt.Errorf("app artifact %s is stale or tampered", name)
		}
	}
	return cloneAppEntrypointEvidence(session.evidence), nil
}

func (session *appEntrypointManifestSession) Close() error {
	if session == nil {
		return nil
	}
	session.mu.Lock()
	defer session.mu.Unlock()
	if session.closed {
		return session.closeErr
	}
	session.closed = true
	if session.operations.removeAll == nil {
		session.closeErr = fmt.Errorf("app manifest cleanup operation is nil")
	} else if err := session.operations.removeAll(session.dir); err != nil {
		session.closeErr = fmt.Errorf("remove private app manifest directory: %w", err)
	}
	return session.closeErr
}

// runnerMetadataLocked constructs U4's runner request from authenticated
// evidence. The caller holds session.mu for the complete runner execution.
func (session *appEntrypointManifestSession) runnerMetadataLocked(evidence appEntrypointEvidence) signed64GeqRunnerMetadata {
	return signed64GeqRunnerMetadata{
		SpecID: evidence.SpecID, Function: session.function,
		Source: append([]byte(nil), evidence.Source...), CanonicalIR: append([]byte(nil), evidence.CanonicalIR...),
		Spec: append([]byte(nil), evidence.Spec...), DomainBytes: append([]byte(nil), evidence.DomainBytes...),
		Implementation: append([]byte(nil), evidence.Implementation...), Manifest: append([]byte(nil), evidence.Manifest...),
		Domain: signed64GeqRunnerDomain{
			GoType: evidence.Domain.GoType, LeanType: evidence.Domain.LeanType, Representation: evidence.Domain.Representation,
			Width: evidence.Domain.Width, Signed: evidence.Domain.Signed, Min: evidence.Domain.Min, Max: evidence.Domain.Max,
		},
		SourceSHA256: evidence.SourceSHA256, CanonicalIRSHA256: evidence.CanonicalIRSHA256, SpecSHA256: evidence.SpecSHA256,
		DomainSHA256: evidence.DomainSHA256, ImplementationSHA256: evidence.ImplementationSHA256, ManifestSHA256: evidence.ManifestSHA256,
		Constant: session.constant, ImplementationDeclaration: session.manifest.ImplementationDeclaration,
		SpecificationDeclaration: session.manifest.SpecificationDeclaration, ProofDeclaration: session.manifest.ProofDeclaration,
	}
}

func cloneAppEntrypointEvidence(evidence appEntrypointEvidence) appEntrypointEvidence {
	evidence.Source = append([]byte(nil), evidence.Source...)
	evidence.CanonicalIR = append([]byte(nil), evidence.CanonicalIR...)
	evidence.Spec = append([]byte(nil), evidence.Spec...)
	evidence.DomainBytes = append([]byte(nil), evidence.DomainBytes...)
	evidence.Implementation = append([]byte(nil), evidence.Implementation...)
	evidence.Manifest = append([]byte(nil), evidence.Manifest...)
	evidence.AuditStdout = append([]byte(nil), evidence.AuditStdout...)
	evidence.AuditStderr = append([]byte(nil), evidence.AuditStderr...)
	evidence.Closure = append([]string(nil), evidence.Closure...)
	evidence.TCB.StandardAxioms = append([]string(nil), evidence.TCB.StandardAxioms...)
	evidence.TCB.ObservedStandardAxioms = append([]string(nil), evidence.TCB.ObservedStandardAxioms...)
	if evidence.Axioms != nil {
		evidence.Axioms = make(map[string][]string, len(evidence.Axioms))
		for declaration, axioms := range evidence.Axioms {
			evidence.Axioms[declaration] = append([]string(nil), axioms...)
		}
	}
	return evidence
}
