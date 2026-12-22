package leanbridge

import (
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strconv"
	"sync"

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
	restartCapCanonicalIRSHA256      = "626332d9d071431fa7091f4d21c1b9d72f7af258e90c052124696e3cd1d30390"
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
