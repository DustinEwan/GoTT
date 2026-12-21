// Package fixtures loads strictly validated textual TT fixtures.
package fixtures

import (
	"bytes"
	"crypto/sha256"
	"crypto/subtle"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"os"
	"path"
	"slices"
	"strings"
	"unicode/utf8"

	"github.com/DustinEwan/GoTT/internal/tt"
)

const (
	// JSONSchemaV1 is the only accepted textual-fixture schema version.
	JSONSchemaV1 = "gott-textual-fixture/v1"
	// SupportedSubsetV1 is the only accepted supported-subset declaration.
	SupportedSubsetV1 = "tt-bool/const-var-if/proof-refl-cases/v1"

	textualProofID       = "GoTT-TEXTUAL-FIXTURE-001"
	underlyingProofID    = "GoTT-BRANCH-TOGGLE-001"
	branchEntrypoint     = "github.com/DustinEwan/GoTT/examples/branch.Toggle"
	branchSignature      = "(bool, bool) -> bool"
	branchSource         = "examples/branch/branch.go"
	branchSourceSHA256   = "c0559376d85c318cf6e5a12c05d0f65cbb57dd398814ccf0db974f6f38b9f450"
	branchClassification = "textual-fixture-tt-model-only"

	maxFixtureDepth = 1000
)

var (
	// ErrIntegrity reports an artifact that could not be verified against the
	// caller's expected SHA-256 pin.
	ErrIntegrity = errors.New("textual fixture integrity verification failed")
	// ErrMalformed reports invalid JSON, schema structure, metadata, or proof
	// shape. It also reports malformed expected hashes.
	ErrMalformed = errors.New("malformed textual fixture")
	// ErrUnsupported reports an unknown schema/subset version or a term or
	// proof construct outside SupportedSubsetV1.
	ErrUnsupported = errors.New("unsupported textual fixture")
)

var (
	branchParameters = []string{"condition", "value"}
	reviewedTCB      = []string{
		"Go toolchain and go test harness",
		"internal/fixtures strict JSON, integrity, metadata, and subset validation",
		"internal/tt static term and proof checking",
		"internal/tt Boolean evaluation as a test oracle only",
		"internal/proofs/branch independent ToggleTerm",
		"exact pinned source and textual fixture test artifacts",
	}
)

// FixtureMetadata is the pinned trust and identity metadata for a fixture.
type FixtureMetadata struct {
	ProofID           string
	UnderlyingProofID string
	Entrypoint        string
	Signature         string
	Source            string
	SourceSHA256      string
	Parameters        []string
	Classification    string
	TCB               []string
}

// Fixture is a validated textual TT model and proof. ExpectedTerm and Proof
// are newly constructed tt values; loading never substitutes the corresponding
// Go proof-package values.
type Fixture struct {
	Schema          string
	SupportedSubset string
	Metadata        FixtureMetadata
	ExpectedTerm    tt.Term
	Proof           tt.Proof
}

// VerifyFile verifies the exact bytes at path against expectedSHA256. The
// expected hash must be 64 lowercase hexadecimal digits. Read errors, including
// fs.ErrNotExist, are wrapped together with ErrIntegrity.
func VerifyFile(path string, expectedSHA256 string) error {
	_, err := readVerified(path, expectedSHA256)
	return err
}

// Load verifies and parses path. On every error it returns a nil fixture. The
// bytes that are hashed are the same bytes that are parsed, avoiding a
// verify-then-reparse time-of-check/time-of-use gap.
func Load(path string, expectedSHA256 string) (*Fixture, error) {
	contents, err := readVerified(path, expectedSHA256)
	if err != nil {
		return nil, err
	}
	value, err := decodeJSON(contents)
	if err != nil {
		return nil, fmt.Errorf("%w: %v", ErrMalformed, err)
	}
	fixture, err := parseFixture(value)
	if err != nil {
		return nil, err
	}
	return fixture, nil
}

func readVerified(filePath, expectedSHA256 string) ([]byte, error) {
	if !validSHA256(expectedSHA256) {
		return nil, fmt.Errorf("%w: expected SHA-256 must be 64 lowercase hexadecimal digits", ErrMalformed)
	}
	contents, err := os.ReadFile(filePath)
	if err != nil {
		return nil, fmt.Errorf("%w: read %q: %w", ErrIntegrity, filePath, err)
	}
	actual := sha256.Sum256(contents)
	actualHex := hex.EncodeToString(actual[:])
	if subtle.ConstantTimeCompare([]byte(actualHex), []byte(expectedSHA256)) != 1 {
		return nil, fmt.Errorf("%w: %q SHA-256 = %s, want %s", ErrIntegrity, filePath, actualHex, expectedSHA256)
	}
	return contents, nil
}

func validSHA256(value string) bool {
	if len(value) != sha256.Size*2 {
		return false
	}
	for _, character := range value {
		if (character < '0' || character > '9') && (character < 'a' || character > 'f') {
			return false
		}
	}
	return true
}

func parseFixture(value any) (*Fixture, error) {
	object, err := exactObject(value, "schema", "supported_subset", "metadata", "expected_term", "proof")
	if err != nil {
		return nil, err
	}
	schema, err := objectString(object, "schema")
	if err != nil {
		return nil, err
	}
	if schema != JSONSchemaV1 {
		return nil, fmt.Errorf("%w: schema %q", ErrUnsupported, schema)
	}
	subset, err := objectString(object, "supported_subset")
	if err != nil {
		return nil, err
	}
	if subset != SupportedSubsetV1 {
		return nil, fmt.Errorf("%w: supported subset %q", ErrUnsupported, subset)
	}
	metadata, err := parseMetadata(object["metadata"])
	if err != nil {
		return nil, err
	}
	expected, err := parseTerm(object["expected_term"], 0)
	if err != nil {
		return nil, err
	}
	proof, err := parseProof(object["proof"], 0)
	if err != nil {
		return nil, err
	}
	return &Fixture{
		Schema:          schema,
		SupportedSubset: subset,
		Metadata:        metadata,
		ExpectedTerm:    expected,
		Proof:           proof,
	}, nil
}

func parseMetadata(value any) (FixtureMetadata, error) {
	object, err := exactObject(value,
		"proof_id", "underlying_proof_id", "entrypoint", "signature", "source",
		"source_sha256", "parameters", "classification", "tcb",
	)
	if err != nil {
		return FixtureMetadata{}, err
	}
	metadata := FixtureMetadata{}
	stringFields := []struct {
		destination *string
		name        string
	}{
		{destination: &metadata.ProofID, name: "proof_id"},
		{destination: &metadata.UnderlyingProofID, name: "underlying_proof_id"},
		{destination: &metadata.Entrypoint, name: "entrypoint"},
		{destination: &metadata.Signature, name: "signature"},
		{destination: &metadata.Source, name: "source"},
		{destination: &metadata.SourceSHA256, name: "source_sha256"},
		{destination: &metadata.Classification, name: "classification"},
	}
	for _, field := range stringFields {
		text, fieldErr := objectString(object, field.name)
		if fieldErr != nil {
			return FixtureMetadata{}, fieldErr
		}
		*field.destination = text
	}
	if !validSHA256(metadata.SourceSHA256) {
		return FixtureMetadata{}, fmt.Errorf("%w: metadata source_sha256 must be 64 lowercase hexadecimal digits", ErrMalformed)
	}
	if !safeRelativePath(metadata.Source) {
		return FixtureMetadata{}, fmt.Errorf("%w: unsafe metadata source path %q", ErrMalformed, metadata.Source)
	}
	parameters, err := objectStringArray(object, "parameters")
	if err != nil {
		return FixtureMetadata{}, err
	}
	if !slices.Equal(parameters, branchParameters) {
		return FixtureMetadata{}, fmt.Errorf("%w: parameters = %q, want %q", ErrMalformed, parameters, branchParameters)
	}
	tcb, err := objectStringArray(object, "tcb")
	if err != nil {
		return FixtureMetadata{}, err
	}
	if len(tcb) == 0 {
		return FixtureMetadata{}, fmt.Errorf("%w: TCB list is empty", ErrMalformed)
	}
	seenTCB := make(map[string]struct{}, len(tcb))
	for _, component := range tcb {
		if component == "" {
			return FixtureMetadata{}, fmt.Errorf("%w: TCB contains an empty component", ErrMalformed)
		}
		if _, duplicate := seenTCB[component]; duplicate {
			return FixtureMetadata{}, fmt.Errorf("%w: duplicate TCB component %q", ErrMalformed, component)
		}
		seenTCB[component] = struct{}{}
	}

	// These values form the reviewed trust profile for this schema instance.
	// A caller-supplied, recomputed artifact hash must not legitimize changed
	// identity, source, classification, or TCB metadata.
	if metadata.ProofID != textualProofID || metadata.UnderlyingProofID != underlyingProofID ||
		metadata.Entrypoint != branchEntrypoint || metadata.Signature != branchSignature ||
		metadata.Source != branchSource || metadata.SourceSHA256 != branchSourceSHA256 ||
		metadata.Classification != branchClassification || !slices.Equal(tcb, reviewedTCB) {
		return FixtureMetadata{}, fmt.Errorf("%w: metadata does not match the reviewed branch fixture profile", ErrMalformed)
	}
	metadata.Parameters = slices.Clone(parameters)
	metadata.TCB = slices.Clone(tcb)
	return metadata, nil
}

func safeRelativePath(value string) bool {
	if value == "" || path.IsAbs(value) || strings.ContainsAny(value, "\\\x00") ||
		(len(value) >= 2 && value[1] == ':') {
		return false
	}
	for _, character := range value {
		if character < 0x20 || character == 0x7f {
			return false
		}
	}
	if path.Clean(value) != value || value == "." || value == ".." || strings.HasPrefix(value, "../") {
		return false
	}
	return true
}

func parseTerm(value any, depth int) (tt.Term, error) {
	if depth > maxFixtureDepth {
		return nil, fmt.Errorf("%w: excessive term nesting", ErrMalformed)
	}
	object, ok := value.(map[string]any)
	if !ok {
		return nil, fmt.Errorf("%w: term must be an object", ErrMalformed)
	}
	kindValue, exists := object["kind"]
	if !exists {
		return nil, fmt.Errorf("%w: term is missing kind", ErrMalformed)
	}
	kind, ok := kindValue.(string)
	if !ok {
		return nil, fmt.Errorf("%w: term kind must be a string", ErrMalformed)
	}
	switch kind {
	case "bool":
		object, err := exactObject(value, "kind", "value")
		if err != nil {
			return nil, err
		}
		boolean, ok := object["value"].(bool)
		if !ok {
			return nil, fmt.Errorf("%w: Boolean term value must be a Boolean", ErrMalformed)
		}
		return tt.BoolConst{Value: boolean}, nil
	case "var":
		object, err := exactObject(value, "kind", "name")
		if err != nil {
			return nil, err
		}
		name, err := objectString(object, "name")
		if err != nil {
			return nil, err
		}
		if name == "" {
			return nil, fmt.Errorf("%w: variable name is empty", ErrMalformed)
		}
		return tt.Var{Name: name}, nil
	case "if":
		object, err := exactObject(value, "kind", "condition", "then", "else")
		if err != nil {
			return nil, err
		}
		condition, err := parseTerm(object["condition"], depth+1)
		if err != nil {
			return nil, err
		}
		thenTerm, err := parseTerm(object["then"], depth+1)
		if err != nil {
			return nil, err
		}
		elseTerm, err := parseTerm(object["else"], depth+1)
		if err != nil {
			return nil, err
		}
		return tt.If{Condition: condition, Then: thenTerm, Else: elseTerm}, nil
	case "unit", "fun", "app", "eq", "int":
		return nil, fmt.Errorf("%w: term construct %q", ErrUnsupported, kind)
	default:
		return nil, fmt.Errorf("%w: term construct %q", ErrUnsupported, kind)
	}
}

func parseProof(value any, depth int) (tt.Proof, error) {
	if depth > maxFixtureDepth {
		return tt.Proof{}, fmt.Errorf("%w: excessive proof nesting", ErrMalformed)
	}
	object, ok := value.(map[string]any)
	if !ok {
		return tt.Proof{}, fmt.Errorf("%w: proof must be an object", ErrMalformed)
	}
	kindValue, exists := object["kind"]
	if !exists {
		return tt.Proof{}, fmt.Errorf("%w: proof is missing kind", ErrMalformed)
	}
	kind, ok := kindValue.(string)
	if !ok {
		return tt.Proof{}, fmt.Errorf("%w: proof kind must be a string", ErrMalformed)
	}
	switch kind {
	case "refl":
		if _, err := exactObject(value, "kind"); err != nil {
			return tt.Proof{}, err
		}
		return tt.Proof{Kind: tt.ProofRefl}, nil
	case "cases":
		object, err := exactObject(value, "kind", "variable", "cases")
		if err != nil {
			return tt.Proof{}, err
		}
		variable, err := objectString(object, "variable")
		if err != nil {
			return tt.Proof{}, err
		}
		if variable == "" {
			return tt.Proof{}, fmt.Errorf("%w: case-split variable is empty", ErrMalformed)
		}
		caseValues, ok := object["cases"].([]any)
		if !ok {
			return tt.Proof{}, fmt.Errorf("%w: proof cases must be an array", ErrMalformed)
		}
		if len(caseValues) != 2 {
			return tt.Proof{}, fmt.Errorf("%w: Boolean proof needs exactly two cases", ErrMalformed)
		}
		proof := tt.Proof{Kind: tt.ProofCases, Variable: variable, Cases: make([]tt.ProofCase, 2)}
		for index, caseValue := range caseValues {
			caseObject, err := exactObject(caseValue, "value", "proof")
			if err != nil {
				return tt.Proof{}, err
			}
			boolean, ok := caseObject["value"].(bool)
			if !ok {
				return tt.Proof{}, fmt.Errorf("%w: proof case value must be a Boolean", ErrMalformed)
			}
			// Canonical order is exactly false followed by true. This also
			// rejects duplicate and missing Boolean cases.
			if boolean != (index == 1) {
				return tt.Proof{}, fmt.Errorf("%w: Boolean cases must be in false,true canonical order", ErrMalformed)
			}
			caseProof, err := parseProof(caseObject["proof"], depth+1)
			if err != nil {
				return tt.Proof{}, err
			}
			proof.Cases[index] = tt.ProofCase{Value: boolean, Proof: caseProof}
		}
		return proof, nil
	case "int":
		return tt.Proof{}, fmt.Errorf("%w: proof construct %q", ErrUnsupported, kind)
	default:
		return tt.Proof{}, fmt.Errorf("%w: proof construct %q", ErrUnsupported, kind)
	}
}

func exactObject(value any, fields ...string) (map[string]any, error) {
	object, ok := value.(map[string]any)
	if !ok {
		return nil, fmt.Errorf("%w: expected an object", ErrMalformed)
	}
	allowed := make(map[string]struct{}, len(fields))
	for _, field := range fields {
		allowed[field] = struct{}{}
	}
	for field := range object {
		if _, ok := allowed[field]; !ok {
			return nil, fmt.Errorf("%w: unknown field %q", ErrMalformed, field)
		}
	}
	for _, field := range fields {
		if _, ok := object[field]; !ok {
			return nil, fmt.Errorf("%w: missing field %q", ErrMalformed, field)
		}
	}
	return object, nil
}

func objectString(object map[string]any, field string) (string, error) {
	value, ok := object[field].(string)
	if !ok {
		return "", fmt.Errorf("%w: field %q must be a string", ErrMalformed, field)
	}
	return value, nil
}

func objectStringArray(object map[string]any, field string) ([]string, error) {
	values, ok := object[field].([]any)
	if !ok {
		return nil, fmt.Errorf("%w: field %q must be an array of strings", ErrMalformed, field)
	}
	result := make([]string, len(values))
	for index, value := range values {
		text, ok := value.(string)
		if !ok {
			return nil, fmt.Errorf("%w: field %q index %d must be a string", ErrMalformed, field, index)
		}
		result[index] = text
	}
	return result, nil
}

// decodeJSON decodes one JSON value while rejecting duplicate object keys at
// every nesting level. encoding/json otherwise silently keeps the last value.
func decodeJSON(contents []byte) (any, error) {
	if !utf8.Valid(contents) {
		return nil, errors.New("invalid UTF-8")
	}
	decoder := json.NewDecoder(bytes.NewReader(contents))
	decoder.UseNumber()
	value, err := decodeJSONValue(decoder, 0)
	if err != nil {
		return nil, err
	}
	if _, err := decoder.Token(); err != io.EOF {
		if err == nil {
			return nil, errors.New("trailing JSON value")
		}
		return nil, fmt.Errorf("trailing data: %w", err)
	}
	return value, nil
}

func decodeJSONValue(decoder *json.Decoder, depth int) (any, error) {
	if depth > maxFixtureDepth {
		return nil, errors.New("excessive JSON nesting")
	}
	token, err := decoder.Token()
	if err != nil {
		return nil, err
	}
	delimiter, ok := token.(json.Delim)
	if !ok {
		return token, nil
	}
	switch delimiter {
	case '{':
		object := make(map[string]any)
		for decoder.More() {
			keyToken, err := decoder.Token()
			if err != nil {
				return nil, err
			}
			key, ok := keyToken.(string)
			if !ok {
				return nil, errors.New("object key is not a string")
			}
			if _, duplicate := object[key]; duplicate {
				return nil, fmt.Errorf("duplicate object key %q", key)
			}
			value, err := decodeJSONValue(decoder, depth+1)
			if err != nil {
				return nil, err
			}
			object[key] = value
		}
		if _, err := decoder.Token(); err != nil {
			return nil, err
		}
		return object, nil
	case '[':
		var array []any
		for decoder.More() {
			value, err := decodeJSONValue(decoder, depth+1)
			if err != nil {
				return nil, err
			}
			array = append(array, value)
		}
		if _, err := decoder.Token(); err != nil {
			return nil, err
		}
		return array, nil
	default:
		return nil, fmt.Errorf("unexpected JSON delimiter %q", delimiter)
	}
}
