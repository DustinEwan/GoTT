package fixtures_test

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"io/fs"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/internal/fixtures"
	branchproof "github.com/DustinEwan/GoTT/internal/proofs/branch"
)

const branchTextualFixtureSHA256 = "9bd18f6b574d38694c93c5ce8c2257cf599b8192cdb6a6ec716b131098a9c48d"

func TestLoadValidBranchToggleFixture(t *testing.T) {
	fixturePath := branchFixturePath(t)
	if err := fixtures.VerifyFile(fixturePath, branchTextualFixtureSHA256); err != nil {
		t.Fatalf("VerifyFile() error = %v", err)
	}
	fixture, err := fixtures.Load(fixturePath, branchTextualFixtureSHA256)
	if err != nil {
		t.Fatalf("Load() error = %v", err)
	}
	if fixture == nil {
		t.Fatal("Load() returned a nil fixture without an error")
	}
	if fixtures.JSONSchemaV1 != "gott-textual-fixture/v1" {
		t.Errorf("JSONSchemaV1 = %q", fixtures.JSONSchemaV1)
	}
	if fixture.Schema != fixtures.JSONSchemaV1 {
		t.Errorf("schema = %q", fixture.Schema)
	}
	if fixtures.SupportedSubsetV1 != "tt-bool/const-var-if/proof-refl-cases/v1" {
		t.Errorf("SupportedSubsetV1 = %q", fixtures.SupportedSubsetV1)
	}
	if fixture.SupportedSubset != fixtures.SupportedSubsetV1 {
		t.Errorf("supported subset = %q", fixture.SupportedSubset)
	}
	wantMetadata := fixtures.FixtureMetadata{
		ProofID:           "GoTT-TEXTUAL-FIXTURE-001",
		UnderlyingProofID: "GoTT-BRANCH-TOGGLE-001",
		Entrypoint:        "github.com/DustinEwan/GoTT/examples/branch.Toggle",
		Signature:         "(bool, bool) -> bool",
		Source:            "examples/branch/branch.go",
		SourceSHA256:      "c0559376d85c318cf6e5a12c05d0f65cbb57dd398814ccf0db974f6f38b9f450",
		Parameters:        []string{"condition", "value"},
		Classification:    "textual-fixture-tt-model-only",
		TCB: []string{
			"Go toolchain and go test harness",
			"internal/fixtures strict JSON, integrity, metadata, and subset validation",
			"internal/tt static term and proof checking",
			"internal/tt Boolean evaluation as a test oracle only",
			"internal/proofs/branch independent ToggleTerm",
			"exact pinned source and textual fixture test artifacts",
		},
	}
	if !reflect.DeepEqual(fixture.Metadata, wantMetadata) {
		t.Errorf("metadata = %+v, want %+v", fixture.Metadata, wantMetadata)
	}
	if !reflect.DeepEqual(fixture.ExpectedTerm, branchproof.ExpectedTerm()) {
		t.Errorf("expected term = %#v, want independent branchproof.ExpectedTerm", fixture.ExpectedTerm)
	}
	if !reflect.DeepEqual(fixture.Proof, branchproof.ToggleCertificate()) {
		t.Errorf("proof = %#v, want branchproof.ToggleCertificate", fixture.Proof)
	}

	// Returned slices are copies, so caller mutation cannot change trust data
	// used by a later load.
	fixture.Metadata.Parameters[0] = "tampered"
	fixture.Metadata.TCB[0] = "tampered"
	reloaded, err := fixtures.Load(fixturePath, branchTextualFixtureSHA256)
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(reloaded.Metadata, wantMetadata) {
		t.Fatal("caller mutation changed subsequently loaded metadata")
	}
}

func TestLoadMissingFixtureWrapsNotExist(t *testing.T) {
	missing := filepath.Join(t.TempDir(), "missing.json")
	fixture, err := fixtures.Load(missing, branchTextualFixtureSHA256)
	if fixture != nil {
		t.Fatalf("Load() fixture = %+v, want nil", fixture)
	}
	if !errors.Is(err, fs.ErrNotExist) || !errors.Is(err, fixtures.ErrIntegrity) {
		t.Fatalf("Load() error = %v, want fs.ErrNotExist and ErrIntegrity", err)
	}
	if err := fixtures.VerifyFile(missing, branchTextualFixtureSHA256); !errors.Is(err, fs.ErrNotExist) || !errors.Is(err, fixtures.ErrIntegrity) {
		t.Fatalf("VerifyFile() error = %v, want fs.ErrNotExist and ErrIntegrity", err)
	}
}

func TestVerifyFileRejectsIntegrityAndStalePins(t *testing.T) {
	contents := readBranchFixture(t)
	contents = append(contents, '\n')
	path, actualHash := writeBranchFixture(t, contents)
	for name, pin := range map[string]string{
		"original pin after byte change": branchTextualFixtureSHA256,
		"stale all-zero pin":             strings.Repeat("0", 64),
	} {
		t.Run(name, func(t *testing.T) {
			fixture, err := fixtures.Load(path, pin)
			if fixture != nil {
				t.Fatalf("Load() fixture = %+v, want nil", fixture)
			}
			if !errors.Is(err, fixtures.ErrIntegrity) {
				t.Fatalf("Load() error = %v, want ErrIntegrity", err)
			}
			if err := fixtures.VerifyFile(path, pin); !errors.Is(err, fixtures.ErrIntegrity) {
				t.Fatalf("VerifyFile() error = %v, want ErrIntegrity", err)
			}
		})
	}
	// Sanity-check that the helper really produced a different, well-formed pin.
	if actualHash == branchTextualFixtureSHA256 {
		t.Fatal("integrity test artifact did not change its SHA-256")
	}
}

func TestLoadRejectsMalformedExpectedHashes(t *testing.T) {
	path := branchFixturePath(t)
	for _, hash := range []string{
		"", "abc", strings.Repeat("0", 63), strings.Repeat("0", 65),
		strings.Repeat("g", 64), strings.ToUpper(branchTextualFixtureSHA256),
	} {
		t.Run(hash, func(t *testing.T) {
			fixture, err := fixtures.Load(path, hash)
			if fixture != nil {
				t.Fatalf("Load() fixture = %+v, want nil", fixture)
			}
			if !errors.Is(err, fixtures.ErrMalformed) {
				t.Fatalf("Load() error = %v, want ErrMalformed", err)
			}
			if err := fixtures.VerifyFile(path, hash); !errors.Is(err, fixtures.ErrMalformed) {
				t.Fatalf("VerifyFile() error = %v, want ErrMalformed", err)
			}
		})
	}
}

func TestLoadRejectsInvalidTrailingAndDuplicateJSON(t *testing.T) {
	valid := string(readBranchFixture(t))
	duplicateTopLevel := strings.Replace(valid, "{\n", "{\n  \"schema\": \"gott-textual-fixture/v1\",\n", 1)
	duplicateMetadata := strings.Replace(valid,
		"    \"proof_id\": \"GoTT-TEXTUAL-FIXTURE-001\",",
		"    \"proof_id\": \"GoTT-TEXTUAL-FIXTURE-001\",\n    \"proof_id\": \"GoTT-TEXTUAL-FIXTURE-001\",", 1)
	tests := []struct {
		name     string
		contents string
	}{
		{name: "empty", contents: ""},
		{name: "invalid", contents: "{"},
		{name: "invalid UTF-8", contents: "{\"schema\":\"\xff\"}"},
		{name: "trailing object", contents: valid + "{}"},
		{name: "trailing scalar", contents: valid + "true"},
		{name: "trailing garbage", contents: valid + "garbage"},
		{name: "top-level array", contents: "[]"},
		{name: "null", contents: "null"},
		{name: "duplicate top-level key", contents: duplicateTopLevel},
		{name: "duplicate nested key", contents: duplicateMetadata},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			path, hash := writeBranchFixture(t, []byte(test.contents))
			requireFixtureLoadError(t, path, hash, fixtures.ErrMalformed)
		})
	}
}

func TestLoadRejectsUnknownMissingAndWronglyTypedFields(t *testing.T) {
	tests := []struct {
		name   string
		mutate func(map[string]any)
	}{
		{name: "unknown top-level field", mutate: func(root map[string]any) { root["unknown"] = true }},
		{name: "unknown metadata field", mutate: func(root map[string]any) { fixtureMetadata(t, root)["unknown"] = true }},
		{name: "unknown term field", mutate: func(root map[string]any) { fixtureExpected(t, root)["unknown"] = true }},
		{name: "unknown proof field", mutate: func(root map[string]any) { fixtureProof(t, root)["unknown"] = true }},
		{name: "unknown case field", mutate: func(root map[string]any) { fixtureProofCases(t, root)[0].(map[string]any)["unknown"] = true }},
		{name: "unknown refl field", mutate: func(root map[string]any) {
			fixtureInnerProofCases(t, root)[0].(map[string]any)["proof"].(map[string]any)["variable"] = ""
		}},
		{name: "missing schema", mutate: func(root map[string]any) { delete(root, "schema") }},
		{name: "missing subset", mutate: func(root map[string]any) { delete(root, "supported_subset") }},
		{name: "missing metadata", mutate: func(root map[string]any) { delete(root, "metadata") }},
		{name: "missing expected term", mutate: func(root map[string]any) { delete(root, "expected_term") }},
		{name: "missing proof", mutate: func(root map[string]any) { delete(root, "proof") }},
		{name: "missing metadata field", mutate: func(root map[string]any) { delete(fixtureMetadata(t, root), "proof_id") }},
		{name: "missing term field", mutate: func(root map[string]any) { delete(fixtureExpected(t, root), "condition") }},
		{name: "missing proof field", mutate: func(root map[string]any) { delete(fixtureProof(t, root), "variable") }},
		{name: "missing case field", mutate: func(root map[string]any) { delete(fixtureProofCases(t, root)[0].(map[string]any), "proof") }},
		{name: "wrong schema type", mutate: func(root map[string]any) { root["schema"] = 1 }},
		{name: "wrong subset type", mutate: func(root map[string]any) { root["supported_subset"] = true }},
		{name: "wrong metadata type", mutate: func(root map[string]any) { root["metadata"] = []any{} }},
		{name: "wrong expected type", mutate: func(root map[string]any) { root["expected_term"] = "if" }},
		{name: "wrong proof type", mutate: func(root map[string]any) { root["proof"] = false }},
		{name: "wrong term kind type", mutate: func(root map[string]any) { fixtureExpected(t, root)["kind"] = 1 }},
		{name: "wrong Boolean value type", mutate: func(root map[string]any) {
			fixtureExpected(t, root)["then"].(map[string]any)["then"].(map[string]any)["value"] = "false"
		}},
		{name: "wrong variable name type", mutate: func(root map[string]any) { fixtureExpected(t, root)["condition"].(map[string]any)["name"] = true }},
		{name: "wrong parameters type", mutate: func(root map[string]any) { fixtureMetadata(t, root)["parameters"] = "condition,value" }},
		{name: "wrong parameter element type", mutate: func(root map[string]any) { fixtureMetadata(t, root)["parameters"] = []any{"condition", 2} }},
		{name: "wrong TCB type", mutate: func(root map[string]any) { fixtureMetadata(t, root)["tcb"] = "tcB" }},
		{name: "wrong TCB element type", mutate: func(root map[string]any) { fixtureMetadata(t, root)["tcb"] = []any{1} }},
		{name: "wrong cases type", mutate: func(root map[string]any) { fixtureProof(t, root)["cases"] = map[string]any{} }},
		{name: "wrong case value type", mutate: func(root map[string]any) { fixtureProofCases(t, root)[0].(map[string]any)["value"] = 0 }},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			path, hash := mutateBranchFixture(t, test.mutate)
			requireFixtureLoadError(t, path, hash, fixtures.ErrMalformed)
		})
	}
}

func TestLoadRejectsMalformedParametersTCBAndProofShapes(t *testing.T) {
	tests := []struct {
		name   string
		mutate func(map[string]any)
	}{
		{name: "empty parameters", mutate: func(root map[string]any) { fixtureMetadata(t, root)["parameters"] = []any{} }},
		{name: "duplicate parameters", mutate: func(root map[string]any) { fixtureMetadata(t, root)["parameters"] = []any{"condition", "condition"} }},
		{name: "reversed parameters", mutate: func(root map[string]any) { fixtureMetadata(t, root)["parameters"] = []any{"value", "condition"} }},
		{name: "empty TCB", mutate: func(root map[string]any) { fixtureMetadata(t, root)["tcb"] = []any{} }},
		{name: "empty TCB component", mutate: func(root map[string]any) {
			fixtureMetadata(t, root)["tcb"] = []any{"", "component"}
		}},
		{name: "duplicate TCB component", mutate: func(root map[string]any) {
			fixtureMetadata(t, root)["tcb"] = []any{"component", "component"}
		}},
		{name: "malformed source hash", mutate: func(root map[string]any) { fixtureMetadata(t, root)["source_sha256"] = "ABC" }},
		{name: "uppercase source hash", mutate: func(root map[string]any) {
			fixtureMetadata(t, root)["source_sha256"] = strings.ToUpper(fixtureMetadata(t, root)["source_sha256"].(string))
		}},
		{name: "empty variable", mutate: func(root map[string]any) { fixtureExpected(t, root)["condition"].(map[string]any)["name"] = "" }},
		{name: "empty case variable", mutate: func(root map[string]any) { fixtureProof(t, root)["variable"] = "" }},
		{name: "missing case", mutate: func(root map[string]any) { fixtureProof(t, root)["cases"] = fixtureProof(t, root)["cases"].([]any)[:1] }},
		{name: "extra case", mutate: func(root map[string]any) {
			cases := fixtureProof(t, root)["cases"].([]any)
			fixtureProof(t, root)["cases"] = append(cases, cases[0])
		}},
		{name: "duplicate false case", mutate: func(root map[string]any) { fixtureProofCases(t, root)[1].(map[string]any)["value"] = false }},
		{name: "noncanonical case order", mutate: func(root map[string]any) {
			cases := fixtureProofCases(t, root)
			cases[0].(map[string]any)["value"] = true
			cases[1].(map[string]any)["value"] = false
		}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			path, hash := mutateBranchFixture(t, test.mutate)
			requireFixtureLoadError(t, path, hash, fixtures.ErrMalformed)
		})
	}
}

func TestLoadRejectsUnknownVersionsAndUnsupportedConstructs(t *testing.T) {
	tests := []struct {
		name   string
		mutate func(map[string]any)
	}{
		{name: "unknown schema", mutate: func(root map[string]any) { root["schema"] = "gott-textual-fixture/v2" }},
		{name: "unknown subset", mutate: func(root map[string]any) { root["supported_subset"] = "tt-all/v1" }},
	}
	for _, kind := range []string{"unit", "fun", "app", "eq", "int", "unknown"} {
		tests = append(tests, struct {
			name   string
			mutate func(map[string]any)
		}{
			name: "unsupported term " + kind,
			mutate: func(root map[string]any) {
				root["expected_term"] = map[string]any{"kind": kind}
			},
		})
	}
	for _, kind := range []string{"int", "unknown"} {
		tests = append(tests, struct {
			name   string
			mutate func(map[string]any)
		}{
			name: "unsupported proof " + kind,
			mutate: func(root map[string]any) {
				root["proof"] = map[string]any{"kind": kind}
			},
		})
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			path, hash := mutateBranchFixture(t, test.mutate)
			requireFixtureLoadError(t, path, hash, fixtures.ErrUnsupported)
		})
	}
}

func TestLoadRejectsExactMetadataTamperingWithRecomputedHash(t *testing.T) {
	differentHash := strings.Repeat("0", 64)
	tests := []struct {
		name   string
		mutate func(map[string]any)
	}{
		{name: "proof ID", mutate: func(root map[string]any) { fixtureMetadata(t, root)["proof_id"] = "GoTT-OTHER-001" }},
		{name: "underlying proof ID", mutate: func(root map[string]any) { fixtureMetadata(t, root)["underlying_proof_id"] = "GoTT-OTHER-001" }},
		{name: "entrypoint", mutate: func(root map[string]any) { fixtureMetadata(t, root)["entrypoint"] = "example.com/other.Function" }},
		{name: "signature", mutate: func(root map[string]any) { fixtureMetadata(t, root)["signature"] = "(bool) -> bool" }},
		{name: "source", mutate: func(root map[string]any) { fixtureMetadata(t, root)["source"] = "examples/branch/other.go" }},
		{name: "source hash", mutate: func(root map[string]any) { fixtureMetadata(t, root)["source_sha256"] = differentHash }},
		{name: "classification", mutate: func(root map[string]any) { fixtureMetadata(t, root)["classification"] = "implementation-level" }},
		{name: "TCB", mutate: func(root map[string]any) {
			tcb := fixtureMetadata(t, root)["tcb"].([]any)
			tcb[0] = "unreviewed component"
		}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			path, hash := mutateBranchFixture(t, test.mutate)
			requireFixtureLoadError(t, path, hash, fixtures.ErrMalformed)
		})
	}
}

func TestLoadRejectsUnsafeMetadataSourcePaths(t *testing.T) {
	for _, source := range []string{
		"", "/tmp/branch.go", "../branch.go", "examples/../../branch.go",
		"examples/../branch/branch.go", "./examples/branch/branch.go",
		"examples//branch/branch.go", `examples\\branch\\branch.go`, "C:/branch.go",
		"examples/branch/\x00.go",
	} {
		t.Run(source, func(t *testing.T) {
			path, hash := mutateBranchFixture(t, func(root map[string]any) {
				fixtureMetadata(t, root)["source"] = source
			})
			requireFixtureLoadError(t, path, hash, fixtures.ErrMalformed)
		})
	}
}

func branchFixturePath(t *testing.T) string {
	t.Helper()
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok {
		t.Fatal("could not locate fixture unit test")
	}
	return filepath.Join(filepath.Dir(thisFile), "..", "..", "testdata", "fixtures", "branch_toggle.json")
}

func readBranchFixture(t *testing.T) []byte {
	t.Helper()
	contents, err := os.ReadFile(branchFixturePath(t))
	if err != nil {
		t.Fatal(err)
	}
	return contents
}

func writeBranchFixture(t *testing.T, contents []byte) (string, string) {
	t.Helper()
	path := filepath.Join(t.TempDir(), "branch_toggle.json")
	if err := os.WriteFile(path, contents, 0o600); err != nil {
		t.Fatal(err)
	}
	hash := sha256.Sum256(contents)
	return path, hex.EncodeToString(hash[:])
}

func mutateBranchFixture(t *testing.T, mutate func(map[string]any)) (string, string) {
	t.Helper()
	var root map[string]any
	if err := json.Unmarshal(readBranchFixture(t), &root); err != nil {
		t.Fatal(err)
	}
	mutate(root)
	contents, err := json.Marshal(root)
	if err != nil {
		t.Fatal(err)
	}
	contents = append(contents, '\n')
	return writeBranchFixture(t, contents)
}

func requireFixtureLoadError(t *testing.T, path, hash string, want error) {
	t.Helper()
	fixture, err := fixtures.Load(path, hash)
	if fixture != nil {
		t.Fatalf("Load() fixture = %+v, want nil on every error", fixture)
	}
	if !errors.Is(err, want) {
		t.Fatalf("Load() error = %v, want errors.Is(_, %v)", err, want)
	}
}

func fixtureMetadata(t *testing.T, root map[string]any) map[string]any {
	t.Helper()
	value, ok := root["metadata"].(map[string]any)
	if !ok {
		t.Fatal("metadata is not an object")
	}
	return value
}

func fixtureExpected(t *testing.T, root map[string]any) map[string]any {
	t.Helper()
	value, ok := root["expected_term"].(map[string]any)
	if !ok {
		t.Fatal("expected_term is not an object")
	}
	return value
}

func fixtureProof(t *testing.T, root map[string]any) map[string]any {
	t.Helper()
	value, ok := root["proof"].(map[string]any)
	if !ok {
		t.Fatal("proof is not an object")
	}
	return value
}

func fixtureProofCases(t *testing.T, root map[string]any) []any {
	t.Helper()
	value, ok := fixtureProof(t, root)["cases"].([]any)
	if !ok || len(value) != 2 {
		t.Fatal("outer proof cases are not the expected two-element array")
	}
	return value
}

func fixtureInnerProofCases(t *testing.T, root map[string]any) []any {
	t.Helper()
	outer := fixtureProofCases(t, root)[0].(map[string]any)["proof"].(map[string]any)
	value, ok := outer["cases"].([]any)
	if !ok || len(value) != 2 {
		t.Fatal("inner proof cases are not the expected two-element array")
	}
	return value
}
