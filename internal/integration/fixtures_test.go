package integration_test

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"testing"

	branchexample "github.com/DustinEwan/GoTT/examples/branch"
	"github.com/DustinEwan/GoTT/internal/fixtures"
	branchproof "github.com/DustinEwan/GoTT/internal/proofs/branch"
	"github.com/DustinEwan/GoTT/internal/tt"
)

const (
	// These integration pins are deliberately independent of loader constants.
	// The artifact pin covers the exact checked-in JSON bytes, including its
	// final newline; the source pin covers examples/branch/branch.go.
	textualBranchArtifactSHA256       = "9bd18f6b574d38694c93c5ce8c2257cf599b8192cdb6a6ec716b131098a9c48d"
	textualBranchIndependentSourceSHA = "c0559376d85c318cf6e5a12c05d0f65cbb57dd398814ccf0db974f6f38b9f450"
	textualBranchSource               = "examples/branch/branch.go"
)

var textualBranchLiteralRows = [2][2]bool{
	{false, true},
	{true, false},
}

// TestTextualBranchToggleFixtureIntegration validates the textual artifact and
// checks the parsed TT model/proof before using evaluation as a test oracle.
// The left side is always the independent branchproof.ToggleTerm. This is
// textual-fixture validation plus TT model checking/execution only: it does not
// invoke SSA extraction or refinement and makes no new implementation-level or
// SSA-refinement claim. The existing branch refinement tests are separate.
func TestTextualBranchToggleFixtureIntegration(t *testing.T) {
	root := textualFixtureRepositoryRoot(t)
	artifactPath := filepath.Join(root, "testdata", "fixtures", "branch_toggle.json")
	sourcePath := filepath.Join(root, filepath.FromSlash(textualBranchSource))

	artifactBytes, err := os.ReadFile(artifactPath)
	if err != nil {
		t.Fatal(err)
	}
	actualArtifactHash := sha256.Sum256(artifactBytes)
	if got := hex.EncodeToString(actualArtifactHash[:]); got != textualBranchArtifactSHA256 {
		t.Fatalf("checked-in artifact SHA-256 = %s, independent pin = %s", got, textualBranchArtifactSHA256)
	}
	if err := fixtures.VerifyFile(artifactPath, textualBranchArtifactSHA256); err != nil {
		t.Fatalf("VerifyFile() with independent artifact pin: %v", err)
	}
	fixture, err := fixtures.Load(artifactPath, textualBranchArtifactSHA256)
	if err != nil {
		t.Fatalf("Load() with independent artifact pin: %v", err)
	}
	if fixture == nil {
		t.Fatal("Load() returned nil without an error")
	}
	if !slices.Equal(fixture.Metadata.Parameters, []string{"condition", "value"}) {
		t.Fatalf("parameters = %q, want condition,value", fixture.Metadata.Parameters)
	}
	if err := checkTextualBranchSource(sourcePath, fixture.Metadata); err != nil {
		t.Fatalf("real source does not match independent and metadata pins: %v", err)
	}

	// Static typing and proof checking must both succeed before any Eval call.
	if err := checkTextualBranchProof(fixture); err != nil {
		t.Fatalf("parsed textual TT model/proof: %v", err)
	}

	// Evaluation is only a test oracle after the proof has been checked.
	for conditionIndex := range textualBranchLiteralRows {
		condition := conditionIndex == 1
		for valueIndex := range textualBranchLiteralRows[conditionIndex] {
			value := valueIndex == 1
			want := textualBranchLiteralRows[conditionIndex][valueIndex]
			environment := tt.Environment{
				"condition": tt.BoolValue(condition),
				"value":     tt.BoolValue(value),
			}
			terms := []struct {
				name string
				term tt.Term
			}{
				{name: "parsed expected term", term: fixture.ExpectedTerm},
				{name: "independent ToggleTerm", term: branchproof.ToggleTerm()},
			}
			for _, candidate := range terms {
				result, err := tt.Eval(candidate.term, environment)
				if err != nil {
					t.Fatalf("tt.Eval(%s)(%t,%t): %v", candidate.name, condition, value, err)
				}
				got, ok := result.Bool()
				if !ok || got != want {
					t.Errorf("%s(%t,%t) = %t, want literal %t", candidate.name, condition, value, got, want)
				}
			}
			goGot := branchexample.Toggle(condition, value)
			if goGot != want {
				t.Errorf("branch.Toggle(%t,%t) = %t, want literal %t", condition, value, goGot, want)
			}
		}
	}
}

func checkTextualBranchProof(fixture *fixtures.Fixture) error {
	if fixture == nil {
		return errors.New("nil textual fixture")
	}
	environment := tt.TypeEnv{
		"condition": tt.BoolType(),
		"value":     tt.BoolType(),
	}
	terms := []struct {
		name string
		term tt.Term
	}{
		{name: "independent left ToggleTerm", term: branchproof.ToggleTerm()},
		{name: "parsed expected term", term: fixture.ExpectedTerm},
	}
	for _, candidate := range terms {
		termType, err := tt.Check(candidate.term, environment)
		if err != nil {
			return fmt.Errorf("tt.Check(%s): %w", candidate.name, err)
		}
		if termType.Kind() != tt.BoolKind {
			return fmt.Errorf("tt.Check(%s) type = %s, want Bool", candidate.name, termType)
		}
	}
	if err := tt.CheckProof(environment, branchproof.ToggleTerm(), fixture.ExpectedTerm, fixture.Proof); err != nil {
		return fmt.Errorf("tt.CheckProof(parsed expected/proof): %w", err)
	}
	return nil
}

func checkTextualBranchSource(sourcePath string, metadata fixtures.FixtureMetadata) error {
	contents, err := os.ReadFile(sourcePath)
	if err != nil {
		return fmt.Errorf("read real branch source: %w", err)
	}
	actual := sha256.Sum256(contents)
	actualHex := hex.EncodeToString(actual[:])
	if actualHex != textualBranchIndependentSourceSHA {
		return fmt.Errorf("real source SHA-256 = %s, independent pin = %s", actualHex, textualBranchIndependentSourceSHA)
	}
	if metadata.Source != textualBranchSource {
		return fmt.Errorf("metadata source = %q, independent source = %q", metadata.Source, textualBranchSource)
	}
	if metadata.SourceSHA256 != textualBranchIndependentSourceSHA {
		return fmt.Errorf("metadata source SHA-256 = %s, independent pin = %s", metadata.SourceSHA256, textualBranchIndependentSourceSHA)
	}
	return nil
}

func TestTextualBranchFixtureSemanticTamperingFailsProofChecking(t *testing.T) {
	tests := []struct {
		name      string
		mutate    func(map[string]any)
		wantError error
	}{
		{
			name: "top-level reflexivity",
			mutate: func(root map[string]any) {
				root["proof"] = map[string]any{"kind": "refl"}
			},
			wantError: tt.ErrTypeMismatch,
		},
		{
			name: "unbound case variable",
			mutate: func(root map[string]any) {
				root["proof"].(map[string]any)["variable"] = "missing"
			},
			wantError: tt.ErrUnboundVariable,
		},
		{
			name: "altered false arm",
			mutate: func(root map[string]any) {
				root["expected_term"].(map[string]any)["else"] = map[string]any{"kind": "bool", "value": true}
			},
			wantError: tt.ErrTypeMismatch,
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			path, recomputedHash := mutateTextualBranchFixture(t, test.mutate)
			fixture, err := fixtures.Load(path, recomputedHash)
			if err != nil {
				t.Fatalf("semantically tampered but schema-valid fixture did not reach proof checking: %v", err)
			}
			if fixture == nil {
				t.Fatal("Load() returned nil without an error")
			}
			err = checkTextualBranchProof(fixture)
			if !errors.Is(err, test.wantError) {
				t.Fatalf("proof checking error = %v, want errors.Is(_, %v)", err, test.wantError)
			}
		})
	}
}

func TestTextualBranchArtifactsAndSourceFailClosed(t *testing.T) {
	root := textualFixtureRepositoryRoot(t)
	artifactPath := filepath.Join(root, "testdata", "fixtures", "branch_toggle.json")
	validFixture, err := fixtures.Load(artifactPath, textualBranchArtifactSHA256)
	if err != nil {
		t.Fatal(err)
	}

	t.Run("missing artifact", func(t *testing.T) {
		missing := filepath.Join(t.TempDir(), "missing.json")
		fixture, err := fixtures.Load(missing, textualBranchArtifactSHA256)
		if fixture != nil {
			t.Fatalf("Load() fixture = %+v, want nil", fixture)
		}
		if !errors.Is(err, fs.ErrNotExist) || !errors.Is(err, fixtures.ErrIntegrity) {
			t.Fatalf("Load() error = %v, want fs.ErrNotExist and ErrIntegrity", err)
		}
	})

	t.Run("malformed artifact with recomputed hash", func(t *testing.T) {
		path, hash := writeTextualBranchArtifact(t, []byte("{not JSON"))
		fixture, err := fixtures.Load(path, hash)
		if fixture != nil {
			t.Fatalf("Load() fixture = %+v, want nil", fixture)
		}
		if !errors.Is(err, fixtures.ErrMalformed) {
			t.Fatalf("Load() error = %v, want ErrMalformed", err)
		}
	})

	t.Run("tampered artifact with stale independent pin", func(t *testing.T) {
		contents, err := os.ReadFile(artifactPath)
		if err != nil {
			t.Fatal(err)
		}
		contents = append(contents, '\n')
		path, _ := writeTextualBranchArtifact(t, contents)
		fixture, err := fixtures.Load(path, textualBranchArtifactSHA256)
		if fixture != nil {
			t.Fatalf("Load() fixture = %+v, want nil", fixture)
		}
		if !errors.Is(err, fixtures.ErrIntegrity) {
			t.Fatalf("Load() error = %v, want ErrIntegrity", err)
		}
	})

	t.Run("stale source", func(t *testing.T) {
		sourcePath := filepath.Join(root, filepath.FromSlash(textualBranchSource))
		contents, err := os.ReadFile(sourcePath)
		if err != nil {
			t.Fatal(err)
		}
		contents = append(contents, []byte("// stale test copy\n")...)
		stalePath := filepath.Join(t.TempDir(), "branch.go")
		if err := os.WriteFile(stalePath, contents, 0o600); err != nil {
			t.Fatal(err)
		}
		if err := checkTextualBranchSource(stalePath, validFixture.Metadata); err == nil {
			t.Fatal("stale source matched the independent and metadata pins")
		}
	})

	t.Run("missing source", func(t *testing.T) {
		missing := filepath.Join(t.TempDir(), "missing-branch.go")
		err := checkTextualBranchSource(missing, validFixture.Metadata)
		if !errors.Is(err, fs.ErrNotExist) {
			t.Fatalf("source verification error = %v, want fs.ErrNotExist", err)
		}
	})
}

func textualFixtureRepositoryRoot(t *testing.T) string {
	t.Helper()
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok {
		t.Fatal("could not locate textual fixture integration test")
	}
	return filepath.Clean(filepath.Join(filepath.Dir(thisFile), "..", ".."))
}

func mutateTextualBranchFixture(t *testing.T, mutate func(map[string]any)) (string, string) {
	t.Helper()
	artifactPath := filepath.Join(textualFixtureRepositoryRoot(t), "testdata", "fixtures", "branch_toggle.json")
	contents, err := os.ReadFile(artifactPath)
	if err != nil {
		t.Fatal(err)
	}
	var root map[string]any
	if err := json.Unmarshal(contents, &root); err != nil {
		t.Fatal(err)
	}
	mutate(root)
	contents, err = json.Marshal(root)
	if err != nil {
		t.Fatal(err)
	}
	return writeTextualBranchArtifact(t, append(contents, '\n'))
}

func writeTextualBranchArtifact(t *testing.T, contents []byte) (string, string) {
	t.Helper()
	path := filepath.Join(t.TempDir(), "branch_toggle.json")
	if err := os.WriteFile(path, contents, 0o600); err != nil {
		t.Fatal(err)
	}
	hash := sha256.Sum256(contents)
	return path, hex.EncodeToString(hash[:])
}
