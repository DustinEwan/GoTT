package integration_test

import (
	"encoding/hex"
	"errors"
	"fmt"
	"go/token"
	"go/types"
	"path/filepath"
	"reflect"
	"runtime"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/internal/ir"
	loopproof "github.com/DustinEwan/GoTT/internal/proofs/loop"
	"github.com/DustinEwan/GoTT/internal/ssaextract"
	"golang.org/x/tools/go/packages"
)

const (
	loopIntegrationPackagePath    = "github.com/DustinEwan/GoTT/examples/loop"
	loopIntegrationFunctionID     = loopIntegrationPackagePath + ".Run"
	loopIntegrationSourceSHA256   = "69385f52ff450087490dcd86a8cc19098eb0237d7a66090addf344d322d1b8c5"
	loopIntegrationDeclLine       = 6
	loopIntegrationDeclColumn     = 6
	loopIntegrationStateLine      = 6
	loopIntegrationStateColumn    = 10
	loopIntegrationFuelLine       = 6
	loopIntegrationFuelColumn     = 17
	loopIntegrationExpectedValues = 6
)

type loopIntegrationFixture struct {
	fn           *ir.Function
	want         ssaextract.Entrypoint
	bindings     []ssaextract.ParameterBinding
	sourcePath   string
	sourceParams []ir.SourcePos
	stateID      ir.ValueID
	fuelID       ir.ValueID
}

type loopIntegrationShape struct {
	entry        *ir.Block
	header       *ir.Block
	body         *ir.Block
	exit         *ir.Block
	statePhi     *ir.Value
	fuelPhi      *ir.Value
	notValue     *ir.Value
	statePhiInst *ir.Instruction
	fuelPhiInst  *ir.Instruction
	branchInst   *ir.Instruction
	notInst      *ir.Instruction
	returnInst   *ir.Instruction
}

func TestLoopProductionSourceAndExactCyclicCFG(t *testing.T) {
	fixture := newLoopIntegrationFixture(t)
	if err := ir.ValidateFunction(fixture.fn); err != nil {
		t.Fatalf("ir.ValidateFunction() error = %v", err)
	}
	parts, err := loopIntegrationParts(fixture.fn)
	if err != nil {
		t.Fatalf("exact loop CFG check error = %v", err)
	}
	t.Logf(
		"actual CFG: %s(jump)->%s; %s: phi state=%s phi fuel=%s branch(fuel), true->%s false->%s; %s: not(state)=%s jump->%s; %s: return(%s)",
		parts.entry.ID, parts.header.ID,
		parts.header.ID, parts.statePhi.ID, parts.fuelPhi.ID, parts.body.ID, parts.exit.ID,
		parts.body.ID, parts.notValue.ID, parts.header.ID,
		parts.exit.ID, parts.statePhi.ID,
	)
	t.Logf("actual CFG has 4 reachable blocks and instruction counts entry=1 header=3 body=2 exit=1")
	t.Logf("classification: %s is an explicit one-bit fuel TT model only, not cyclic SSA refinement or unbounded verification", loopproof.ProofID)
	if err := loopproof.CheckLoopProof(); err != nil {
		t.Fatalf("model-only CheckLoopProof() error = %v", err)
	}
}

func TestLoopRejectsTamperedSourceIdentityAndCFG(t *testing.T) {
	base := newLoopIntegrationFixture(t)
	tests := []struct {
		name    string
		wantErr string
		mutate  func(*testing.T, *loopIntegrationFixture)
	}{
		{
			name: "wrong function identity", wantErr: "identity",
			mutate: func(_ *testing.T, fixture *loopIntegrationFixture) {
				fixture.fn.PackagePath = "wrong/package"
			},
		},
		{
			name: "wrong want identity", wantErr: "identity",
			mutate: func(_ *testing.T, fixture *loopIntegrationFixture) {
				fixture.want.ID = "wrong.Run"
			},
		},
		{
			name: "wrong extracted source hash", wantErr: "source SHA-256",
			mutate: func(_ *testing.T, fixture *loopIntegrationFixture) {
				fixture.fn.Source.SHA256[0] ^= 0xff
			},
		},
		{
			name: "wrong want source hash", wantErr: "source SHA-256",
			mutate: func(_ *testing.T, fixture *loopIntegrationFixture) {
				fixture.want.Source.SHA256[1] ^= 0xff
			},
		},
		{
			name: "wrong function signature", wantErr: "signature",
			mutate: func(_ *testing.T, fixture *loopIntegrationFixture) {
				fixture.fn.Signature.Params[0] = ir.TypeInt
			},
		},
		{
			name: "wrong want signature", wantErr: "signature",
			mutate: func(_ *testing.T, fixture *loopIntegrationFixture) {
				fixture.want.Signature.Results[0] = ir.TypeInt
			},
		},
		{
			name: "wrong declaration position", wantErr: "declaration position",
			mutate: func(_ *testing.T, fixture *loopIntegrationFixture) {
				fixture.fn.Position.Line++
			},
		},
		{
			name: "wrong want declaration position", wantErr: "declaration position",
			mutate: func(_ *testing.T, fixture *loopIntegrationFixture) {
				fixture.want.Position.Column++
			},
		},
		{
			name: "wrong state source binding", wantErr: "state parameter source position",
			mutate: func(_ *testing.T, fixture *loopIntegrationFixture) {
				loopIntegrationValueByID(fixture.fn, fixture.stateID).Source.Line++
			},
		},
		{
			name: "wrong parameter order", wantErr: "parameter order",
			mutate: func(_ *testing.T, fixture *loopIntegrationFixture) {
				state := loopIntegrationValueByID(fixture.fn, fixture.stateID)
				fuel := loopIntegrationValueByID(fixture.fn, fixture.fuelID)
				stateIndex, fuelIndex := -1, -1
				for i, value := range fixture.fn.Values {
					if value == state {
						stateIndex = i
					}
					if value == fuel {
						fuelIndex = i
					}
				}
				fixture.fn.Values[stateIndex], fixture.fn.Values[fuelIndex] = fixture.fn.Values[fuelIndex], fixture.fn.Values[stateIndex]
			},
		},
		{
			name: "swapped parameter bindings", wantErr: "parameter binding",
			mutate: func(_ *testing.T, fixture *loopIntegrationFixture) {
				fixture.bindings[0], fixture.bindings[1] = fixture.bindings[1], fixture.bindings[0]
			},
		},
		{
			name: "wrong binding name", wantErr: "parameter binding",
			mutate: func(_ *testing.T, fixture *loopIntegrationFixture) {
				fixture.bindings[0].Name = "not-state"
			},
		},
		{
			name: "wrong want parameter binding", wantErr: "want parameter binding",
			mutate: func(_ *testing.T, fixture *loopIntegrationFixture) {
				fixture.want.Params[0].Value = fixture.want.Params[1].Value
			},
		},
		{
			name: "missing fuel clear", wantErr: "constant false",
			mutate: func(t *testing.T, fixture *loopIntegrationFixture) {
				parts := mustLoopIntegrationParts(t, fixture.fn)
				for i := range parts.fuelPhiInst.Phi.Inputs {
					input := &parts.fuelPhiInst.Phi.Inputs[i]
					if input.Block == parts.body {
						input.Value.Constant.Bool = true
					}
				}
			},
		},
		{
			name: "wrong state back edge", wantErr: "state phi inputs",
			mutate: func(t *testing.T, fixture *loopIntegrationFixture) {
				parts := mustLoopIntegrationParts(t, fixture.fn)
				for i := range parts.statePhiInst.Phi.Inputs {
					input := &parts.statePhiInst.Phi.Inputs[i]
					if input.Block == parts.body {
						input.Value = parts.statePhi
					}
				}
			},
		},
		{
			name: "wrong entry state phi input", wantErr: "state phi inputs",
			mutate: func(t *testing.T, fixture *loopIntegrationFixture) {
				parts := mustLoopIntegrationParts(t, fixture.fn)
				fuel := loopIntegrationValueByID(fixture.fn, fixture.fuelID)
				for i := range parts.statePhiInst.Phi.Inputs {
					input := &parts.statePhiInst.Phi.Inputs[i]
					if input.Block == parts.entry {
						input.Value = fuel
					}
				}
			},
		},
		{
			name: "wrong back-edge successor", wantErr: "back edge",
			mutate: func(t *testing.T, fixture *loopIntegrationFixture) {
				parts := mustLoopIntegrationParts(t, fixture.fn)
				parts.body.Successors[0] = parts.exit
			},
		},
		{
			name: "wrong return value", wantErr: "exit return",
			mutate: func(t *testing.T, fixture *loopIntegrationFixture) {
				parts := mustLoopIntegrationParts(t, fixture.fn)
				parts.returnInst.Operands[0] = parts.fuelPhi
			},
		},
		{
			name: "wrong branch condition", wantErr: "branch condition",
			mutate: func(t *testing.T, fixture *loopIntegrationFixture) {
				parts := mustLoopIntegrationParts(t, fixture.fn)
				parts.branchInst.Operands[0] = parts.statePhi
			},
		},
		{
			name: "wrong body not operand", wantErr: "body not",
			mutate: func(t *testing.T, fixture *loopIntegrationFixture) {
				parts := mustLoopIntegrationParts(t, fixture.fn)
				parts.notInst.Operands[0] = parts.fuelPhi
			},
		},
		{
			name: "extra phi input", wantErr: "state phi inputs",
			mutate: func(t *testing.T, fixture *loopIntegrationFixture) {
				parts := mustLoopIntegrationParts(t, fixture.fn)
				parts.statePhiInst.Phi.Inputs = append(parts.statePhiInst.Phi.Inputs, parts.statePhiInst.Phi.Inputs[0])
			},
		},
		{
			name: "extra block", wantErr: "blocks",
			mutate: func(_ *testing.T, fixture *loopIntegrationFixture) {
				fixture.fn.Blocks = append(fixture.fn.Blocks, &ir.Block{ID: "extra"})
			},
		},
		{
			name: "extra instruction", wantErr: "instructions",
			mutate: func(t *testing.T, fixture *loopIntegrationFixture) {
				parts := mustLoopIntegrationParts(t, fixture.fn)
				extra := &ir.Value{ID: "extra-not", Type: ir.TypeBool, Kind: ir.ValueInstruction}
				extraInst := &ir.Instruction{Op: ir.OpNot, Result: extra, Operands: []*ir.Value{parts.statePhi}}
				parts.body.Instructions = append(parts.body.Instructions, nil)
				parts.body.Instructions[2] = parts.body.Instructions[1]
				parts.body.Instructions[1] = extraInst
				fixture.fn.Values = append(fixture.fn.Values, extra)
			},
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fixture := cloneLoopIntegrationFixture(base)
			test.mutate(t, &fixture)
			err := validateLoopIntegrationFixture(&fixture)
			if err == nil || !strings.Contains(err.Error(), test.wantErr) {
				t.Fatalf("tamper validation error = %v, want substring %q", err, test.wantErr)
			}
		})
	}
	if err := validateLoopIntegrationFixture(&base); err != nil {
		t.Fatalf("tamper cases mutated the base fixture: %v", err)
	}
}

func TestLoopActualCycleUnsupportedByExistingRefinement(t *testing.T) {
	fixture := newLoopIntegrationFixture(t)
	if mapping, err := ssaextract.Translate(fixture.fn, fixture.bindings); !errors.Is(err, ssaextract.ErrUnsupported) || mapping != nil {
		t.Fatalf("Translate() = (%v, %v), want (nil, ErrUnsupported cycle)", mapping, err)
	} else {
		requireLoopIntegrationUnsupported(t, err)
	}

	entry := cloneLoopIntegrationEntrypoint(fixture.want)
	mapping := &ssaextract.Mapping{Entry: entry}
	property := ssaextract.Property{Expected: loopproof.ResultObligation(), Proof: loopproof.ResultProof()}
	if err := ssaextract.CheckRefinement(fixture.fn, fixture.want, mapping, property); err == nil {
		t.Fatal("CheckRefinement() accepted the actual cyclic function")
	} else {
		requireLoopIntegrationUnsupported(t, err)
	}
	if err := ssaextract.CheckSyntheticRefinement(fixture.fn, fixture.want, mapping, property); err == nil {
		t.Fatal("CheckSyntheticRefinement() accepted the actual cyclic function")
	} else {
		requireLoopIntegrationUnsupported(t, err)
	}
}

func TestLoopTranslateRejectsWrongParameterBinding(t *testing.T) {
	base := newLoopIntegrationFixture(t)
	fixture := cloneLoopIntegrationFixture(base)
	fixture.bindings[0].Value, fixture.bindings[1].Value = fixture.bindings[1].Value, fixture.bindings[0].Value
	if mapping, err := ssaextract.Translate(fixture.fn, fixture.bindings); !errors.Is(err, ssaextract.ErrMapping) || mapping != nil {
		t.Fatalf("Translate() with swapped bindings = (%v, %v), want (nil, ErrMapping)", mapping, err)
	}
}

func TestLoopCyclicNoFuelDecreaseIRRejectedWithoutExecution(t *testing.T) {
	base := newLoopIntegrationFixture(t)
	fixture := cloneLoopIntegrationFixture(base)
	parts := mustLoopIntegrationParts(t, fixture.fn)
	for i := range parts.fuelPhiInst.Phi.Inputs {
		input := &parts.fuelPhiInst.Phi.Inputs[i]
		if input.Block == parts.body {
			// This is test-only IR: the back edge preserves fuel instead of
			// clearing it. It is never executed or translated to a term.
			input.Value = parts.fuelPhi
		}
	}
	if err := validateLoopIntegrationFixture(&fixture); err == nil || !strings.Contains(err.Error(), "constant false") {
		t.Fatalf("cyclic/no-fuel-decrease validation error = %v, want missing constant false", err)
	}
	if err := ir.ValidateFunction(fixture.fn); err != nil {
		t.Fatalf("test-only mutated IR is not structurally valid: %v", err)
	}
	if mapping, err := ssaextract.Translate(fixture.fn, fixture.bindings); !errors.Is(err, ssaextract.ErrUnsupported) || mapping != nil {
		t.Fatalf("Translate() cyclic/no-fuel-decrease IR = (%v, %v), want ErrUnsupported", mapping, err)
	} else {
		requireLoopIntegrationUnsupported(t, err)
	}

	entry := cloneLoopIntegrationEntrypoint(fixture.want)
	mapping := &ssaextract.Mapping{Entry: entry}
	property := ssaextract.Property{Expected: loopproof.ResultObligation(), Proof: loopproof.ResultProof()}
	if err := ssaextract.CheckRefinement(fixture.fn, fixture.want, mapping, property); !errors.Is(err, ssaextract.ErrUnsupported) {
		t.Fatalf("CheckRefinement() cyclic/no-fuel-decrease IR error = %v, want ErrUnsupported", err)
	}
	if err := ssaextract.CheckSyntheticRefinement(fixture.fn, fixture.want, mapping, property); !errors.Is(err, ssaextract.ErrUnsupported) {
		t.Fatalf("CheckSyntheticRefinement() cyclic/no-fuel-decrease IR error = %v, want ErrUnsupported", err)
	}
	// No Go or IR execution is performed for this intentionally non-decreasing
	// cycle; all checks above are structural preflight checks.
}

func newLoopIntegrationFixture(t *testing.T) loopIntegrationFixture {
	t.Helper()
	_, currentFile, _, ok := runtime.Caller(0)
	if !ok {
		t.Fatal("could not locate integration test source")
	}
	root := filepath.Clean(filepath.Join(filepath.Dir(currentFile), "..", ".."))
	sourcePath := filepath.Join(root, "examples", "loop", "loop.go")
	loaded, err := packages.Load(&packages.Config{Mode: packages.LoadSyntax, Dir: root}, "./examples/loop")
	if err != nil {
		t.Fatalf("packages.Load() error = %v", err)
	}
	if len(loaded) != 1 || loaded[0] == nil {
		t.Fatalf("packages.Load() returned %d packages, want one", len(loaded))
	}
	pkg := loaded[0]
	if len(pkg.Errors) != 0 {
		t.Fatalf("loop package errors = %v", pkg.Errors)
	}
	fn, err := ssaextract.ExtractFunction(pkg, "Run")
	if err != nil {
		t.Fatalf("ExtractFunction(Run) error = %v", err)
	}
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatalf("ir.ValidateFunction() error = %v", err)
	}

	run, ok := pkg.Types.Scope().Lookup("Run").(*types.Func)
	if !ok {
		t.Fatal("Run is not a declared Go function")
	}
	signature, ok := run.Type().(*types.Signature)
	if !ok || signature.Params().Len() != 2 || signature.Results().Len() != 1 {
		t.Fatalf("Run Go signature = %v, want two parameters and one result", run.Type())
	}
	for i, name := range []string{"state", "fuel"} {
		parameter := signature.Params().At(i)
		if parameter.Name() != name || !types.Identical(parameter.Type(), types.Typ[types.Bool]) {
			t.Errorf("Run parameter %d = (%s, %s), want (%s, bool)", i, parameter.Name(), parameter.Type(), name)
		}
	}
	if !types.Identical(signature.Results().At(0).Type(), types.Typ[types.Bool]) {
		t.Errorf("Run result type = %s, want bool", signature.Results().At(0).Type())
	}

	declaration := loopIntegrationSourcePos(pkg, run.Pos())
	sourceParams := []ir.SourcePos{
		loopIntegrationSourcePos(pkg, signature.Params().At(0).Pos()),
		loopIntegrationSourcePos(pkg, signature.Params().At(1).Pos()),
	}
	ordered := loopIntegrationOrderedParameters(fn)
	ids, err := loopIntegrationExpectedParameterIDs(ordered, sourceParams, fn.Source.Path)
	if err != nil {
		t.Fatalf("source-bound parameter check error = %v", err)
	}
	bindings := []ssaextract.ParameterBinding{
		{Value: ids[0], Name: "state"},
		{Value: ids[1], Name: "fuel"},
	}
	want := ssaextract.Entrypoint{
		PackagePath: loopIntegrationPackagePath,
		Name:        "Run",
		ID:          loopIntegrationFunctionID,
		Signature: ir.Signature{
			Params:  []ir.Type{ir.TypeBool, ir.TypeBool},
			Results: []ir.Type{ir.TypeBool},
		},
		Source:   fn.Source,
		Position: fn.Position,
		Params:   append([]ssaextract.ParameterBinding(nil), bindings...),
	}
	if declaration != fn.Position {
		t.Fatalf("Go declaration position = %+v, extracted position = %+v", declaration, fn.Position)
	}
	fixture := loopIntegrationFixture{
		fn:           fn,
		want:         want,
		bindings:     bindings,
		sourcePath:   sourcePath,
		sourceParams: sourceParams,
		stateID:      ids[0],
		fuelID:       ids[1],
	}
	if err := validateLoopIntegrationFixture(&fixture); err != nil {
		t.Fatalf("production loop fixture validation error = %v", err)
	}
	return fixture
}

func loopIntegrationSourcePos(pkg *packages.Package, pos token.Pos) ir.SourcePos {
	position := pkg.Fset.Position(pos)
	return ir.SourcePos{File: position.Filename, Line: position.Line, Column: position.Column}
}

func validateLoopIntegrationFixture(fixture *loopIntegrationFixture) error {
	if fixture == nil || fixture.fn == nil {
		return fmt.Errorf("nil loop fixture")
	}
	if err := validateLoopIntegrationSource(fixture); err != nil {
		return err
	}
	if err := validateLoopIntegrationParameters(fixture); err != nil {
		return err
	}
	if _, err := loopIntegrationParts(fixture.fn); err != nil {
		return err
	}
	if err := ir.ValidateFunction(fixture.fn); err != nil {
		return fmt.Errorf("IR validation: %w", err)
	}
	return nil
}

func validateLoopIntegrationSource(fixture *loopIntegrationFixture) error {
	fn, want := fixture.fn, fixture.want
	if fn.PackagePath != loopIntegrationPackagePath || fn.Name != "Run" || fn.ID != loopIntegrationFunctionID {
		return fmt.Errorf("identity mismatch: package=%q name=%q ID=%q", fn.PackagePath, fn.Name, fn.ID)
	}
	if want.PackagePath != loopIntegrationPackagePath || want.Name != "Run" || want.ID != loopIntegrationFunctionID {
		return fmt.Errorf("want identity mismatch: package=%q name=%q ID=%q", want.PackagePath, want.Name, want.ID)
	}
	expectedSignature := ir.Signature{Params: []ir.Type{ir.TypeBool, ir.TypeBool}, Results: []ir.Type{ir.TypeBool}}
	if !reflect.DeepEqual(fn.Signature, expectedSignature) || !reflect.DeepEqual(want.Signature, expectedSignature) {
		return fmt.Errorf("signature mismatch: fn=%v want=%v", fn.Signature, want.Signature)
	}

	actualSource, err := ir.HashFile(fixture.sourcePath)
	if err != nil {
		return fmt.Errorf("hash pinned loop source: %w", err)
	}
	if got := hex.EncodeToString(actualSource.SHA256[:]); got != loopIntegrationSourceSHA256 {
		return fmt.Errorf("source SHA-256 = %s, want pinned %s", got, loopIntegrationSourceSHA256)
	}
	if fn.Source != actualSource || want.Source != actualSource {
		return fmt.Errorf("source SHA-256 identity mismatch: actual=%+v fn=%+v want=%+v", actualSource, fn.Source, want.Source)
	}
	expectedDeclaration := ir.SourcePos{File: actualSource.Path, Line: loopIntegrationDeclLine, Column: loopIntegrationDeclColumn}
	if fn.Position != expectedDeclaration || want.Position != expectedDeclaration {
		return fmt.Errorf("declaration position mismatch: actual=%+v fn=%+v want=%+v", expectedDeclaration, fn.Position, want.Position)
	}
	expectedParams := []ir.SourcePos{
		{File: actualSource.Path, Line: loopIntegrationStateLine, Column: loopIntegrationStateColumn},
		{File: actualSource.Path, Line: loopIntegrationFuelLine, Column: loopIntegrationFuelColumn},
	}
	if !reflect.DeepEqual(fixture.sourceParams, expectedParams) {
		return fmt.Errorf("source parameter positions = %+v, want %+v", fixture.sourceParams, expectedParams)
	}
	return nil
}

func validateLoopIntegrationParameters(fixture *loopIntegrationFixture) error {
	ordered := loopIntegrationOrderedParameters(fixture.fn)
	if len(ordered) != 2 {
		return fmt.Errorf("parameter count = %d, want 2", len(ordered))
	}
	for i, parameter := range ordered {
		if parameter.Type != ir.TypeBool || parameter.Kind != ir.ValueParameter {
			return fmt.Errorf("parameter %d has type/kind %s/%s", i, parameter.Type, parameter.Kind)
		}
	}
	ids, err := loopIntegrationExpectedParameterIDs(ordered, fixture.sourceParams, fixture.fn.Source.Path)
	if err != nil {
		return err
	}
	for i, parameter := range ordered {
		if parameter.Source != fixture.sourceParams[i] {
			return fmt.Errorf("parameter %d source binding = %+v, want %+v", i, parameter.Source, fixture.sourceParams[i])
		}
	}
	expectedBindings := []ssaextract.ParameterBinding{
		{Value: ids[0], Name: "state"},
		{Value: ids[1], Name: "fuel"},
	}
	if !reflect.DeepEqual(fixture.bindings, expectedBindings) {
		return fmt.Errorf("parameter binding = %+v, want source-bound %+v", fixture.bindings, expectedBindings)
	}
	if !reflect.DeepEqual(fixture.want.Params, expectedBindings) {
		return fmt.Errorf("want parameter binding = %+v, want source-bound %+v", fixture.want.Params, expectedBindings)
	}
	return nil
}

func loopIntegrationOrderedParameters(fn *ir.Function) []*ir.Value {
	var parameters []*ir.Value
	for _, value := range fn.Values {
		if value != nil && value.Kind == ir.ValueParameter {
			parameters = append(parameters, value)
		}
	}
	return parameters
}

func loopIntegrationExpectedParameterIDs(ordered []*ir.Value, positions []ir.SourcePos, sourcePath string) ([]ir.ValueID, error) {
	if len(ordered) != 2 || len(positions) != 2 {
		return nil, fmt.Errorf("expected two ordered source parameters")
	}
	ids := make([]ir.ValueID, 2)
	for i, position := range positions {
		matches := 0
		for _, value := range ordered {
			if value.Source.File == sourcePath && value.Source.Line == position.Line && value.Source.Column == position.Column {
				matches++
				ids[i] = value.ID
			}
		}
		name := "state"
		if i == 1 {
			name = "fuel"
		}
		if matches != 1 {
			return nil, fmt.Errorf("%s parameter source position %+v has %d matches", name, position, matches)
		}
	}
	for i := range ordered {
		if ordered[i].ID != ids[i] {
			return nil, fmt.Errorf("parameter order mismatch at %d: got %q, want %q", i, ordered[i].ID, ids[i])
		}
	}
	return ids, nil
}

func loopIntegrationValueByID(fn *ir.Function, id ir.ValueID) *ir.Value {
	for _, value := range fn.Values {
		if value != nil && value.ID == id {
			return value
		}
	}
	return nil
}

func loopIntegrationParts(fn *ir.Function) (*loopIntegrationShape, error) {
	if fn == nil || fn.Entry == nil {
		return nil, fmt.Errorf("missing loop entry")
	}
	if len(fn.Blocks) != 4 {
		return nil, fmt.Errorf("blocks = %d, want exactly 4", len(fn.Blocks))
	}
	reachable, err := loopIntegrationReachableBlocks(fn.Entry)
	if err != nil {
		return nil, err
	}
	if len(reachable) != 4 {
		return nil, fmt.Errorf("reachable blocks = %d, want exactly 4", len(reachable))
	}
	if fn.Blocks[0] != fn.Entry {
		return nil, fmt.Errorf("entry is not the first registered block")
	}

	entry := fn.Entry
	if len(entry.Instructions) != 1 || len(entry.Successors) != 1 {
		return nil, fmt.Errorf("entry must have one jump instruction and one successor")
	}
	entryJump := entry.Instructions[0]
	if entryJump.Op != ir.OpJump || entryJump.Result != nil || entryJump.Phi != nil || len(entryJump.Operands) != 0 {
		return nil, fmt.Errorf("entry instruction is not a plain jump")
	}
	header := entry.Successors[0]
	if header == nil {
		return nil, fmt.Errorf("missing header successor")
	}
	if len(header.Instructions) != 3 || len(header.Successors) != 2 {
		return nil, fmt.Errorf("header instructions/successors = %d/%d, want 3/2", len(header.Instructions), len(header.Successors))
	}
	body, exit := header.Successors[0], header.Successors[1]
	if body == nil || exit == nil {
		return nil, fmt.Errorf("missing header body or exit successor")
	}
	blocks := []*ir.Block{entry, header, body, exit}
	for i := range blocks {
		for j := i + 1; j < len(blocks); j++ {
			if blocks[i] == blocks[j] {
				return nil, fmt.Errorf("entry/header/body/exit blocks are not distinct")
			}
		}
	}
	if !reflect.DeepEqual(entry.Successors, []*ir.Block{header}) {
		return nil, fmt.Errorf("entry successor does not jump only to header")
	}
	if !reflect.DeepEqual(header.Successors, []*ir.Block{body, exit}) {
		return nil, fmt.Errorf("header true/false successors are not body/exit")
	}
	if len(body.Instructions) != 2 || len(body.Successors) != 1 {
		return nil, fmt.Errorf("body instructions/successors = %d/%d, want 2/1", len(body.Instructions), len(body.Successors))
	}
	if body.Successors[0] != header {
		return nil, fmt.Errorf("body back edge does not go exactly to header")
	}
	if len(exit.Instructions) != 1 || len(exit.Successors) != 0 {
		return nil, fmt.Errorf("exit must have one return and no successors")
	}

	statePhiInst, fuelPhiInst := header.Instructions[0], header.Instructions[1]
	branchInst := header.Instructions[2]
	if statePhiInst.Op != ir.OpPhi || fuelPhiInst.Op != ir.OpPhi || statePhiInst.Phi == nil || fuelPhiInst.Phi == nil {
		return nil, fmt.Errorf("header first two instructions must be state/fuel phis")
	}
	statePhi, fuelPhi := statePhiInst.Result, fuelPhiInst.Result
	if statePhi == nil || fuelPhi == nil || statePhi == fuelPhi || statePhiInst.Phi.Result != statePhi || fuelPhiInst.Phi.Result != fuelPhi {
		return nil, fmt.Errorf("state/fuel phi results are inconsistent")
	}
	if statePhi.Type != ir.TypeBool || fuelPhi.Type != ir.TypeBool || statePhi.Kind != ir.ValuePhi || fuelPhi.Kind != ir.ValuePhi {
		return nil, fmt.Errorf("state/fuel phis must be Boolean phi values")
	}
	if branchInst.Op != ir.OpBranch || branchInst.Result != nil || branchInst.Phi != nil || len(branchInst.Operands) != 1 || branchInst.Operands[0] != fuelPhi {
		return nil, fmt.Errorf("branch condition is not exactly the fuel phi")
	}

	notInst, bodyJump := body.Instructions[0], body.Instructions[1]
	if notInst.Op != ir.OpNot || notInst.Result == nil || notInst.Phi != nil || len(notInst.Operands) != 1 || notInst.Operands[0] != statePhi {
		return nil, fmt.Errorf("body not must negate exactly the state phi")
	}
	notValue := notInst.Result
	if notValue.Type != ir.TypeBool || notValue.Kind != ir.ValueInstruction {
		return nil, fmt.Errorf("body not result has wrong type/kind")
	}
	if bodyJump.Op != ir.OpJump || bodyJump.Result != nil || bodyJump.Phi != nil || len(bodyJump.Operands) != 0 {
		return nil, fmt.Errorf("body terminator is not a plain jump")
	}
	returnInst := exit.Instructions[0]
	if returnInst.Op != ir.OpReturn || returnInst.Result != nil || returnInst.Phi != nil || len(returnInst.Operands) != 1 || returnInst.Operands[0] != statePhi {
		return nil, fmt.Errorf("exit return must return exactly the state phi")
	}

	var falseFuel *ir.Value
	for _, input := range fuelPhiInst.Phi.Inputs {
		if input.Block == body {
			falseFuel = input.Value
		}
	}
	if falseFuel == nil || falseFuel.Kind != ir.ValueConstant || falseFuel.Type != ir.TypeBool || falseFuel.Constant == nil || falseFuel.Constant.Bool {
		return nil, fmt.Errorf("fuel phi back edge must use constant false to clear fuel")
	}
	parameters := loopIntegrationOrderedParameters(fn)
	if len(parameters) != 2 {
		return nil, fmt.Errorf("state/fuel parameter count = %d, want 2", len(parameters))
	}
	stateParam, fuelParam := parameters[0], parameters[1]
	if err := checkLoopIntegrationPhiInputs("state", statePhiInst, []ir.PhiInput{
		{Value: stateParam, Block: entry},
		{Value: notValue, Block: body},
	}); err != nil {
		return nil, err
	}
	if err := checkLoopIntegrationPhiInputs("fuel", fuelPhiInst, []ir.PhiInput{
		{Value: fuelParam, Block: entry},
		{Value: falseFuel, Block: body},
	}); err != nil {
		return nil, err
	}

	if len(fn.Values) != loopIntegrationExpectedValues {
		return nil, fmt.Errorf("values = %d, want exactly %d", len(fn.Values), loopIntegrationExpectedValues)
	}
	counts := make(map[ir.ValueKind]int)
	for _, value := range fn.Values {
		if value == nil {
			return nil, fmt.Errorf("nil registered value")
		}
		counts[value.Kind]++
	}
	if counts[ir.ValueParameter] != 2 || counts[ir.ValueConstant] != 1 || counts[ir.ValuePhi] != 2 || counts[ir.ValueInstruction] != 1 {
		return nil, fmt.Errorf("value kinds = %+v, want two parameters, one constant, two phis, and one instruction", counts)
	}

	return &loopIntegrationShape{
		entry: entry, header: header, body: body, exit: exit,
		statePhi: statePhi, fuelPhi: fuelPhi, notValue: notValue,
		statePhiInst: statePhiInst, fuelPhiInst: fuelPhiInst, branchInst: branchInst,
		notInst: notInst, returnInst: returnInst,
	}, nil
}

func loopIntegrationReachableBlocks(entry *ir.Block) (map[*ir.Block]bool, error) {
	seen := make(map[*ir.Block]bool)
	stack := []*ir.Block{entry}
	for len(stack) != 0 {
		last := len(stack) - 1
		block := stack[last]
		stack = stack[:last]
		if block == nil {
			return nil, fmt.Errorf("nil reachable block")
		}
		if seen[block] {
			continue
		}
		seen[block] = true
		stack = append(stack, block.Successors...)
	}
	return seen, nil
}

func checkLoopIntegrationPhiInputs(name string, instruction *ir.Instruction, want []ir.PhiInput) error {
	if len(instruction.Phi.Inputs) != len(want) {
		return fmt.Errorf("%s phi inputs = %d, want exactly %d", name, len(instruction.Phi.Inputs), len(want))
	}
	for i := range want {
		got := instruction.Phi.Inputs[i]
		if got.Value != want[i].Value || got.Block != want[i].Block {
			return fmt.Errorf("%s phi inputs mismatch at %d = (value %p, block %p), want (value %p, block %p)", name, i, got.Value, got.Block, want[i].Value, want[i].Block)
		}
	}
	return nil
}

func mustLoopIntegrationParts(t *testing.T, fn *ir.Function) *loopIntegrationShape {
	t.Helper()
	parts, err := loopIntegrationParts(fn)
	if err != nil {
		t.Fatalf("loop CFG fixture error = %v", err)
	}
	return parts
}

func requireLoopIntegrationUnsupported(t *testing.T, err error) {
	t.Helper()
	if !errors.Is(err, ssaextract.ErrUnsupported) || !strings.Contains(err.Error(), "cycle") {
		t.Fatalf("error = %v, want ErrUnsupported cycle", err)
	}
}

func cloneLoopIntegrationFixture(base loopIntegrationFixture) loopIntegrationFixture {
	clone := base
	clone.fn = cloneLoopIntegrationFunction(base.fn)
	clone.want = cloneLoopIntegrationEntrypoint(base.want)
	clone.bindings = append([]ssaextract.ParameterBinding(nil), base.bindings...)
	clone.sourceParams = append([]ir.SourcePos(nil), base.sourceParams...)
	return clone
}

func cloneLoopIntegrationEntrypoint(entry ssaextract.Entrypoint) ssaextract.Entrypoint {
	entry.Signature.Params = append([]ir.Type(nil), entry.Signature.Params...)
	entry.Signature.Results = append([]ir.Type(nil), entry.Signature.Results...)
	entry.Params = append([]ssaextract.ParameterBinding(nil), entry.Params...)
	return entry
}

func cloneLoopIntegrationFunction(fn *ir.Function) *ir.Function {
	if fn == nil {
		return nil
	}
	clone := *fn
	clone.Signature.Params = append([]ir.Type(nil), fn.Signature.Params...)
	clone.Signature.Results = append([]ir.Type(nil), fn.Signature.Results...)
	clone.Values = nil
	clone.Blocks = nil

	valueMap := make(map[*ir.Value]*ir.Value, len(fn.Values))
	for _, value := range fn.Values {
		if value == nil {
			clone.Values = append(clone.Values, nil)
			continue
		}
		copied := *value
		if value.Constant != nil {
			constant := *value.Constant
			copied.Constant = &constant
		}
		valueMap[value] = &copied
		clone.Values = append(clone.Values, &copied)
	}

	blockMap := make(map[*ir.Block]*ir.Block, len(fn.Blocks))
	for _, block := range fn.Blocks {
		if block == nil {
			clone.Blocks = append(clone.Blocks, nil)
			continue
		}
		copied := *block
		copied.Successors = nil
		copied.Instructions = nil
		blockMap[block] = &copied
		clone.Blocks = append(clone.Blocks, &copied)
	}
	for _, block := range fn.Blocks {
		if block == nil {
			continue
		}
		copied := blockMap[block]
		for _, successor := range block.Successors {
			copied.Successors = append(copied.Successors, blockMap[successor])
		}
		for _, instruction := range block.Instructions {
			if instruction == nil {
				copied.Instructions = append(copied.Instructions, nil)
				continue
			}
			copiedInstruction := *instruction
			copiedInstruction.Result = valueMap[instruction.Result]
			copiedInstruction.Operands = make([]*ir.Value, len(instruction.Operands))
			for i, operand := range instruction.Operands {
				copiedInstruction.Operands[i] = valueMap[operand]
			}
			if instruction.Phi != nil {
				copiedPhi := *instruction.Phi
				copiedPhi.Result = valueMap[instruction.Phi.Result]
				copiedPhi.Inputs = make([]ir.PhiInput, len(instruction.Phi.Inputs))
				for i, input := range instruction.Phi.Inputs {
					copiedPhi.Inputs[i] = ir.PhiInput{Value: valueMap[input.Value], Block: blockMap[input.Block]}
				}
				copiedInstruction.Phi = &copiedPhi
			}
			copied.Instructions = append(copied.Instructions, &copiedInstruction)
		}
	}
	clone.Entry = blockMap[fn.Entry]
	return &clone
}
