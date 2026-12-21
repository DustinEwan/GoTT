package integration_test

import (
	"crypto/sha256"
	"errors"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"testing"

	fsmexample "github.com/DustinEwan/GoTT/examples/fsm"
	"github.com/DustinEwan/GoTT/internal/ir"
	fsmproof "github.com/DustinEwan/GoTT/internal/proofs/fsm"
	"github.com/DustinEwan/GoTT/internal/ssaextract"
	"github.com/DustinEwan/GoTT/internal/tt"
)

const (
	fsmIntegrationPackage = "github.com/DustinEwan/GoTT/examples/fsm"
	fsmIntegrationID      = fsmIntegrationPackage + ".Step"
)

type fsmIntegrationFixture struct {
	fn       *ir.Function
	mapping  *ssaextract.Mapping
	want     ssaextract.Entrypoint
	property ssaextract.Property
	stateID  ir.ValueID
	eventID  ir.ValueID
	source   string
}

// TestFSMStepIntegration checks the actual extracted transition, its checked
// source-backed refinement, the TT safety certificate, and Go/TT agreement.
func TestFSMStepIntegration(t *testing.T) {
	fixture := newFSMIntegrationFixture(t)
	t.Logf("fsm.Step extracted CFG: entry=%s blocks=%d values=%d; root=%#v", fixture.fn.Entry.ID, len(fixture.fn.Blocks), len(fixture.fn.Values), fixture.mapping.Root.Term)

	if err := fsmproof.CheckFSMProof(); err != nil {
		t.Fatalf("fsmproof.CheckFSMProof() error = %v", err)
	}

	// Eval is a test oracle only. The implementation-level link is the checked
	// source-backed refinement above, not evaluation.
	for _, test := range fsmIntegrationTruthTable() {
		t.Run(fsmIntegrationCaseName(test.state, test.event), func(t *testing.T) {
			env := tt.Environment{
				"state": tt.BoolValue(test.state),
				"event": tt.BoolValue(test.event),
			}
			gotGo := fsmexample.Step(test.state, test.event)
			gotModel := evalFSMIntegrationBoolean(t, fsmproof.StepTerm(), env)
			gotRoot := evalFSMIntegrationBoolean(t, fixture.mapping.Root.Term, env)
			if gotGo != test.want || gotModel != test.want || gotRoot != test.want {
				t.Errorf("Step(%t, %t): Go=%t StepTerm=%t extracted root=%t, want %t", test.state, test.event, gotGo, gotModel, gotRoot, test.want)
			}
		})
	}
}

func fsmIntegrationTruthTable() []struct {
	state, event bool
	want         bool
} {
	return []struct {
		state, event bool
		want         bool
	}{
		{state: false, event: false, want: false},
		{state: false, event: true, want: false},
		{state: true, event: false, want: false},
		{state: true, event: true, want: true},
	}
}

func fsmIntegrationCaseName(state, event bool) string {
	if state {
		if event {
			return "state=true,event=true"
		}
		return "state=true,event=false"
	}
	if event {
		return "state=false,event=true"
	}
	return "state=false,event=false"
}

func evalFSMIntegrationBoolean(t *testing.T, term tt.Term, env tt.Environment) bool {
	t.Helper()
	value, err := tt.Eval(term, env)
	if err != nil {
		t.Fatalf("tt.Eval() error = %v", err)
	}
	result, ok := value.Bool()
	if !ok {
		t.Fatalf("tt.Eval() returned %s, want Bool", value.Type())
	}
	return result
}

// newFSMIntegrationFixture extracts and validates the production function.
// The returned mapping is checked with CheckFSMRefinement, never with the
// generic or synthetic IR exception.
func newFSMIntegrationFixture(t *testing.T) fsmIntegrationFixture {
	t.Helper()
	sourcePath := fsmIntegrationSourcePath(t)
	declaration, fset := fsmIntegrationDeclaration(t, sourcePath)
	contents, err := os.ReadFile(sourcePath)
	if err != nil {
		t.Fatalf("read production fsm source: %v", err)
	}
	contentsHash := sha256.Sum256(contents)

	fn, err := ssaextract.LoadAndExtract(fsmIntegrationPackage, "Step")
	if err != nil {
		t.Fatalf("LoadAndExtract(%q, Step) error = %v", fsmIntegrationPackage, err)
	}
	if fn == nil {
		t.Fatal("LoadAndExtract() returned a nil function")
	}
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatalf("ir.ValidateFunction() error = %v", err)
	}
	if fn.PackagePath != fsmIntegrationPackage || fn.Name != "Step" || fn.ID != fsmIntegrationID {
		t.Errorf("function identity = (%q, %q, %q), want (%q, Step, %q)", fn.PackagePath, fn.Name, fn.ID, fsmIntegrationPackage, fsmIntegrationID)
	}
	wantSignature := ir.Signature{
		Params:  []ir.Type{ir.TypeBool, ir.TypeBool},
		Results: []ir.Type{ir.TypeBool},
	}
	if !reflect.DeepEqual(fn.Signature, wantSignature) {
		t.Errorf("function signature = %+v, want %+v", fn.Signature, wantSignature)
	}

	declarationPosition := fset.PositionFor(declaration.Name.Pos(), false)
	wantPosition := ir.SourcePos{
		File:   declarationPosition.Filename,
		Line:   declarationPosition.Line,
		Column: declarationPosition.Column,
	}
	if fn.Position.Line != wantPosition.Line || fn.Position.Column != wantPosition.Column || !fsmIntegrationSamePath(fn.Position.File, wantPosition.File) {
		t.Errorf("declaration position = %+v, want %+v", fn.Position, wantPosition)
	}
	if !fsmIntegrationSamePath(fn.Source.Path, sourcePath) || !fsmIntegrationSamePath(fn.Position.File, sourcePath) {
		t.Errorf("source paths = (%q, %q), want real fsm.go %q", fn.Source.Path, fn.Position.File, sourcePath)
	}
	if fn.Source.Path != fn.Position.File {
		t.Errorf("source path = %q, declaration file = %q; want the same file", fn.Source.Path, fn.Position.File)
	}
	if fn.Source.SHA256 != contentsHash {
		t.Errorf("source SHA-256 = %x, want recomputed %x from %s", fn.Source.SHA256, contentsHash, sourcePath)
	}

	parameterSources := fsmIntegrationParameterSources(t, declaration, fset)
	orderedParameters := fsmIntegrationParameterValues(fn)
	if len(orderedParameters) != len(parameterSources) {
		t.Fatalf("IR parameter count = %d, want %d", len(orderedParameters), len(parameterSources))
	}
	bindings := make([]ssaextract.ParameterBinding, len(parameterSources))
	for i, source := range parameterSources {
		var matches []*ir.Value
		for _, value := range fn.Values {
			if value.Kind == ir.ValueParameter && value.Type == ir.TypeBool &&
				value.Source.Line == source.position.Line && value.Source.Column == source.position.Column &&
				fsmIntegrationSamePath(value.Source.File, source.position.Filename) {
				matches = append(matches, value)
			}
		}
		if len(matches) != 1 {
			t.Fatalf("parameter %s has %d source-position matches, want 1", source.name, len(matches))
		}
		if matches[0] != orderedParameters[i] {
			t.Errorf("parameter %s is not in signature order", source.name)
		}
		bindings[i] = ssaextract.ParameterBinding{Value: matches[0].ID, Name: source.name}
	}
	if len(bindings) != 2 || bindings[0].Name != "state" || bindings[1].Name != "event" {
		t.Fatalf("source-bound parameters = %+v, want state then event", bindings)
	}

	// The path and position were independently checked against the parsed source
	// and recomputed digest above. Use the extractor's exact path spelling in the
	// entrypoint so the source-backed identity comparison is precise.
	want := ssaextract.Entrypoint{
		PackagePath: fsmIntegrationPackage,
		Name:        "Step",
		ID:          fsmIntegrationID,
		Signature:   wantSignature,
		Source:      fn.Source,
		Position:    fn.Position,
		Params:      bindings,
	}
	mapping, err := ssaextract.Translate(fn, bindings)
	if err != nil {
		t.Fatalf("Translate(fsm.Step) error = %v", err)
	}
	if mapping == nil || mapping.Root == nil {
		t.Fatal("Translate(fsm.Step) returned a nil mapping or root")
	}
	if !reflect.DeepEqual(mapping.Entry, want) {
		t.Errorf("mapping entrypoint = %+v, want %+v", mapping.Entry, want)
	}

	// Pin the actual reachable CFG by value identity and operation structure,
	// rather than relying on SSA-generated names. The Boolean && is lowered to
	// branch(b1 on state), jump, and a merge phi selecting event or false.
	if len(fn.Blocks) != 3 || fn.Entry == nil || fn.Entry != fn.Blocks[0] {
		t.Fatalf("fsm.Step CFG has %d blocks or an invalid entry, want one entry and two successors", len(fn.Blocks))
	}
	entry := fn.Entry
	if len(entry.Instructions) != 1 || len(entry.Successors) != 2 {
		t.Fatalf("fsm.Step entry has %d instructions and %d successors, want branch with two successors", len(entry.Instructions), len(entry.Successors))
	}
	branch := entry.Instructions[0]
	if branch.Op != ir.OpBranch || branch.Result != nil || len(branch.Operands) != 1 || branch.Operands[0] != orderedParameters[0] {
		t.Fatalf("fsm.Step entry instruction = %+v, want branch on source-bound state", branch)
	}
	trueBlock, merge := entry.Successors[0], entry.Successors[1]
	if trueBlock == nil || merge == nil || trueBlock == merge {
		t.Fatal("fsm.Step branch has invalid true/false destinations")
	}
	if len(trueBlock.Instructions) != 1 || len(trueBlock.Successors) != 1 || trueBlock.Successors[0] != merge {
		t.Fatalf("fsm.Step true block has %d instructions and %d successors, want jump to merge", len(trueBlock.Instructions), len(trueBlock.Successors))
	}
	jump := trueBlock.Instructions[0]
	if jump.Op != ir.OpJump || jump.Result != nil || len(jump.Operands) != 0 {
		t.Errorf("fsm.Step true-block instruction = %+v, want jump", jump)
	}
	if len(merge.Instructions) != 2 || len(merge.Successors) != 0 {
		t.Fatalf("fsm.Step merge has %d instructions and %d successors, want phi/return with no successors", len(merge.Instructions), len(merge.Successors))
	}
	phiInstruction, returnInstruction := merge.Instructions[0], merge.Instructions[1]
	if phiInstruction.Op != ir.OpPhi || phiInstruction.Result == nil || phiInstruction.Phi == nil ||
		phiInstruction.Result.Kind != ir.ValuePhi || phiInstruction.Result.Type != ir.TypeBool ||
		phiInstruction.Phi.Result != phiInstruction.Result || len(phiInstruction.Phi.Inputs) != 2 {
		t.Fatalf("fsm.Step merge first instruction = %+v, want Boolean phi with two inputs", phiInstruction)
	}
	var falseValue *ir.Value
	for _, value := range fn.Values {
		if value.Kind == ir.ValueConstant && value.Type == ir.TypeBool && value.Constant != nil && !value.Constant.Bool {
			if falseValue != nil {
				t.Fatal("fsm.Step has more than one false Boolean constant")
			}
			falseValue = value
		}
	}
	if falseValue == nil {
		t.Fatal("fsm.Step has no false Boolean constant")
	}
	var sawFalseInput, sawEventInput bool
	for _, input := range phiInstruction.Phi.Inputs {
		switch {
		case input.Value == falseValue && input.Block == entry:
			sawFalseInput = true
		case input.Value == orderedParameters[1] && input.Block == trueBlock:
			sawEventInput = true
		default:
			t.Errorf("unexpected fsm.Step phi input value=%p block=%p", input.Value, input.Block)
		}
	}
	if !sawFalseInput || !sawEventInput {
		t.Errorf("fsm.Step phi inputs = %+v, want false from entry and event from true block", phiInstruction.Phi.Inputs)
	}
	if returnInstruction.Op != ir.OpReturn || returnInstruction.Result != nil || len(returnInstruction.Operands) != 1 || returnInstruction.Operands[0] != phiInstruction.Result {
		t.Errorf("fsm.Step merge second instruction = %+v, want return of phi result", returnInstruction)
	}

	wantRoot := fsmIntegrationIndependentStepTerm()
	if !reflect.DeepEqual(mapping.Root.Term, wantRoot) {
		t.Errorf("extracted root = %#v, want independently constructed %#v", mapping.Root.Term, wantRoot)
	}
	for i, binding := range bindings {
		valueMapping, ok := mapping.Root.Values[binding.Value]
		if !ok {
			t.Errorf("root mapping is missing parameter %s", binding.Name)
			continue
		}
		wantTerm := tt.Var{Name: binding.Name}
		if !reflect.DeepEqual(valueMapping.Term, wantTerm) || !fsmIntegrationCanonicalRefl(valueMapping.Proof) {
			t.Errorf("parameter %d mapping = %+v, want %#v with ProofRefl", i, valueMapping, wantTerm)
		}
	}

	property := ssaextract.Property{
		Expected: fsmproof.StepTerm(),
		Proof:    fsmproof.TransitionProof(),
	}
	if err := ssaextract.CheckFSMRefinement(fn, want, mapping, property); err != nil {
		t.Fatalf("ssaextract.CheckFSMRefinement(fsm.Step) error = %v", err)
	}
	return fsmIntegrationFixture{
		fn:       fn,
		mapping:  mapping,
		want:     want,
		property: property,
		stateID:  bindings[0].Value,
		eventID:  bindings[1].Value,
		source:   sourcePath,
	}
}

func fsmIntegrationIndependentStepTerm() tt.Term {
	return tt.If{
		Condition: tt.Var{Name: "state"},
		Then:      tt.Var{Name: "event"},
		Else:      tt.BoolConst{Value: false},
	}
}

func fsmIntegrationSourcePath(t *testing.T) string {
	t.Helper()
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok || thisFile == "" {
		t.Fatal("could not locate fsm_test.go")
	}
	root := filepath.Clean(filepath.Join(filepath.Dir(thisFile), "..", ".."))
	sourcePath, err := filepath.Abs(filepath.Join(root, "examples", "fsm", "fsm.go"))
	if err != nil {
		t.Fatalf("resolve production fsm source: %v", err)
	}
	return filepath.Clean(sourcePath)
}

func fsmIntegrationSamePath(got, want string) bool {
	if got == "" || want == "" {
		return false
	}
	if filepath.Clean(got) == filepath.Clean(want) {
		return true
	}
	gotInfo, gotErr := os.Stat(got)
	wantInfo, wantErr := os.Stat(want)
	return gotErr == nil && wantErr == nil && os.SameFile(gotInfo, wantInfo)
}

func fsmIntegrationDeclaration(t *testing.T, sourcePath string) (*ast.FuncDecl, *token.FileSet) {
	t.Helper()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, sourcePath, nil, 0)
	if err != nil {
		t.Fatalf("parse production fsm source: %v", err)
	}
	if file.Name == nil || file.Name.Name != "fsm" {
		t.Fatalf("production source package = %v, want fsm", file.Name)
	}
	for _, decl := range file.Decls {
		if candidate, ok := decl.(*ast.FuncDecl); ok && candidate.Recv == nil && candidate.Name.Name == "Step" {
			return candidate, fset
		}
	}
	t.Fatalf("production fsm source %s has no package-level Step declaration", sourcePath)
	return nil, nil
}

type fsmIntegrationParameterSource struct {
	name     string
	position token.Position
}

func fsmIntegrationParameterSources(t *testing.T, declaration *ast.FuncDecl, fset *token.FileSet) []fsmIntegrationParameterSource {
	t.Helper()
	if declaration.Type == nil || declaration.Type.Params == nil {
		t.Fatal("Step declaration has no parameter list")
	}
	var sources []fsmIntegrationParameterSource
	for _, field := range declaration.Type.Params.List {
		if !fsmIntegrationBoolSyntax(field.Type) || len(field.Names) == 0 {
			t.Fatalf("Step parameters must be named Bool parameters, got %+v", field)
		}
		for _, name := range field.Names {
			sources = append(sources, fsmIntegrationParameterSource{
				name:     name.Name,
				position: fset.PositionFor(name.Pos(), false),
			})
		}
	}
	if len(sources) != 2 || sources[0].name != "state" || sources[1].name != "event" {
		t.Fatalf("Step source parameters = %+v, want state then event", sources)
	}
	if declaration.Type.Results == nil || len(declaration.Type.Results.List) != 1 {
		t.Fatal("Step must have one result")
	}
	result := declaration.Type.Results.List[0]
	if len(result.Names) != 0 || !fsmIntegrationBoolSyntax(result.Type) {
		t.Fatal("Step result must be an unnamed Bool")
	}
	return sources
}

func fsmIntegrationBoolSyntax(expression ast.Expr) bool {
	identifier, ok := expression.(*ast.Ident)
	return ok && identifier.Name == "bool"
}

func fsmIntegrationParameterValues(fn *ir.Function) []*ir.Value {
	var parameters []*ir.Value
	for _, value := range fn.Values {
		if value.Kind == ir.ValueParameter {
			parameters = append(parameters, value)
		}
	}
	return parameters
}

func fsmIntegrationCanonicalRefl(proof tt.Proof) bool {
	return proof.Kind == tt.ProofRefl && proof.Variable == "" && len(proof.Cases) == 0
}

// TestFSMRefinementTampering uses a fresh deep copy for every case. The valid
// property is StepTerm plus TransitionProof; in particular it is not Root.Term
// plus Refl.
func TestFSMRefinementTampering(t *testing.T) {
	base := newFSMIntegrationFixture(t)
	tests := []struct {
		name   string
		want   error
		also   error
		mutate func(*fsmIntegrationFixture)
	}{
		{
			name: "function source path",
			want: ssaextract.ErrIdentity,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.fn.Source.Path += ".tampered"
			},
		},
		{
			name: "function source hash",
			want: ssaextract.ErrIdentity,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.fn.Source.SHA256[0] ^= 0xff
			},
		},
		{
			name: "want source path",
			want: ssaextract.ErrIdentity,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.want.Source.Path += ".tampered"
			},
		},
		{
			name: "mapping source hash",
			want: ssaextract.ErrMapping,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.mapping.Entry.Source.SHA256[0] ^= 0xff
			},
		},
		{
			name: "function package identity",
			want: ssaextract.ErrIdentity,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.fn.PackagePath = "example.com/tampered"
			},
		},
		{
			name: "want function name",
			want: ssaextract.ErrIdentity,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.want.Name = "NotStep"
			},
		},
		{
			name: "mapping function ID",
			want: ssaextract.ErrMapping,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.mapping.Entry.ID = "example.com/tampered.Step"
			},
		},
		{
			name: "function declaration position",
			want: ssaextract.ErrIdentity,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.fn.Position.Line++
			},
		},
		{
			name: "want declaration position",
			want: ssaextract.ErrIdentity,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.want.Position.Column++
			},
		},
		{
			name: "want parameter order",
			want: ssaextract.ErrIdentity,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.want.Params[0], fixture.want.Params[1] = fixture.want.Params[1], fixture.want.Params[0]
			},
		},
		{
			name: "coordinated parameter order",
			want: ssaextract.ErrIdentity,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.want.Params[0], fixture.want.Params[1] = fixture.want.Params[1], fixture.want.Params[0]
				fixture.mapping.Entry.Params[0], fixture.mapping.Entry.Params[1] = fixture.mapping.Entry.Params[1], fixture.mapping.Entry.Params[0]
			},
		},
		{
			name: "mapping root term",
			want: ssaextract.ErrMapping,
			also: tt.ErrTypeMismatch,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.mapping.Root.Term = tt.Var{Name: "state"}
			},
		},
		{
			name: "mapping parameter term",
			want: ssaextract.ErrMapping,
			also: tt.ErrTypeMismatch,
			mutate: func(fixture *fsmIntegrationFixture) {
				value := fixture.mapping.Root.Values[fixture.stateID]
				value.Term = tt.BoolConst{Value: true}
				fixture.mapping.Root.Values[fixture.stateID] = value
			},
		},
		{
			name: "mapping root proof",
			want: ssaextract.ErrMapping,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.mapping.Root.Proof = tt.Proof{}
			},
		},
		{
			name: "missing mapping root",
			want: ssaextract.ErrMapping,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.mapping.Root = nil
			},
		},
		{
			name: "changed property result",
			want: ssaextract.ErrMapping,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.property.Expected = tt.BoolConst{Value: true}
			},
		},
		{
			name: "missing property case",
			want: ssaextract.ErrMapping,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.property.Proof.Cases = fixture.property.Proof.Cases[:1]
			},
		},
		{
			name: "wrong property variable",
			want: ssaextract.ErrMapping,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.property.Proof.Variable = "missing"
			},
		},
		{
			name: "bad property leaf",
			want: ssaextract.ErrMapping,
			mutate: func(fixture *fsmIntegrationFixture) {
				inner := fixture.property.Proof.Cases[0].Proof
				inner.Cases[0].Proof = tt.Proof{}
				fixture.property.Proof.Cases[0].Proof = inner
			},
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fixture := cloneFSMIntegrationFixture(base)
			test.mutate(&fixture)
			err := ssaextract.CheckFSMRefinement(fixture.fn, fixture.want, fixture.mapping, fixture.property)
			fsmIntegrationRequireErrorIs(t, err, test.want)
			if test.also != nil {
				fsmIntegrationRequireErrorIs(t, err, test.also)
			}
		})
	}
}

// TestFSMRefinementPinsIndependentProperty exercises the actual APIs rather
// than merely inspecting the happy-path property. Every API must reject both
// a self-root property and an altered proof, while the exact independent
// property remains valid through production dispatch.
func TestFSMRefinementPinsIndependentProperty(t *testing.T) {
	base := newFSMIntegrationFixture(t)
	checks := []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "CheckFSMRefinement", check: ssaextract.CheckFSMRefinement},
		{name: "CheckRefinement", check: ssaextract.CheckRefinement},
		{name: "CheckSyntheticRefinement", check: ssaextract.CheckSyntheticRefinement},
	}
	for _, check := range checks {
		t.Run(check.name, func(t *testing.T) {
			valid := cloneFSMIntegrationFixture(base)
			if err := check.check(valid.fn, valid.want, valid.mapping, valid.property); err != nil {
				t.Fatalf("exact independent property error = %v", err)
			}

			self := cloneFSMIntegrationFixture(base)
			selfProperty := ssaextract.Property{
				Expected: self.mapping.Root.Term,
				Proof:    tt.Proof{Kind: tt.ProofRefl},
			}
			err := check.check(self.fn, self.want, self.mapping, selfProperty)
			fsmIntegrationRequireErrorIs(t, err, ssaextract.ErrMapping)

			altered := cloneFSMIntegrationFixture(base)
			alteredProperty := ssaextract.Property{
				Expected: fsmproof.StepTerm(),
				Proof:    tt.Proof{Kind: tt.ProofRefl},
			}
			err = check.check(altered.fn, altered.want, altered.mapping, alteredProperty)
			fsmIntegrationRequireErrorIs(t, err, ssaextract.ErrMapping)
		})
	}
}

// TestFSMRefinementRejectsCoordinatedProvenanceErasure covers coordinated
// identity and source-metadata changes through both dispatching APIs and the
// unconditional pinned API. Retained production identity/source evidence always
// selects the pinned checker, even when the remaining metadata is erased.
func TestFSMRefinementRejectsCoordinatedProvenanceErasure(t *testing.T) {
	base := newFSMIntegrationFixture(t)
	checks := []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "CheckFSMRefinement", check: ssaextract.CheckFSMRefinement},
		{name: "CheckRefinement", check: ssaextract.CheckRefinement},
		{name: "CheckSyntheticRefinement", check: ssaextract.CheckSyntheticRefinement},
	}
	mutations := []struct {
		name   string
		mutate func(*fsmIntegrationFixture)
	}{
		{
			name: "coordinated non-production identity with retained source",
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.fn.PackagePath = "example.com/tampered"
				fixture.fn.Name = "NotStep"
				fixture.fn.ID = "example.com/tampered.NotStep"
				fixture.want.PackagePath = fixture.fn.PackagePath
				fixture.want.Name = fixture.fn.Name
				fixture.want.ID = fixture.fn.ID
				fixture.mapping.Entry.PackagePath = fixture.fn.PackagePath
				fixture.mapping.Entry.Name = fixture.fn.Name
				fixture.mapping.Entry.ID = fixture.fn.ID
			},
		},
		{
			name: "coordinated identity and missing source paths",
			mutate: func(fixture *fsmIntegrationFixture) {
				missing := filepath.Join(t.TempDir(), "erased", "fsm.go")
				fixture.fn.PackagePath = "example.com/tampered"
				fixture.fn.Name = "NotStep"
				fixture.fn.ID = "example.com/tampered.NotStep"
				fixture.fn.Source.Path = missing
				fixture.fn.Position.File = missing
				fixture.want.PackagePath = fixture.fn.PackagePath
				fixture.want.Name = fixture.fn.Name
				fixture.want.ID = fixture.fn.ID
				fixture.want.Source.Path = missing
				fixture.want.Position.File = missing
				fixture.mapping.Entry.PackagePath = fixture.fn.PackagePath
				fixture.mapping.Entry.Name = fixture.fn.Name
				fixture.mapping.Entry.ID = fixture.fn.ID
				fixture.mapping.Entry.Source.Path = missing
				fixture.mapping.Entry.Position.File = missing
			},
		},
		{
			name: "production identity with fully erased source metadata",
			mutate: func(fixture *fsmIntegrationFixture) {
				for _, entry := range []*ssaextract.Entrypoint{&fixture.want, &fixture.mapping.Entry} {
					entry.Source = ir.SourceFile{}
					entry.Position = ir.SourcePos{}
				}
				fixture.fn.Source = ir.SourceFile{}
				fixture.fn.Position = ir.SourcePos{}
				for _, value := range fixture.fn.Values {
					value.Source = ir.SourcePos{}
				}
				for _, block := range fixture.fn.Blocks {
					for _, instruction := range block.Instructions {
						instruction.Source = ir.SourcePos{}
					}
				}
			},
		},
		{
			name: "partial position erasure",
			mutate: func(fixture *fsmIntegrationFixture) {
				for _, entry := range []*ssaextract.Entrypoint{&fixture.want, &fixture.mapping.Entry} {
					entry.Source = ir.SourceFile{}
					entry.Position.File = ""
				}
				fixture.fn.Source = ir.SourceFile{}
				fixture.fn.Position.File = ""
			},
		},
		{
			name: "erased declaration line and column",
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.fn.Position.Line = 0
				fixture.fn.Position.Column = 0
				fixture.want.Position.Line = 0
				fixture.want.Position.Column = 0
				fixture.mapping.Entry.Position.Line = 0
				fixture.mapping.Entry.Position.Column = 0
			},
		},
	}
	for _, mutation := range mutations {
		for _, check := range checks {
			t.Run(mutation.name+"/"+check.name, func(t *testing.T) {
				fixture := cloneFSMIntegrationFixture(base)
				mutation.mutate(&fixture)
				err := check.check(fixture.fn, fixture.want, fixture.mapping, fixture.property)
				fsmIntegrationRequireErrorIs(t, err, ssaextract.ErrIdentity)
			})
		}
	}
}

// TestFSMErasedProductionShapeStaysPinned verifies that erasing all identity
// and source/position metadata cannot turn the exact production Step CFG into
// synthetic IR. Every API fails closed on the missing source identity for both
// an attack self-property and the valid independent production property.
func TestFSMErasedProductionShapeStaysPinned(t *testing.T) {
	fixture := cloneFSMIntegrationFixture(newFSMIntegrationFixture(t))
	fixture.fn.PackagePath, fixture.fn.Name, fixture.fn.ID = "", "", ""
	fixture.fn.Source, fixture.fn.Position = ir.SourceFile{}, ir.SourcePos{}
	for _, entry := range []*ssaextract.Entrypoint{&fixture.want, &fixture.mapping.Entry} {
		entry.PackagePath, entry.Name, entry.ID = "", "", ""
		entry.Source, entry.Position = ir.SourceFile{}, ir.SourcePos{}
	}
	for _, value := range fixture.fn.Values {
		value.Source = ir.SourcePos{}
	}
	for _, block := range fixture.fn.Blocks {
		for _, instruction := range block.Instructions {
			instruction.Source = ir.SourcePos{}
		}
	}

	properties := []struct {
		name     string
		property ssaextract.Property
	}{
		{
			name: "self-root ProofRefl",
			property: ssaextract.Property{
				Expected: fixture.mapping.Root.Term,
				Proof:    tt.Proof{Kind: tt.ProofRefl},
			},
		},
		{
			name: "independent pinned property",
			property: ssaextract.Property{
				Expected: fsmproof.StepTerm(),
				Proof:    fsmproof.TransitionProof(),
			},
		},
	}
	checks := []struct {
		name  string
		check func(*ir.Function, ssaextract.Entrypoint, *ssaextract.Mapping, ssaextract.Property) error
	}{
		{name: "CheckFSMRefinement", check: ssaextract.CheckFSMRefinement},
		{name: "CheckRefinement", check: ssaextract.CheckRefinement},
		{name: "CheckSyntheticRefinement", check: ssaextract.CheckSyntheticRefinement},
	}
	for _, check := range checks {
		for _, property := range properties {
			t.Run(check.name+"/"+property.name, func(t *testing.T) {
				err := check.check(fixture.fn, fixture.want, fixture.mapping, property.property)
				fsmIntegrationRequireErrorIs(t, err, ssaextract.ErrIdentity)
			})
		}
	}
}

// TestFSMSyntheticExceptionForMetadataFreeNonproductionShape verifies the
// synthetic exception remains available for a genuinely handcrafted graph that
// does not match a production shape. Its function identity and all source and
// position metadata are zero; only this non-production control may use a
// self-root/ProofRefl property through CheckSyntheticRefinement.
func TestFSMSyntheticExceptionForMetadataFreeNonproductionShape(t *testing.T) {
	left := &ir.Value{ID: "left", Type: ir.TypeBool, Kind: ir.ValueParameter}
	right := &ir.Value{ID: "right", Type: ir.TypeBool, Kind: ir.ValueParameter}
	result := &ir.Value{ID: "result", Type: ir.TypeBool, Kind: ir.ValueInstruction}
	operation := &ir.Instruction{Op: ir.OpOr, Result: result, Operands: []*ir.Value{left, right}}
	entry := &ir.Block{ID: "entry", Instructions: []*ir.Instruction{
		operation,
		{Op: ir.OpReturn, Operands: []*ir.Value{result}},
	}}
	fn := &ir.Function{
		Signature: ir.Signature{Params: []ir.Type{ir.TypeBool, ir.TypeBool}, Results: []ir.Type{ir.TypeBool}},
		Entry:     entry,
		Blocks:    []*ir.Block{entry},
		Values:    []*ir.Value{left, right, result},
	}
	mapping, err := ssaextract.Translate(fn, []ssaextract.ParameterBinding{
		{Value: "left", Name: "left"},
		{Value: "right", Name: "right"},
	})
	if err != nil {
		t.Fatalf("Translate(handcrafted non-production function) error = %v", err)
	}
	property := ssaextract.Property{Expected: mapping.Root.Term, Proof: tt.Proof{Kind: tt.ProofRefl}}
	if err := ssaextract.CheckSyntheticRefinement(fn, mapping.Entry, mapping, property); err != nil {
		t.Fatalf("metadata-free non-production synthetic exception error = %v", err)
	}
	fsmIntegrationRequireErrorIs(t, ssaextract.CheckRefinement(fn, mapping.Entry, mapping, property), ssaextract.ErrIdentity)
}

// TestFSMRefinementPinsExtractedCFGAndParameterSources uses retranslation for
// block metadata mutations so the independent certificate checker would accept
// the renamed/reordered equivalent CFG. Those cases isolate the explicit
// extracted-CFG pin rather than relying on a root/property mismatch.
func TestFSMRefinementPinsExtractedCFGAndParameterSources(t *testing.T) {
	base := newFSMIntegrationFixture(t)
	tests := []struct {
		name        string
		retranslate bool
		mutate      func(*fsmIntegrationFixture)
	}{
		{
			name:        "renamed extracted block",
			retranslate: true,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.fn.Blocks[1].ID = "renamed-b1"
			},
		},
		{
			name:        "reordered extracted blocks",
			retranslate: true,
			mutate: func(fixture *fsmIntegrationFixture) {
				fixture.fn.Blocks[1], fixture.fn.Blocks[2] = fixture.fn.Blocks[2], fixture.fn.Blocks[1]
			},
		},
		{
			name: "erased state parameter source",
			mutate: func(fixture *fsmIntegrationFixture) {
				for _, value := range fixture.fn.Values {
					if value.ID == fixture.stateID {
						value.Source = ir.SourcePos{}
					}
				}
			},
		},
		{
			name: "swapped parameter source positions",
			mutate: func(fixture *fsmIntegrationFixture) {
				var state, event *ir.Value
				for _, value := range fixture.fn.Values {
					if value.ID == fixture.stateID {
						state = value
					}
					if value.ID == fixture.eventID {
						event = value
					}
				}
				if state == nil || event == nil {
					t.Fatal("missing source-bound Step parameters")
				}
				state.Source, event.Source = event.Source, state.Source
			},
		},
		{
			name: "reversed IR parameter order",
			mutate: func(fixture *fsmIntegrationFixture) {
				stateIndex, eventIndex := -1, -1
				for i, value := range fixture.fn.Values {
					if value.ID == fixture.stateID {
						stateIndex = i
					}
					if value.ID == fixture.eventID {
						eventIndex = i
					}
				}
				if stateIndex < 0 || eventIndex < 0 {
					t.Fatal("missing source-bound Step parameters")
				}
				fixture.fn.Values[stateIndex], fixture.fn.Values[eventIndex] = fixture.fn.Values[eventIndex], fixture.fn.Values[stateIndex]
			},
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fixture := cloneFSMIntegrationFixture(base)
			test.mutate(&fixture)
			if test.retranslate {
				mapping, err := ssaextract.Translate(fixture.fn, fixture.want.Params)
				if err != nil {
					t.Fatalf("Translate(mutated equivalent CFG) error = %v", err)
				}
				fixture.mapping = mapping
				fixture.want = mapping.Entry
			}
			err := ssaextract.CheckFSMRefinement(fixture.fn, fixture.want, fixture.mapping, fixture.property)
			fsmIntegrationRequireErrorIs(t, err, ssaextract.ErrMapping)
		})
	}
}

func fsmIntegrationRequireErrorIs(t *testing.T, err, want error) {
	t.Helper()
	if err == nil {
		t.Fatalf("CheckRefinement() returned nil error, want %v", want)
	}
	if !errors.Is(err, want) {
		t.Fatalf("refinement check error = %v, want errors.Is(_, %v)", err, want)
	}
}

func cloneFSMIntegrationFixture(base fsmIntegrationFixture) fsmIntegrationFixture {
	return fsmIntegrationFixture{
		fn:       cloneFSMIntegrationFunction(base.fn),
		mapping:  cloneFSMIntegrationMapping(base.mapping),
		want:     cloneFSMIntegrationEntrypoint(base.want),
		property: cloneFSMIntegrationProperty(base.property),
		stateID:  base.stateID,
		eventID:  base.eventID,
		source:   base.source,
	}
}

func cloneFSMIntegrationFunction(fn *ir.Function) *ir.Function {
	if fn == nil {
		return nil
	}
	out := *fn
	out.Signature.Params = cloneFSMIntegrationTypes(fn.Signature.Params)
	out.Signature.Results = cloneFSMIntegrationTypes(fn.Signature.Results)
	out.Values = make([]*ir.Value, len(fn.Values))
	values := make(map[*ir.Value]*ir.Value, len(fn.Values))
	for i, value := range fn.Values {
		if value == nil {
			continue
		}
		cloned := *value
		if value.Constant != nil {
			constant := *value.Constant
			cloned.Constant = &constant
		}
		values[value] = &cloned
		out.Values[i] = &cloned
	}

	out.Blocks = make([]*ir.Block, len(fn.Blocks))
	blocks := make(map[*ir.Block]*ir.Block, len(fn.Blocks))
	for i, block := range fn.Blocks {
		if block == nil {
			continue
		}
		cloned := *block
		blocks[block] = &cloned
		out.Blocks[i] = &cloned
	}
	out.Entry = blocks[fn.Entry]
	for _, block := range fn.Blocks {
		if block == nil {
			continue
		}
		clonedBlock := blocks[block]
		clonedBlock.Successors = make([]*ir.Block, len(block.Successors))
		for j, successor := range block.Successors {
			clonedBlock.Successors[j] = blocks[successor]
		}
		clonedBlock.Instructions = make([]*ir.Instruction, len(block.Instructions))
		for j, instruction := range block.Instructions {
			if instruction == nil {
				continue
			}
			clonedInstruction := *instruction
			clonedInstruction.Operands = make([]*ir.Value, len(instruction.Operands))
			for k, operand := range instruction.Operands {
				clonedInstruction.Operands[k] = values[operand]
			}
			if instruction.Result != nil {
				clonedInstruction.Result = values[instruction.Result]
			}
			if instruction.Phi != nil {
				phi := *instruction.Phi
				phi.Result = values[phi.Result]
				phi.Inputs = make([]ir.PhiInput, len(instruction.Phi.Inputs))
				for k, input := range instruction.Phi.Inputs {
					input.Value = values[input.Value]
					input.Block = blocks[input.Block]
					phi.Inputs[k] = input
				}
				clonedInstruction.Phi = &phi
			}
			clonedBlock.Instructions[j] = &clonedInstruction
		}
	}
	return &out
}

func cloneFSMIntegrationTypes(in []ir.Type) []ir.Type {
	if in == nil {
		return nil
	}
	out := make([]ir.Type, len(in))
	copy(out, in)
	return out
}

func cloneFSMIntegrationEntrypoint(entry ssaextract.Entrypoint) ssaextract.Entrypoint {
	out := entry
	out.Signature.Params = cloneFSMIntegrationTypes(entry.Signature.Params)
	out.Signature.Results = cloneFSMIntegrationTypes(entry.Signature.Results)
	out.Params = append([]ssaextract.ParameterBinding(nil), entry.Params...)
	return out
}

func cloneFSMIntegrationMapping(mapping *ssaextract.Mapping) *ssaextract.Mapping {
	if mapping == nil {
		return nil
	}
	out := *mapping
	out.Entry = cloneFSMIntegrationEntrypoint(mapping.Entry)
	out.Root = cloneFSMIntegrationBlockMapping(mapping.Root)
	return &out
}

func cloneFSMIntegrationBlockMapping(block *ssaextract.BlockMapping) *ssaextract.BlockMapping {
	if block == nil {
		return nil
	}
	out := *block
	out.Values = make(map[ir.ValueID]ssaextract.ValueMapping, len(block.Values))
	for id, value := range block.Values {
		value.Term = cloneFSMIntegrationTerm(value.Term)
		value.Proof = cloneFSMIntegrationProof(value.Proof)
		out.Values[id] = value
	}
	out.True = cloneFSMIntegrationBlockMapping(block.True)
	out.False = cloneFSMIntegrationBlockMapping(block.False)
	out.Next = cloneFSMIntegrationBlockMapping(block.Next)
	return &out
}

func cloneFSMIntegrationProperty(property ssaextract.Property) ssaextract.Property {
	property.Expected = cloneFSMIntegrationTerm(property.Expected)
	property.Proof = cloneFSMIntegrationProof(property.Proof)
	return property
}

func cloneFSMIntegrationProof(proof tt.Proof) tt.Proof {
	out := proof
	if proof.Cases != nil {
		out.Cases = make([]tt.ProofCase, len(proof.Cases))
		for i, proofCase := range proof.Cases {
			proofCase.Proof = cloneFSMIntegrationProof(proofCase.Proof)
			out.Cases[i] = proofCase
		}
	}
	return out
}

func cloneFSMIntegrationTerm(term tt.Term) tt.Term {
	switch value := term.(type) {
	case tt.BoolConst:
		return value
	case tt.UnitConst:
		return value
	case tt.Var:
		return value
	case tt.Fun:
		value.Body = cloneFSMIntegrationTerm(value.Body)
		return value
	case tt.App:
		value.Function = cloneFSMIntegrationTerm(value.Function)
		value.Argument = cloneFSMIntegrationTerm(value.Argument)
		return value
	case tt.If:
		value.Condition = cloneFSMIntegrationTerm(value.Condition)
		value.Then = cloneFSMIntegrationTerm(value.Then)
		value.Else = cloneFSMIntegrationTerm(value.Else)
		return value
	case tt.Eq:
		value.Left = cloneFSMIntegrationTerm(value.Left)
		value.Right = cloneFSMIntegrationTerm(value.Right)
		return value
	case *tt.BoolConst:
		if value == nil {
			return (*tt.BoolConst)(nil)
		}
		cloned := *value
		return &cloned
	case *tt.UnitConst:
		if value == nil {
			return (*tt.UnitConst)(nil)
		}
		cloned := *value
		return &cloned
	case *tt.Var:
		if value == nil {
			return (*tt.Var)(nil)
		}
		cloned := *value
		return &cloned
	case *tt.Fun:
		if value == nil {
			return (*tt.Fun)(nil)
		}
		cloned := *value
		cloned.Body = cloneFSMIntegrationTerm(value.Body)
		return &cloned
	case *tt.App:
		if value == nil {
			return (*tt.App)(nil)
		}
		cloned := *value
		cloned.Function = cloneFSMIntegrationTerm(value.Function)
		cloned.Argument = cloneFSMIntegrationTerm(value.Argument)
		return &cloned
	case *tt.If:
		if value == nil {
			return (*tt.If)(nil)
		}
		cloned := *value
		cloned.Condition = cloneFSMIntegrationTerm(value.Condition)
		cloned.Then = cloneFSMIntegrationTerm(value.Then)
		cloned.Else = cloneFSMIntegrationTerm(value.Else)
		return &cloned
	case *tt.Eq:
		if value == nil {
			return (*tt.Eq)(nil)
		}
		cloned := *value
		cloned.Left = cloneFSMIntegrationTerm(value.Left)
		cloned.Right = cloneFSMIntegrationTerm(value.Right)
		return &cloned
	case nil:
		return nil
	default:
		panic("unexpected TT term in integration fixture")
	}
}
