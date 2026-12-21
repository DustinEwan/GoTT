package integration_test

import (
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"testing"

	"github.com/DustinEwan/GoTT/internal/ir"
	guardproof "github.com/DustinEwan/GoTT/internal/proofs/guard"
	"github.com/DustinEwan/GoTT/internal/ssaextract"
)

const guardPackagePath = "github.com/DustinEwan/GoTT/examples/guard"

// TestGuardAllowIntegration checks the checked TT certificate and the actual
// Allow entrypoint's extracted IR structure. Together with the direct Go
// differential tests, this is TT-model proof plus Go differential testing and
// extracted-IR structural checking only: NOT an SSA-to-TT refinement or an
// implementation-level proof.
func TestGuardAllowIntegration(t *testing.T) {
	sourcePath := guardSourcePath(t)
	fn, err := ssaextract.LoadAndExtract(guardPackagePath, "Allow")
	if err != nil {
		t.Fatalf("LoadAndExtract(%q, %q) error = %v", guardPackagePath, "Allow", err)
	}
	if fn == nil {
		t.Fatal("LoadAndExtract() returned a nil function")
	}
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatalf("ir.ValidateFunction() error = %v", err)
	}

	if fn.PackagePath != guardPackagePath || fn.Name != "Allow" || fn.ID != guardPackagePath+".Allow" {
		t.Errorf("function identity = (%q, %q, %q), want (%q, %q, %q)", fn.PackagePath, fn.Name, fn.ID, guardPackagePath, "Allow", guardPackagePath+".Allow")
	}
	wantSignature := ir.Signature{
		Params:  []ir.Type{ir.TypeBool, ir.TypeBool},
		Results: []ir.Type{ir.TypeBool},
	}
	if !reflect.DeepEqual(fn.Signature, wantSignature) {
		t.Errorf("function signature = %+v, want %+v", fn.Signature, wantSignature)
	}

	declaration, fset := guardDeclaration(t, sourcePath)
	wantPosition := fset.PositionFor(declaration.Name.Pos(), false)
	if fn.Position.Line != wantPosition.Line || fn.Position.Column != wantPosition.Column || !sameGuardSource(fn.Position.File, wantPosition.Filename) {
		t.Errorf("declaration position = %+v, want file %q at line %d, column %d", fn.Position, wantPosition.Filename, wantPosition.Line, wantPosition.Column)
	}
	wantSource, err := ir.HashFile(sourcePath)
	if err != nil {
		t.Fatalf("ir.HashFile(%q) error = %v", sourcePath, err)
	}
	if !sameGuardSource(fn.Source.Path, sourcePath) || !sameGuardSource(fn.Position.File, sourcePath) {
		t.Errorf("source paths = (%q, %q), want real guard.go %q", fn.Source.Path, fn.Position.File, sourcePath)
	}
	if fn.Source.Path != fn.Position.File {
		t.Errorf("source path = %q, declaration file = %q; want the same file", fn.Source.Path, fn.Position.File)
	}
	if fn.Source.SHA256 != wantSource.SHA256 {
		t.Errorf("source SHA-256 = %x, want %x from %s", fn.Source.SHA256, wantSource.SHA256, sourcePath)
	}

	// Parameter names are not IR values, so use their source positions only to
	// associate the two parameters with the production declaration. The CFG
	// checks below use value identity, not SSA names, block names, or ordering.
	active := guardParameterValue(t, fn, declaration, fset, "active")
	pending := guardParameterValue(t, fn, declaration, fset, "pending")

	checkGuardAllowCFG(t, fn, active, pending)

	if err := guardproof.CheckAllowProof(); err != nil {
		t.Fatalf("guardproof.CheckAllowProof() error = %v", err)
	}
}

func guardSourcePath(t *testing.T) string {
	t.Helper()
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok {
		t.Fatal("could not locate guard_test.go")
	}
	root := filepath.Clean(filepath.Join(filepath.Dir(thisFile), "..", ".."))
	sourcePath, err := filepath.Abs(filepath.Join(root, "examples", "guard", "guard.go"))
	if err != nil {
		t.Fatalf("resolve production guard source: %v", err)
	}
	return filepath.Clean(sourcePath)
}

func sameGuardSource(got, want string) bool {
	if filepath.Clean(got) == filepath.Clean(want) {
		return true
	}
	gotInfo, gotErr := os.Stat(got)
	wantInfo, wantErr := os.Stat(want)
	return gotErr == nil && wantErr == nil && os.SameFile(gotInfo, wantInfo)
}

func guardDeclaration(t *testing.T, sourcePath string) (*ast.FuncDecl, *token.FileSet) {
	t.Helper()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, sourcePath, nil, 0)
	if err != nil {
		t.Fatalf("parse production guard source: %v", err)
	}
	for _, decl := range file.Decls {
		if declaration, ok := decl.(*ast.FuncDecl); ok && declaration.Recv == nil && declaration.Name.Name == "Allow" {
			return declaration, fset
		}
	}
	t.Fatalf("production guard source %s has no package-level Allow declaration", sourcePath)
	return nil, nil
}

func guardParameterValue(t *testing.T, fn *ir.Function, declaration *ast.FuncDecl, fset *token.FileSet, name string) *ir.Value {
	t.Helper()
	var identifier *ast.Ident
	for _, field := range declaration.Type.Params.List {
		for _, candidate := range field.Names {
			if candidate.Name == name {
				identifier = candidate
			}
		}
	}
	if identifier == nil {
		t.Fatalf("Allow declaration has no %s parameter", name)
	}
	position := fset.PositionFor(identifier.Pos(), false)
	var found *ir.Value
	for _, value := range fn.Values {
		if value.Kind != ir.ValueParameter || value.Type != ir.TypeBool || value.Source.Line != position.Line || value.Source.Column != position.Column || !sameGuardSource(value.Source.File, position.Filename) {
			continue
		}
		if found != nil {
			t.Fatalf("multiple IR parameters have the source position of %s", name)
		}
		found = value
	}
	if found == nil {
		t.Fatalf("no extracted Boolean parameter has the source position of %s", name)
	}
	return found
}

func checkGuardAllowCFG(t *testing.T, fn *ir.Function, active, pending *ir.Value) {
	t.Helper()

	registered := make(map[*ir.Block]struct{}, len(fn.Blocks))
	for _, block := range fn.Blocks {
		registered[block] = struct{}{}
	}
	if fn.Entry == nil {
		t.Fatal("function has a nil entry block")
	}
	if _, ok := registered[fn.Entry]; !ok {
		t.Fatalf("entry block %q is not stored in fn.Blocks", fn.Entry.ID)
	}

	// Walk only from the declared entry. In particular, an expected branch in
	// an unreachable block must not satisfy the CFG checks below.
	reachable := make(map[*ir.Block]struct{}, len(fn.Blocks))
	worklist := []*ir.Block{fn.Entry}
	for len(worklist) != 0 {
		block := worklist[0]
		worklist = worklist[1:]
		if _, seen := reachable[block]; seen {
			continue
		}
		reachable[block] = struct{}{}
		for _, successor := range block.Successors {
			if _, ok := registered[successor]; !ok {
				t.Fatalf("block %q has successor %p outside fn.Blocks", block.ID, successor)
			}
			worklist = append(worklist, successor)
		}
	}
	for _, block := range fn.Blocks {
		if _, ok := reachable[block]; !ok {
			t.Fatalf("stored block %q is unreachable from fn.Entry", block.ID)
		}
	}
	if len(reachable) != 3 || len(fn.Blocks) != 3 {
		t.Errorf("Allow CFG has %d reachable blocks and %d stored blocks, want exactly 3 of each", len(reachable), len(fn.Blocks))
	}

	requireGuardInstructionSequence(t, fn.Entry, ir.OpBranch)
	branch := fn.Entry.Instructions[0]
	if len(branch.Operands) != 1 || branch.Operands[0] != pending {
		t.Errorf("entry branch condition = %+v, want the pending parameter", branch.Operands)
	}
	if len(fn.Entry.Successors) != 2 {
		t.Fatalf("entry branch successor count = %d, want true and false successors", len(fn.Entry.Successors))
	}
	trueBlock, falseBlock := fn.Entry.Successors[0], fn.Entry.Successors[1]
	if trueBlock == falseBlock {
		t.Fatal("true and false branch successors are the same block")
	}

	requireGuardInstructionSequence(t, trueBlock, ir.OpReturn)
	if len(trueBlock.Successors) != 0 {
		t.Errorf("true successor has %d successors after return, want none", len(trueBlock.Successors))
	}
	trueReturn := trueBlock.Instructions[0]
	if len(trueReturn.Operands) != 1 || !isBoolConstant(trueReturn.Operands[0], false) {
		t.Errorf("true successor return operands = %+v, want constant false", trueReturn.Operands)
	}

	requireGuardInstructionSequence(t, falseBlock, ir.OpReturn)
	if len(falseBlock.Successors) != 0 {
		t.Errorf("false successor has %d successors after return, want none", len(falseBlock.Successors))
	}
	falseReturn := falseBlock.Instructions[0]
	if len(falseReturn.Operands) != 1 || falseReturn.Operands[0] != active {
		t.Errorf("false successor return operands = %+v, want the active parameter", falseReturn.Operands)
	}
}

func requireGuardInstructionSequence(t *testing.T, block *ir.Block, operations ...ir.Op) {
	t.Helper()
	if block == nil {
		t.Fatal("reachable CFG block is nil")
	}
	if len(block.Instructions) != len(operations) {
		t.Fatalf("block %q has %d instructions, want exactly %d", block.ID, len(block.Instructions), len(operations))
	}
	for i, operation := range operations {
		instruction := block.Instructions[i]
		if instruction.Op != operation {
			t.Fatalf("block %q instruction %d operation = %q, want %q", block.ID, i, instruction.Op, operation)
		}
		if instruction.Result != nil {
			t.Errorf("block %q instruction %d has a result, want a control-flow instruction with no result", block.ID, i)
		}
	}
}

func isBoolConstant(value *ir.Value, want bool) bool {
	return value != nil && value.Kind == ir.ValueConstant && value.Type == ir.TypeBool &&
		value.Constant != nil && value.Constant.Type == ir.TypeBool && value.Constant.Bool == want
}
