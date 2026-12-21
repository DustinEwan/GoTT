package ssaextract_test

import (
	"crypto/sha256"
	"go/ast"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/internal/ir"
	"github.com/DustinEwan/GoTT/internal/ssaextract"
	"golang.org/x/tools/go/packages"
)

const testModule = "example.com/ssaextracttest"

// writeTinyModule creates all inputs needed by the loaders at test runtime.
// Keeping the module in t.TempDir also keeps package loading isolated from the
// repository's own module and source files.
func writeTinyModule(t *testing.T, source string) (dir, sourcePath string, contents []byte) {
	t.Helper()
	dir = t.TempDir()
	goMod := []byte("module " + testModule + "\n\ngo 1.23\n")
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), goMod, 0o600); err != nil {
		t.Fatalf("write go.mod: %v", err)
	}
	contents = []byte(source)
	sourcePath = filepath.Join(dir, "tiny.go")
	if err := os.WriteFile(sourcePath, contents, 0o600); err != nil {
		t.Fatalf("write source: %v", err)
	}
	return dir, sourcePath, contents
}

func loadPackages(t *testing.T, dir string) []*packages.Package {
	t.Helper()
	loaded, err := packages.Load(&packages.Config{
		Mode: packages.LoadSyntax,
		Dir:  dir,
		Env:  append(os.Environ(), "GOWORK=off"),
	}, ".")
	if err != nil {
		t.Fatalf("packages.Load() error = %v", err)
	}
	if len(loaded) != 1 {
		t.Fatalf("packages.Load() returned %d packages, want 1", len(loaded))
	}
	return loaded
}

func loadPackage(t *testing.T, dir string) *packages.Package {
	t.Helper()
	pkg := loadPackages(t, dir)[0]
	if len(pkg.Errors) != 0 {
		t.Fatalf("packages.Load() package errors = %v", pkg.Errors)
	}
	return pkg
}

func extractFunction(t *testing.T, pkg *packages.Package, name string) *ir.Function {
	t.Helper()
	fn, err := ssaextract.ExtractFunction(pkg, name)
	if err != nil {
		t.Fatalf("ExtractFunction(%q) error = %v", name, err)
	}
	if fn == nil {
		t.Fatalf("ExtractFunction(%q) returned nil function", name)
	}
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatalf("ir.ValidateFunction(%q) error = %v", name, err)
	}
	return fn
}

func checkIdentityAndSource(t *testing.T, pkg *packages.Package, fn *ir.Function, name string, contents []byte) {
	t.Helper()
	if pkg.PkgPath == "" {
		t.Fatal("loaded package has an empty package path")
	}
	if fn.PackagePath != pkg.PkgPath {
		t.Errorf("function package path = %q, want %q", fn.PackagePath, pkg.PkgPath)
	}
	if fn.Name != name {
		t.Errorf("function name = %q, want %q", fn.Name, name)
	}
	if want := pkg.PkgPath + "." + name; fn.ID != want {
		t.Errorf("function ID = %q, want %q", fn.ID, want)
	}
	if pkg.Types.Scope().Lookup(name) == nil {
		t.Errorf("loaded package has no declared function %q", name)
	}

	var declaration *ast.FuncDecl
	for _, file := range pkg.Syntax {
		for _, decl := range file.Decls {
			if candidate, ok := decl.(*ast.FuncDecl); ok && candidate.Name.Name == name {
				declaration = candidate
				break
			}
		}
	}
	if declaration == nil {
		t.Fatalf("could not find declaration for %q in loaded syntax", name)
	}
	// SSA function positions identify the declared function name.
	physical := pkg.Fset.PositionFor(declaration.Name.Pos(), false)
	wantPosition := ir.SourcePos{File: physical.Filename, Line: physical.Line, Column: physical.Column}
	if fn.Position != wantPosition {
		t.Errorf("function declaration position = %+v, want %+v", fn.Position, wantPosition)
	}
	if fn.Source.Path != wantPosition.File {
		t.Errorf("source path = %q, want %q", fn.Source.Path, wantPosition.File)
	}
	wantHash := sha256.Sum256(contents)
	if fn.Source.SHA256 != wantHash {
		t.Errorf("source hash = %x, want %x", fn.Source.SHA256, wantHash)
	}
	if fn.Source.SHA256 == ([sha256.Size]byte{}) {
		t.Error("source hash is zero")
	}
}

type locatedInstruction struct {
	block       *ir.Block
	instruction *ir.Instruction
}

func allInstructions(fn *ir.Function) []locatedInstruction {
	var result []locatedInstruction
	for _, block := range fn.Blocks {
		for _, instruction := range block.Instructions {
			result = append(result, locatedInstruction{block: block, instruction: instruction})
		}
	}
	return result
}

func instructionsWithOp(fn *ir.Function, op ir.Op) []locatedInstruction {
	var result []locatedInstruction
	for _, located := range allInstructions(fn) {
		if located.instruction.Op == op {
			result = append(result, located)
		}
	}
	return result
}

func onlyInstruction(t *testing.T, fn *ir.Function, op ir.Op) locatedInstruction {
	t.Helper()
	found := instructionsWithOp(fn, op)
	if len(found) != 1 {
		t.Fatalf("found %d %q instructions, want exactly one", len(found), op)
	}
	return found[0]
}

func valuesOfKind(fn *ir.Function, kind ir.ValueKind) []*ir.Value {
	var result []*ir.Value
	for _, value := range fn.Values {
		if value.Kind == kind {
			result = append(result, value)
		}
	}
	return result
}

func isIntConstant(value *ir.Value, want int64) bool {
	return value != nil && value.Kind == ir.ValueConstant && value.Type == ir.TypeInt &&
		value.Constant != nil && value.Constant.Int == want
}

func checkReturnedIntConstant(t *testing.T, block *ir.Block, want int64) {
	t.Helper()
	if block == nil {
		t.Fatal("branch destination is nil")
	}
	var returns []*ir.Instruction
	for _, instruction := range block.Instructions {
		if instruction.Op == ir.OpReturn {
			returns = append(returns, instruction)
		}
	}
	if len(returns) != 1 {
		t.Fatalf("branch destination %q has %d return instructions, want 1", block.ID, len(returns))
	}
	operands := returns[0].Operands
	if len(operands) != 1 || !isIntConstant(operands[0], want) {
		t.Errorf("branch destination %q returns %+v, want integer constant %d", block.ID, operands, want)
	}
}

func containsBlock(blocks []*ir.Block, want *ir.Block) bool {
	for _, block := range blocks {
		if block == want {
			return true
		}
	}
	return false
}

func TestExtractFunctionSupportedSubsets(t *testing.T) {
	dir, _, contents := writeTinyModule(t, `package sample

func Arithmetic(left, right int) int {
	const offset = 5
	sum := left + right
	product := sum * 2
	return product - offset
}

func Choose(flag bool, left, right int) int {
	var result int
	if flag {
		result = left + 1
	} else {
		result = right - 1
	}
	return result
}

func BranchOrder(flag bool) int {
	if flag {
		return 11
	} else {
		return 22
	}
}

func Guard(value int) bool {
	if value > 10 {
		return true
	}
	return false
}
`)
	pkg := loadPackage(t, dir)

	t.Run("arithmetic", func(t *testing.T) {
		fn := extractFunction(t, pkg, "Arithmetic")
		checkIdentityAndSource(t, pkg, fn, "Arithmetic", contents)
		wantSignature := ir.Signature{Params: []ir.Type{ir.TypeInt, ir.TypeInt}, Results: []ir.Type{ir.TypeInt}}
		if !reflect.DeepEqual(fn.Signature, wantSignature) {
			t.Errorf("signature = %+v, want %+v", fn.Signature, wantSignature)
		}

		parameters := valuesOfKind(fn, ir.ValueParameter)
		if len(parameters) != 2 {
			t.Fatalf("parameter values = %d, want 2", len(parameters))
		}
		for _, parameter := range parameters {
			if parameter.Type != ir.TypeInt {
				t.Errorf("parameter type = %s, want Int", parameter.Type)
			}
		}
		if !hasIntConstant(fn.Values, 2) || !hasIntConstant(fn.Values, 5) {
			t.Error("arithmetic constants 2 and 5 were not extracted")
		}
		if got := len(valuesOfKind(fn, ir.ValueInstruction)); got < 3 {
			t.Errorf("instruction result values = %d, want at least 3", got)
		}

		add := onlyInstruction(t, fn, ir.OpAdd).instruction
		if add.Result == nil || add.Result.Kind != ir.ValueInstruction || add.Result.Type != ir.TypeInt {
			t.Errorf("add result = %+v, want an Int instruction result", add.Result)
		}
		if len(add.Operands) != 2 || add.Operands[0] == add.Operands[1] ||
			add.Operands[0].Kind != ir.ValueParameter || add.Operands[1].Kind != ir.ValueParameter {
			t.Errorf("add operands = %+v, want the two parameters", add.Operands)
		}

		mul := onlyInstruction(t, fn, ir.OpMul).instruction
		if mul.Result == nil || mul.Result.Kind != ir.ValueInstruction || mul.Result.Type != ir.TypeInt {
			t.Errorf("mul result = %+v, want an Int instruction result", mul.Result)
		}
		if len(mul.Operands) != 2 || !hasOperand(mul.Operands, add.Result) || !hasIntConstantOperand(mul.Operands, 2) {
			t.Errorf("mul operands = %+v, want add result and constant 2", mul.Operands)
		}

		sub := onlyInstruction(t, fn, ir.OpSub).instruction
		if sub.Result == nil || sub.Result.Kind != ir.ValueInstruction || sub.Result.Type != ir.TypeInt {
			t.Errorf("sub result = %+v, want an Int instruction result", sub.Result)
		}
		if len(sub.Operands) != 2 || !hasOperand(sub.Operands, mul.Result) || !hasIntConstantOperand(sub.Operands, 5) {
			t.Errorf("sub operands = %+v, want mul result and constant 5", sub.Operands)
		}

		returnInstruction := onlyInstruction(t, fn, ir.OpReturn).instruction
		if len(returnInstruction.Operands) != 1 || returnInstruction.Operands[0] != sub.Result {
			t.Errorf("return operands = %+v, want the subtraction result", returnInstruction.Operands)
		}
	})

	t.Run("branch successor order", func(t *testing.T) {
		fn := extractFunction(t, pkg, "BranchOrder")
		branch := onlyInstruction(t, fn, ir.OpBranch)
		if len(branch.block.Successors) != 2 {
			t.Fatalf("branch successors = %d, want 2", len(branch.block.Successors))
		}
		checkReturnedIntConstant(t, branch.block.Successors[0], 11)
		checkReturnedIntConstant(t, branch.block.Successors[1], 22)
	})

	t.Run("branch and phi", func(t *testing.T) {
		fn := extractFunction(t, pkg, "Choose")
		checkIdentityAndSource(t, pkg, fn, "Choose", contents)
		wantSignature := ir.Signature{
			Params:  []ir.Type{ir.TypeBool, ir.TypeInt, ir.TypeInt},
			Results: []ir.Type{ir.TypeInt},
		}
		if !reflect.DeepEqual(fn.Signature, wantSignature) {
			t.Errorf("signature = %+v, want %+v", fn.Signature, wantSignature)
		}
		if got := len(valuesOfKind(fn, ir.ValueParameter)); got != 3 {
			t.Errorf("parameter values = %d, want 3", got)
		}
		if !hasIntConstant(fn.Values, 1) {
			t.Error("constant 1 was not extracted")
		}

		branch := onlyInstruction(t, fn, ir.OpBranch)
		if len(branch.instruction.Operands) != 1 {
			t.Fatalf("branch operands = %+v, want one condition", branch.instruction.Operands)
		}
		condition := branch.instruction.Operands[0]
		if condition == nil || condition.Kind != ir.ValueParameter || condition.Type != ir.TypeBool {
			t.Errorf("branch condition = %+v, want the Boolean parameter", condition)
		}
		if len(branch.block.Successors) != 2 {
			t.Fatalf("branch successors = %d, want 2", len(branch.block.Successors))
		}

		add := onlyInstruction(t, fn, ir.OpAdd)
		sub := onlyInstruction(t, fn, ir.OpSub)
		phi := onlyInstruction(t, fn, ir.OpPhi)
		if add.block == sub.block {
			t.Error("add and subtract unexpectedly share a block")
		}
		if branch.block.Successors[0] != add.block {
			t.Errorf("true branch successor = %q, want the block containing add %q", branch.block.Successors[0].ID, add.block.ID)
		}
		if branch.block.Successors[1] != sub.block {
			t.Errorf("false branch successor = %q, want the block containing subtract %q", branch.block.Successors[1].ID, sub.block.ID)
		}
		if phi.instruction.Phi == nil || phi.instruction.Result == nil {
			t.Fatal("phi instruction has no result or phi payload")
		}
		if phi.instruction.Result.Kind != ir.ValuePhi || phi.instruction.Result.Type != ir.TypeInt {
			t.Errorf("phi result = %+v, want an Int phi value", phi.instruction.Result)
		}
		if !containsBlock(add.block.Successors, phi.block) || !containsBlock(sub.block.Successors, phi.block) {
			t.Error("arithmetic blocks do not both lead to the phi block")
		}

		wantPhiInputs := []struct {
			block *ir.Block
			value *ir.Value
			op    ir.Op
		}{
			{block: add.block, value: add.instruction.Result, op: ir.OpAdd},
			{block: sub.block, value: sub.instruction.Result, op: ir.OpSub},
		}
		if len(phi.instruction.Phi.Inputs) != len(wantPhiInputs) {
			t.Fatalf("phi inputs = %d, want %d", len(phi.instruction.Phi.Inputs), len(wantPhiInputs))
		}
		for i, want := range wantPhiInputs {
			got := phi.instruction.Phi.Inputs[i]
			if got.Block != want.block {
				t.Errorf("phi input %d predecessor = %q, want the %s predecessor %q", i, got.Block.ID, want.op, want.block.ID)
			}
			if got.Value != want.value {
				t.Errorf("phi input %d value does not come from the %s result in predecessor %q", i, want.op, want.block.ID)
			}
		}

		returnInstruction := onlyInstruction(t, fn, ir.OpReturn).instruction
		if len(returnInstruction.Operands) != 1 || returnInstruction.Operands[0] != phi.instruction.Result {
			t.Errorf("return operands = %+v, want the phi result", returnInstruction.Operands)
		}
	})

	t.Run("boolean guard", func(t *testing.T) {
		fn := extractFunction(t, pkg, "Guard")
		checkIdentityAndSource(t, pkg, fn, "Guard", contents)
		wantSignature := ir.Signature{Params: []ir.Type{ir.TypeInt}, Results: []ir.Type{ir.TypeBool}}
		if !reflect.DeepEqual(fn.Signature, wantSignature) {
			t.Errorf("signature = %+v, want %+v", fn.Signature, wantSignature)
		}
		if got := len(valuesOfKind(fn, ir.ValueParameter)); got != 1 {
			t.Errorf("parameter values = %d, want 1", got)
		}
		if !hasIntConstant(fn.Values, 10) {
			t.Error("guard constant 10 was not extracted")
		}

		comparison := onlyInstruction(t, fn, ir.OpGtr).instruction
		if comparison.Result == nil || comparison.Result.Type != ir.TypeBool {
			t.Errorf("comparison result = %+v, want Bool", comparison.Result)
		}
		if len(comparison.Operands) != 2 || !hasIntConstantOperand(comparison.Operands, 10) {
			t.Errorf("comparison operands = %+v, want parameter and constant 10", comparison.Operands)
		}
		branch := onlyInstruction(t, fn, ir.OpBranch).instruction
		if len(branch.Operands) != 1 || branch.Operands[0] != comparison.Result {
			t.Errorf("branch condition = %+v, want comparison result", branch.Operands)
		}

		returns := instructionsWithOp(fn, ir.OpReturn)
		if len(returns) != 2 {
			t.Fatalf("return instructions = %d, want 2", len(returns))
		}
		seenBooleanResults := make(map[bool]bool)
		for _, located := range returns {
			if len(located.instruction.Operands) != 1 {
				t.Errorf("return operands = %+v, want one Boolean", located.instruction.Operands)
				continue
			}
			value := located.instruction.Operands[0]
			if value == nil || value.Kind != ir.ValueConstant || value.Type != ir.TypeBool || value.Constant == nil {
				t.Errorf("return value = %+v, want a Boolean constant", value)
				continue
			}
			seenBooleanResults[value.Constant.Bool] = true
		}
		if !seenBooleanResults[true] || !seenBooleanResults[false] {
			t.Errorf("returned Boolean constants = %v, want both true and false", seenBooleanResults)
		}
	})
}

func hasIntConstant(values []*ir.Value, want int64) bool {
	for _, value := range values {
		if isIntConstant(value, want) {
			return true
		}
	}
	return false
}

func hasOperand(operands []*ir.Value, want *ir.Value) bool {
	for _, operand := range operands {
		if operand == want {
			return true
		}
	}
	return false
}

func hasIntConstantOperand(operands []*ir.Value, want int64) bool {
	for _, operand := range operands {
		if isIntConstant(operand, want) {
			return true
		}
	}
	return false
}

func TestLoadAndExtract(t *testing.T) {
	_, sourcePath, contents := writeTinyModule(t, `package sample

func Loaded(value int) int {
	return value + 1
}
`)
	fn, err := ssaextract.LoadAndExtract("file="+sourcePath, "Loaded")
	if err != nil {
		t.Fatalf("LoadAndExtract() error = %v", err)
	}
	if fn == nil {
		t.Fatal("LoadAndExtract() returned nil function")
	}
	if fn.Name != "Loaded" || fn.PackagePath == "" || fn.ID != fn.PackagePath+".Loaded" {
		t.Errorf("loaded function identity = (%q, %q, %q), want package-qualified Loaded", fn.ID, fn.PackagePath, fn.Name)
	}
	wantSignature := ir.Signature{Params: []ir.Type{ir.TypeInt}, Results: []ir.Type{ir.TypeInt}}
	if !reflect.DeepEqual(fn.Signature, wantSignature) {
		t.Errorf("signature = %+v, want %+v", fn.Signature, wantSignature)
	}
	if fn.Position.File == "" || fn.Position.Line == 0 || fn.Source.Path == "" || fn.Source.SHA256 == ([sha256.Size]byte{}) {
		t.Errorf("loaded function has incomplete source identity: position=%+v source=%+v", fn.Position, fn.Source)
	}
	if fn.Source.SHA256 != sha256.Sum256(contents) {
		t.Errorf("loaded source hash = %x, want %x", fn.Source.SHA256, sha256.Sum256(contents))
	}
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatalf("ir.ValidateFunction() error = %v", err)
	}
}

func TestExtractFunctionRejectsMissingFunction(t *testing.T) {
	dir, _, _ := writeTinyModule(t, `package sample

func Present() int { return 1 }
`)
	pkg := loadPackage(t, dir)
	fn, err := ssaextract.ExtractFunction(pkg, "Missing")
	if err == nil {
		t.Fatal("ExtractFunction() returned nil error for a missing function")
	}
	if fn != nil {
		t.Errorf("ExtractFunction() function = %+v, want nil on error", fn)
	}
	if !strings.Contains(err.Error(), "Missing") || !strings.Contains(err.Error(), "not found") {
		t.Errorf("ExtractFunction() error = %q, want missing-function detail", err)
	}
}

func TestExtractFunctionRejectsPackageTypeErrors(t *testing.T) {
	dir, _, _ := writeTinyModule(t, `package broken

func Broken() int { return "not an int" }
`)
	pkg := loadPackages(t, dir)[0]
	if !pkg.IllTyped && len(pkg.TypeErrors) == 0 && len(pkg.Errors) == 0 {
		t.Fatal("type-error fixture loaded without any package error")
	}
	fn, err := ssaextract.ExtractFunction(pkg, "Broken")
	if err == nil {
		t.Fatal("ExtractFunction() returned nil error for an ill-typed package")
	}
	if fn != nil {
		t.Errorf("ExtractFunction() function = %+v, want nil on error", fn)
	}
}

func TestExtractFunctionRejectsUnsupportedTypes(t *testing.T) {
	dir, _, _ := writeTinyModule(t, `package unsupported

func StringResult() string { return "text" }
func StringParam(value string) int { return len(value) }
`)
	pkg := loadPackage(t, dir)
	for _, name := range []string{"StringResult", "StringParam"} {
		t.Run(name, func(t *testing.T) {
			fn, err := ssaextract.ExtractFunction(pkg, name)
			if err == nil {
				t.Fatal("ExtractFunction() returned nil error for string signature")
			}
			if fn != nil {
				t.Errorf("ExtractFunction() function = %+v, want nil on error", fn)
			}
			if !strings.Contains(err.Error(), "unsupported Go type") || !strings.Contains(err.Error(), "string") {
				t.Errorf("ExtractFunction() error = %q, want unsupported string type detail", err)
			}
		})
	}
}
