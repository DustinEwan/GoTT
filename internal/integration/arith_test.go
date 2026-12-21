package integration_test

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/arith"
	"github.com/DustinEwan/GoTT/internal/ir"
	arithproof "github.com/DustinEwan/GoTT/internal/proofs/arith"
	"github.com/DustinEwan/GoTT/internal/ssaextract"
	"github.com/DustinEwan/GoTT/internal/tt"

	"golang.org/x/tools/go/packages"
)

const (
	arithIntegrationPackage      = "github.com/DustinEwan/GoTT/examples/arith"
	arithIntegrationSourceSHA256 = "dfd2b4b85cb15108263629b7d1c5cb2e6630cfa70c3b82bfcb0f5e3a8f8bc2ed"
)

func TestT14ClampExtractionAndModelOnlyProof(t *testing.T) {
	fn, source, parameter := loadClampIntegrationFunction(t)
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatalf("ir.ValidateFunction() error = %v", err)
	}

	contents, err := os.ReadFile(source)
	if err != nil {
		t.Fatal(err)
	}
	if err := checkClampIntegrationSourcePin(contents); err != nil {
		t.Fatalf("pinned arithmetic source: %v", err)
	}
	if got, want := fn.Source.SHA256, sha256.Sum256(contents); got != want {
		t.Fatalf("extracted source hash = %x, want %x", got, want)
	}
	if fn.PackagePath != arithIntegrationPackage || fn.Name != "Clamp" || fn.ID != arithIntegrationPackage+".Clamp" {
		t.Fatalf("extracted identity = (%q, %q, %q)", fn.PackagePath, fn.Name, fn.ID)
	}
	wantSignature := ir.Signature{Params: []ir.Type{ir.TypeInt}, Results: []ir.Type{ir.TypeInt}}
	if !reflect.DeepEqual(fn.Signature, wantSignature) {
		t.Fatalf("extracted signature = %+v, want %+v", fn.Signature, wantSignature)
	}
	if fn.Source.Path != source || fn.Position.File != source {
		t.Fatalf("extracted source identity = %+v, position = %+v", fn.Source, fn.Position)
	}

	var parameters []*ir.Value
	for _, value := range fn.Values {
		if value.Kind == ir.ValueParameter {
			parameters = append(parameters, value)
		}
	}
	if len(parameters) != 1 || parameters[0] != parameter {
		t.Fatalf("IR parameters = %+v, want source-bound parameter %+v", parameters, parameter)
	}
	if parameter.Type != ir.TypeInt || parameter.Source.File != source {
		t.Fatalf("parameter is not bound to source n: %+v", parameter)
	}

	if err := checkClampIntegrationCFG(fn, parameter); err != nil {
		t.Fatalf("checkClampIntegrationCFG() error = %v", err)
	}

	// Mutate the extracted function itself: an empty stored block with no
	// successors must not become valid merely because it is never visited from
	// the entry. Restore the original slice before checking the exact source.
	originalBlocks := fn.Blocks
	fn.Blocks = append(fn.Blocks, &ir.Block{ID: "unreachable"})
	unreachableErr := checkClampIntegrationCFG(fn, parameter)
	fn.Blocks = originalBlocks
	if unreachableErr == nil {
		t.Fatal("checkClampIntegrationCFG() accepted an appended unreachable block")
	}
	if !strings.Contains(unreachableErr.Error(), "unreachable") {
		t.Fatalf("checkClampIntegrationCFG() error = %v, want unreachable-block rejection", unreachableErr)
	}

	exactFn, _, exactParameter := loadClampIntegrationFunction(t)
	if err := checkClampIntegrationCFG(exactFn, exactParameter); err != nil {
		t.Fatalf("exact-source checkClampIntegrationCFG() error = %v", err)
	}

	// This is deliberately a TT model-only symbolic decision proof. Extraction
	// above establishes source/CFG facts only; no integer SSA-to-TT refinement
	// or implementation equivalence is claimed.
	if err := arithproof.CheckClampProof(); err != nil {
		t.Fatalf("model-only CheckClampProof() error = %v", err)
	}
	t.Logf("classification: %s is a TT model-only checked symbolic decision proof over two exhaustive sign regions", arithproof.ProofID)

	// Only after proof checking, use the requested direct Go/TT samples as
	// behavioral oracles. They are not inputs to the proof or its certificate.
	minInt := -int(^uint(0)>>1) - 1
	maxInt := int(^uint(0) >> 1)
	for _, input := range []int{minInt, -1, 0, 1, maxInt} {
		value, err := tt.Eval(arithproof.ClampTerm(), tt.Environment{"n": tt.IntValue(input)})
		if err != nil {
			t.Fatalf("TT Eval(ClampTerm(), %d) error = %v", input, err)
		}
		got, ok := value.Int()
		if !ok || got != arith.Clamp(input) {
			t.Errorf("TT/Go Clamp(%d) = (%d, %t), want %d", input, got, ok, arith.Clamp(input))
		}
		nonNegative, err := tt.Eval(arithproof.NonNegativeTerm(arithproof.ClampTerm()), tt.Environment{"n": tt.IntValue(input)})
		if err != nil {
			t.Fatalf("TT Eval(non-negative, %d) error = %v", input, err)
		}
		if got, ok := nonNegative.Bool(); !ok || !got || arith.Clamp(input) < 0 {
			t.Errorf("TT/Go non-negative oracle at %d = (%t, %t), Go result %d", input, got, ok, arith.Clamp(input))
		}
	}
}

func TestT14ClampSourcePinRejectsCommentOnlyDrift(t *testing.T) {
	_, source, _ := loadClampIntegrationFunction(t)
	exact, err := os.ReadFile(source)
	if err != nil {
		t.Fatal(err)
	}
	if err := checkClampIntegrationSourcePin(exact); err != nil {
		t.Fatalf("exact arithmetic source was rejected: %v", err)
	}

	drift := append([]byte(nil), exact...)
	drift = append(drift, []byte("// comment-only drift regression\n")...)
	if bytes.Equal(exact, drift) {
		t.Fatal("appended comment did not change the arithmetic source bytes")
	}
	if sha256.Sum256(exact) == sha256.Sum256(drift) {
		t.Fatal("appended comment did not change the arithmetic source hash")
	}
	if err := checkClampIntegrationSourcePin(drift); err == nil {
		t.Fatal("comment-only arithmetic source drift was accepted by the approved source pin")
	}
}

func TestT14ClampCFGAllowsExactJumpBlocks(t *testing.T) {
	fn, _, parameter := loadClampIntegrationFunction(t)
	clampIntegrationInsertJumpBeforeArmReturn(t, fn, 0)
	clampIntegrationInsertJumpBeforeArmReturn(t, fn, 1)
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatalf("jump-block mutation did not produce valid IR: %v", err)
	}
	if err := checkClampIntegrationCFG(fn, parameter); err != nil {
		t.Fatalf("exact entry/return CFG with one jump per arm rejected: %v", err)
	}
}

func TestT14ClampCFGRejectsExtraReachableInstructions(t *testing.T) {
	tests := []struct {
		name string
		role string
		op   ir.Op
		want string
	}{
		{name: "entry OpAdd", role: "entry", op: ir.OpAdd, want: `unsupported opcode "add"`},
		{name: "jump OpAdd", role: "jump", op: ir.OpAdd, want: `unsupported opcode "add"`},
		{name: "return OpAdd", role: "return", op: ir.OpAdd, want: `unsupported opcode "add"`},
		{name: "entry OpCall", role: "entry", op: ir.Op("call"), want: `unsupported opcode "call"`},
		{name: "entry extra OpReturn", role: "entry", op: ir.OpReturn, want: "instruction sequence"},
		{name: "jump extra OpReturn", role: "jump", op: ir.OpReturn, want: "instruction sequence"},
		{name: "return extra OpReturn", role: "return", op: ir.OpReturn, want: "instruction sequence"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fn, _, parameter := loadClampIntegrationFunction(t)
			var block *ir.Block
			switch test.role {
			case "entry":
				block = fn.Entry
			case "jump":
				block = clampIntegrationInsertJumpBeforeArmReturn(t, fn, 0)
			case "return":
				block = fn.Entry.Successors[0]
				if len(block.Instructions) != 1 || block.Instructions[0].Op != ir.OpReturn {
					t.Fatalf("true arm is not the expected direct return: %+v", block)
				}
			default:
				t.Fatalf("unknown block role %q", test.role)
			}
			clampIntegrationInjectExtraInstruction(t, fn, parameter, block, test.op)
			err := checkClampIntegrationCFG(fn, parameter)
			if err == nil {
				t.Fatalf("valid IR with extra %s in %s block was accepted", test.op, test.role)
			}
			if !strings.Contains(err.Error(), test.want) {
				t.Fatalf("checkClampIntegrationCFG() error = %q, want substring %q", err, test.want)
			}
		})
	}
}

func TestT14ClampCFGRejectsRealSourceExtraAdd(t *testing.T) {
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.com/clampfixture\n\ngo 1.26.8\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	source := `package arith
func Clamp(n int) int {
	_ = n + n
	if n < 0 {
		return 0
	}
	return n
}
`
	if err := os.WriteFile(filepath.Join(dir, "arith.go"), []byte(source), 0o600); err != nil {
		t.Fatal(err)
	}
	loaded, err := packages.Load(&packages.Config{Mode: packages.LoadSyntax, Dir: dir}, ".")
	if err != nil {
		t.Fatal(err)
	}
	if len(loaded) != 1 || loaded[0] == nil {
		t.Fatalf("temporary source loaded %d packages; want exactly one", len(loaded))
	}
	fn, err := ssaextract.ExtractFunction(loaded[0], "Clamp")
	if err != nil {
		t.Fatalf("extract temporary Clamp source: %v", err)
	}
	var parameter *ir.Value
	var foundAdd bool
	for _, value := range fn.Values {
		if value.Kind == ir.ValueParameter {
			if parameter != nil {
				t.Fatal("temporary Clamp has multiple parameters")
			}
			parameter = value
		}
	}
	for _, block := range fn.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Op == ir.OpAdd {
				foundAdd = true
			}
		}
	}
	if parameter == nil || !foundAdd {
		t.Fatalf("temporary extraction parameter = %p, found OpAdd = %t; want one parameter and an extracted add", parameter, foundAdd)
	}
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatalf("temporary extraction did not produce valid IR: %v", err)
	}
	err = checkClampIntegrationCFG(fn, parameter)
	if err == nil {
		t.Fatal("real-source Clamp containing _ = n + n was accepted")
	}
	if !strings.Contains(err.Error(), `unsupported opcode "add"`) {
		t.Fatalf("real-source extra-add error = %q, want unsupported OpAdd rejection", err)
	}
}

func clampIntegrationInsertJumpBeforeArmReturn(t *testing.T, fn *ir.Function, arm int) *ir.Block {
	t.Helper()
	if arm < 0 || arm >= len(fn.Entry.Successors) {
		t.Fatalf("arm %d is outside entry successors %+v", arm, fn.Entry.Successors)
	}
	returnBlock := fn.Entry.Successors[arm]
	if returnBlock == nil || len(returnBlock.Instructions) != 1 || returnBlock.Instructions[0].Op != ir.OpReturn {
		t.Fatalf("arm %d is not the expected direct return: %+v", arm, returnBlock)
	}
	jump := &ir.Block{
		ID:           ir.BlockID(fmt.Sprintf("integration-jump-%d", arm)),
		Instructions: []*ir.Instruction{{Op: ir.OpJump}},
		Successors:   []*ir.Block{returnBlock},
	}
	fn.Entry.Successors[arm] = jump
	fn.Blocks = append(fn.Blocks, jump)
	return jump
}

func clampIntegrationInjectExtraInstruction(t *testing.T, fn *ir.Function, parameter *ir.Value, block *ir.Block, op ir.Op) {
	t.Helper()
	instruction := &ir.Instruction{Op: op}
	switch op {
	case ir.OpAdd:
		result := &ir.Value{
			ID:   ir.ValueID(fmt.Sprintf("extra-%s-%d", block.ID, len(fn.Values))),
			Type: ir.TypeInt,
			Kind: ir.ValueInstruction,
		}
		fn.Values = append(fn.Values, result)
		instruction.Result = result
		instruction.Operands = []*ir.Value{parameter, parameter}
	case ir.OpReturn, ir.Op("call"):
		instruction.Operands = []*ir.Value{parameter}
	default:
		t.Fatalf("unsupported test opcode %q", op)
	}
	block.Instructions = append([]*ir.Instruction{instruction}, block.Instructions...)
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatalf("extra-instruction mutation did not produce valid IR: %v", err)
	}
}

func loadClampIntegrationFunction(t *testing.T) (*ir.Function, string, *ir.Value) {
	t.Helper()
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok {
		t.Fatal("could not locate integration test")
	}
	source := filepath.Clean(filepath.Join(filepath.Dir(thisFile), "..", "..", "examples", "arith", "arith.go"))
	contents, err := os.ReadFile(source)
	if err != nil {
		t.Fatal(err)
	}
	if err := checkClampIntegrationSourcePin(contents); err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, source, contents, 0)
	if err != nil {
		t.Fatal(err)
	}
	if file.Name == nil || file.Name.Name != "arith" {
		t.Fatalf("production package = %v, want arith", file.Name)
	}
	var declaration *ast.FuncDecl
	for _, decl := range file.Decls {
		if candidate, ok := decl.(*ast.FuncDecl); ok && candidate.Recv == nil && candidate.Name.Name == "Clamp" {
			if declaration != nil {
				t.Fatal("duplicate Clamp declarations")
			}
			declaration = candidate
		}
	}
	if declaration == nil || declaration.Type == nil || declaration.Type.Params == nil || declaration.Type.Results == nil {
		t.Fatal("production Clamp declaration is missing or malformed")
	}
	if len(declaration.Type.Params.List) != 1 || len(declaration.Type.Params.List[0].Names) != 1 || declaration.Type.Params.List[0].Names[0].Name != "n" {
		t.Fatalf("Clamp parameters do not declare exactly n: %+v", declaration.Type.Params)
	}
	if len(declaration.Type.Results.List) != 1 || len(declaration.Type.Results.List[0].Names) != 0 {
		t.Fatalf("Clamp must have one unnamed result: %+v", declaration.Type.Results)
	}
	paramType, paramIsIdent := declaration.Type.Params.List[0].Type.(*ast.Ident)
	resultType, resultIsIdent := declaration.Type.Results.List[0].Type.(*ast.Ident)
	if !paramIsIdent || paramType.Name != "int" || !resultIsIdent || resultType.Name != "int" {
		t.Fatalf("Clamp source signature is not (int) int: %+v", declaration.Type)
	}
	position := fset.PositionFor(declaration.Name.Pos(), false)
	parameterPosition := fset.PositionFor(declaration.Type.Params.List[0].Names[0].Pos(), false)

	fn, err := ssaextract.LoadAndExtract(arithIntegrationPackage, "Clamp")
	if err != nil {
		t.Fatal(err)
	}
	var parameter *ir.Value
	for _, value := range fn.Values {
		if value.Kind == ir.ValueParameter && value.Source.File == source && value.Source.Line == parameterPosition.Line && value.Source.Column == parameterPosition.Column {
			parameter = value
		}
	}
	if parameter == nil {
		t.Fatalf("no IR parameter matches source position %+v", parameterPosition)
	}
	if fn.Position.Line != position.Line || fn.Position.Column != position.Column {
		t.Fatalf("declaration position = %+v, want line %d column %d", fn.Position, position.Line, position.Column)
	}
	return fn, source, parameter
}

func checkClampIntegrationSourcePin(contents []byte) error {
	got := sha256.Sum256(contents)
	if hex.EncodeToString(got[:]) != arithIntegrationSourceSHA256 {
		return fmt.Errorf("arithmetic source SHA-256 = %x, want approved digest %s", got, arithIntegrationSourceSHA256)
	}
	return nil
}

func checkClampIntegrationCFG(fn *ir.Function, parameter *ir.Value) error {
	if fn == nil {
		return fmt.Errorf("Clamp function is nil")
	}
	if fn.Entry == nil {
		return fmt.Errorf("Clamp has no entry block")
	}
	blocks := make(map[*ir.Block]bool, len(fn.Blocks))
	for i, block := range fn.Blocks {
		if block == nil {
			return fmt.Errorf("Clamp CFG has nil stored block at index %d", i)
		}
		if blocks[block] {
			return fmt.Errorf("Clamp CFG has duplicate stored block %s", block.ID)
		}
		blocks[block] = true
	}
	visiting := make(map[*ir.Block]bool, len(fn.Blocks))
	visited := make(map[*ir.Block]bool, len(fn.Blocks))
	var visit func(*ir.Block) error
	visit = func(block *ir.Block) error {
		if block == nil || !blocks[block] {
			return fmt.Errorf("CFG contains an unknown block %p", block)
		}
		if visiting[block] {
			return fmt.Errorf("CFG contains a cycle at %s", block.ID)
		}
		if visited[block] {
			return nil
		}
		visiting[block] = true
		for _, successor := range block.Successors {
			if err := visit(successor); err != nil {
				return err
			}
		}
		visiting[block] = false
		visited[block] = true
		return nil
	}
	if err := visit(fn.Entry); err != nil {
		return err
	}
	for block := range blocks {
		if err := visit(block); err != nil {
			return err
		}
	}

	// visited also contains blocks visited solely because they were stored.
	// Track entry reachability independently and require exact equality with
	// the stored block set so no unreachable block can be accepted.
	reachable := make(map[*ir.Block]bool, len(fn.Blocks))
	worklist := []*ir.Block{fn.Entry}
	for len(worklist) != 0 {
		block := worklist[0]
		worklist = worklist[1:]
		if reachable[block] {
			continue
		}
		reachable[block] = true
		worklist = append(worklist, block.Successors...)
	}
	for block := range blocks {
		if !reachable[block] {
			return fmt.Errorf("stored block %s is unreachable from fn.Entry", block.ID)
		}
	}
	if len(reachable) != len(blocks) {
		return fmt.Errorf("entry-reachable block count = %d, stored block count = %d", len(reachable), len(blocks))
	}

	var comparisons []*ir.Instruction
	var returns []*ir.Instruction
	var branches []*ir.Instruction
	var branchBlock *ir.Block
	for _, block := range fn.Blocks {
		for _, instruction := range block.Instructions {
			if instruction == nil {
				return fmt.Errorf("Clamp CFG has a nil instruction in block %s", block.ID)
			}
			switch instruction.Op {
			case ir.OpLss, ir.OpBranch, ir.OpJump, ir.OpReturn:
				// These opcodes are deliberately supported only in the exact
				// per-block sequences checked below.
			default:
				return fmt.Errorf("Clamp CFG contains unsupported opcode %q in block %s", instruction.Op, block.ID)
			}
		}
		switch {
		case len(block.Instructions) == 2 && block.Instructions[0].Op == ir.OpLss && block.Instructions[1].Op == ir.OpBranch:
			comparisons = append(comparisons, block.Instructions[0])
			branches = append(branches, block.Instructions[1])
			branchBlock = block
		case len(block.Instructions) == 1 && block.Instructions[0].Op == ir.OpReturn:
			returns = append(returns, block.Instructions[0])
		case len(block.Instructions) == 1 && block.Instructions[0].Op == ir.OpJump:
			// A jump is supported only as the sole instruction of one
			// intermediate block on an arm, enforced by the terminal walk.
		default:
			return fmt.Errorf("Clamp CFG has block %s with an invalid instruction sequence; want exactly [lss branch], [jump], or [return]", block.ID)
		}
	}
	if len(comparisons) != 1 || len(branches) != 1 || len(returns) != 2 {
		return fmt.Errorf("Clamp CFG has %d Lss, %d branch, %d returns; want 1, 1, 2", len(comparisons), len(branches), len(returns))
	}
	comparison := comparisons[0]
	if comparison.Result == nil || comparison.Result.Type != ir.TypeBool || len(comparison.Operands) != 2 {
		return fmt.Errorf("malformed Lss instruction: %+v", comparison)
	}
	if comparison.Operands[0] != parameter || comparison.Operands[1] == nil || comparison.Operands[1].Kind != ir.ValueConstant ||
		comparison.Operands[1].Type != ir.TypeInt || comparison.Operands[1].Constant == nil || comparison.Operands[1].Constant.Int != 0 {
		return fmt.Errorf("Lss operands are not source n and constant zero: %+v", comparison.Operands)
	}
	branch := branches[0]
	if branch.Result != nil || len(branch.Operands) != 1 || branch.Operands[0] != comparison.Result || branchBlock == nil || len(branchBlock.Successors) != 2 {
		return fmt.Errorf("branch is not on the extracted Lss result: %+v", branch)
	}
	if branchBlock != fn.Entry || branchBlock.Successors[0] == branchBlock.Successors[1] {
		return fmt.Errorf("Clamp branch is not the entry with two distinct arms: %+v", branchBlock)
	}

	// Each arm may contain a jump block before its return, but the true arm
	// must return zero and the false arm must return the source parameter.
	trueReturn, err := clampIntegrationTerminalReturn(branchBlock.Successors[0])
	if err != nil {
		return err
	}
	falseReturn, err := clampIntegrationTerminalReturn(branchBlock.Successors[1])
	if err != nil {
		return err
	}
	if !clampIntegrationIsZero(trueReturn.Operands[0]) || falseReturn.Operands[0] != parameter {
		return fmt.Errorf("Clamp arms return (%+v, %+v), want zero on true and n on false", trueReturn.Operands[0], falseReturn.Operands[0])
	}
	return nil
}

func clampIntegrationIsZero(value *ir.Value) bool {
	return value != nil && value.Kind == ir.ValueConstant && value.Type == ir.TypeInt && value.Constant != nil && value.Constant.Int == 0
}

func clampIntegrationTerminalReturn(block *ir.Block) (*ir.Instruction, error) {
	if block == nil || len(block.Instructions) != 1 || block.Instructions[0] == nil {
		return nil, fmt.Errorf("arm block does not have exactly one instruction")
	}
	instruction := block.Instructions[0]
	switch instruction.Op {
	case ir.OpReturn:
	case ir.OpJump:
		if instruction.Result != nil || len(instruction.Operands) != 0 {
			return nil, fmt.Errorf("malformed jump in block %s", block.ID)
		}
		if len(block.Successors) != 1 {
			return nil, fmt.Errorf("jump block %s does not have exactly one successor", block.ID)
		}
		block = block.Successors[0]
		if block == nil || len(block.Instructions) != 1 || block.Instructions[0] == nil || block.Instructions[0].Op != ir.OpReturn {
			return nil, fmt.Errorf("arm after jump block does not contain exactly one return")
		}
	default:
		return nil, fmt.Errorf("arm block %s has unsupported opcode %q", block.ID, instruction.Op)
	}
	if len(block.Successors) != 0 {
		return nil, fmt.Errorf("return block %s has successors", block.ID)
	}
	result := block.Instructions[0]
	if result.Result != nil || len(result.Operands) != 1 {
		return nil, fmt.Errorf("malformed return in block %s", block.ID)
	}
	return result, nil
}
