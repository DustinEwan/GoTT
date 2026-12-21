package integration_test

import (
	"crypto/sha256"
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

	"github.com/DustinEwan/GoTT/internal/ir"
	todoproof "github.com/DustinEwan/GoTT/internal/proofs/todo"
	"github.com/DustinEwan/GoTT/internal/ssaextract"
	"github.com/DustinEwan/GoTT/internal/tt"
)

const (
	todoShapePackage       = "github.com/DustinEwan/GoTT/examples/todo"
	todoShapeCoreSHA256    = "f5d56a97162f6ea98aa26f2b2ef0401f6e5fc1d0bd43072bec553968a3291aa7"
	todoShapeGuardPackage  = "github.com/DustinEwan/GoTT/examples/guard"
	todoShapeBranchPackage = "github.com/DustinEwan/GoTT/examples/branch"
)

type todoShapeSourceParameter struct {
	name   string
	line   int
	column int
}

// TestTodoSSACharacterization records the actual production extraction before
// any todo refinement is chosen. It intentionally does not translate, refine,
// or claim a proof for either function.
func TestTodoSSACharacterization(t *testing.T) {
	sourcePath := todoShapeSourcePath(t)
	wantSignature := ir.Signature{
		Params:  []ir.Type{ir.TypeBool, ir.TypeBool},
		Results: []ir.Type{ir.TypeBool},
	}
	tests := []struct {
		name              string
		declarationLine   int
		declarationColumn int
		parameters        []todoShapeSourceParameter
		wantRoot          string
		wantStructure     string
	}{
		{
			name:              "Next",
			declarationLine:   3,
			declarationColumn: 6,
			parameters: []todoShapeSourceParameter{
				{name: "done", line: 3, column: 11},
				{name: "toggle", line: 3, column: 17},
			},
			wantRoot: "entry=b0 branch(condition=v1) true=b1 false=b2",
			wantStructure: "entry=b0;values=[" +
				"v0:Bool:parameter@core.go:3:11," +
				"v1:Bool:parameter@core.go:3:17," +
				"v2:Bool:instruction@core.go:5:10];" +
				"blocks=[" +
				"b0:successors=[b1,b2];instructions=[branch(result=-,operands=[v1],source=-,phi=-)]," +
				"b1:successors=[];instructions=[not(result=v2,operands=[v0],source=core.go:5:10,phi=-),return(result=-,operands=[v2],source=core.go:5:3,phi=-)]," +
				"b2:successors=[];instructions=[return(result=-,operands=[v0],source=core.go:7:2,phi=-)]];" +
				"phis=0;returns=2",
		},
		{
			name:              "Reset",
			declarationLine:   10,
			declarationColumn: 6,
			parameters: []todoShapeSourceParameter{
				{name: "done", line: 10, column: 12},
				{name: "reset", line: 10, column: 18},
			},
			wantRoot: "entry=b0 branch(condition=v1) true=b1 false=b2",
			wantStructure: "entry=b0;values=[" +
				"v0:Bool:parameter@core.go:10:12," +
				"v1:Bool:parameter@core.go:10:18," +
				"v2:Bool:constant@-:constant={Bool,false,0}];" +
				"blocks=[" +
				"b0:successors=[b1,b2];instructions=[branch(result=-,operands=[v1],source=-,phi=-)]," +
				"b1:successors=[];instructions=[return(result=-,operands=[v2],source=core.go:12:3,phi=-)]," +
				"b2:successors=[];instructions=[return(result=-,operands=[v0],source=core.go:14:2,phi=-)]];" +
				"phis=0;returns=2",
		},
	}

	extracted := make(map[string]*ir.Function, len(tests))
	for _, test := range tests {
		fn := todoShapeLoad(t, todoShapePackage, test.name)
		extracted[test.name] = fn
		if fn.PackagePath != todoShapePackage || fn.Name != test.name || fn.ID != todoShapePackage+"."+test.name {
			t.Errorf("%s identity = (%q, %q, %q), want (%q, %q, %q)", test.name, fn.PackagePath, fn.Name, fn.ID, todoShapePackage, test.name, todoShapePackage+"."+test.name)
		}
		if !reflect.DeepEqual(fn.Signature, wantSignature) {
			t.Errorf("%s signature = %+v, want (Bool, Bool) -> Bool (%+v)", test.name, fn.Signature, wantSignature)
		}
		wantDeclaration := ir.SourcePos{File: sourcePath, Line: test.declarationLine, Column: test.declarationColumn}
		if fn.Position != wantDeclaration {
			t.Errorf("%s declaration position = %+v, want %+v", test.name, fn.Position, wantDeclaration)
		}
		if fn.Source.Path != sourcePath || fn.Position.File != sourcePath {
			t.Errorf("%s source paths = (%q, %q), want core.go %q", test.name, fn.Source.Path, fn.Position.File, sourcePath)
		}
		todoShapeCheckSource(t, fn, sourcePath)
		todoShapeCheckDeclarationAndBindings(t, fn, sourcePath, test.declarationLine, test.declarationColumn, test.parameters)
		todoShapeCheckPositionFiles(t, fn, sourcePath)

		if got := todoShapeRootSummary(fn); got != test.wantRoot {
			t.Errorf("%s root shape = %q, want %q", test.name, got, test.wantRoot)
		}
		reachable := todoShapeReachableBlocks(fn.Entry)
		wantReachable := []ir.BlockID{"b0", "b1", "b2"}
		if got := todoShapeReachableIDs(reachable); !reflect.DeepEqual(got, wantReachable) {
			t.Errorf("%s entry-reachable block order = %v, want %v", test.name, got, wantReachable)
		}
		if len(reachable) != len(fn.Blocks) {
			t.Errorf("%s has %d reachable blocks but %d stored blocks; want all blocks reachable", test.name, len(reachable), len(fn.Blocks))
		}
		if got := todoShapeStructure(fn); got != test.wantStructure {
			t.Errorf("%s exact extraction mismatch\n got: %s\nwant: %s", test.name, got, test.wantStructure)
		}

		t.Logf("%s identity=(%q,%q,%q) signature=(Bool,Bool)->Bool", test.name, fn.PackagePath, fn.Name, fn.ID)
		t.Logf("%s declaration=%+v source=%s sha256=%x", test.name, fn.Position, fn.Source.Path, fn.Source.SHA256)
		t.Logf("%s root=%s reachable=%v phis=%d returns=%d", test.name, todoShapeRootSummary(fn), todoShapeReachableIDs(reachable), todoShapeOperationCount(fn, ir.OpPhi), todoShapeOperationCount(fn, ir.OpReturn))
		todoShapeLogFunction(t, fn)
	}

	allow := todoShapeLoad(t, todoShapeGuardPackage, "Allow")
	toggle := todoShapeLoad(t, todoShapeBranchPackage, "Toggle")
	next := extracted["Next"]
	reset := extracted["Reset"]

	// These fingerprints ignore function identity, SSA IDs, and all source
	// metadata. They retain extracted parameter-registration order, instruction
	// order, ordered CFG successors, and ordered phi inputs so the actual graphs
	// can be compared precisely; exact todo slice order is pinned separately.
	names := []string{"todo.Next", "todo.Reset", "guard.Allow", "branch.Toggle"}
	functions := map[string]*ir.Function{
		"todo.Next":     next,
		"todo.Reset":    reset,
		"guard.Allow":   allow,
		"branch.Toggle": toggle,
	}
	canonical := make(map[string]string, len(names))
	for _, name := range names {
		fingerprint, err := todoShapeCanonicalFingerprint(functions[name])
		if err != nil {
			t.Fatalf("canonical fingerprint for %s: %v", name, err)
		}
		canonical[name] = fingerprint
		t.Logf("canonical %s: %s", name, fingerprint)
	}
	wantCanonical := map[string]string{
		"todo.Next": "signature=[Bool Bool]->[Bool];values=[p0:parameter,p1:parameter,r0:instruction];" +
			"B0:branch(result=-,operands=[p1])->[B1,B2];" +
			"B1:not(result=r0,operands=[p0]),return(result=-,operands=[r0]);" +
			"B2:return(result=-,operands=[p0])",
		"todo.Reset": "signature=[Bool Bool]->[Bool];values=[p0:parameter,p1:parameter,c0:constant(false)];" +
			"B0:branch(result=-,operands=[p1])->[B1,B2];" +
			"B1:return(result=-,operands=[c0]);B2:return(result=-,operands=[p0])",
		"guard.Allow": "signature=[Bool Bool]->[Bool];values=[p0:parameter,p1:parameter,c0:constant(false)];" +
			"B0:branch(result=-,operands=[p1])->[B1,B2];" +
			"B1:return(result=-,operands=[c0]);B2:return(result=-,operands=[p0])",
		"branch.Toggle": "signature=[Bool Bool]->[Bool];values=[p0:parameter,p1:parameter,r0:instruction,r1:phi];" +
			"B0:branch(result=-,operands=[p0])->[B1,B2];" +
			"B1:not(result=r0,operands=[p1]),jump(result=-,operands=[])->[B3];" +
			"B2:jump(result=-,operands=[])->[B3];" +
			"B3:phi(result=r1,operands=[],phi=[[B1:r0],[B2:p1]]),return(result=-,operands=[r1])",
	}
	for _, name := range names {
		want := wantCanonical[name]
		if got := canonical[name]; got != want {
			t.Errorf("canonical shape for %s mismatch\n got: %s\nwant: %s", name, got, want)
		}
	}

	var collisions []string
	for i, left := range names {
		for _, right := range names[i+1:] {
			if canonical[left] == canonical[right] {
				collisions = append(collisions, left+" == "+right)
			}
		}
	}
	wantCollisions := []string{"todo.Reset == guard.Allow"}
	if !reflect.DeepEqual(collisions, wantCollisions) {
		t.Errorf("canonical shape collisions = %v, want %v", collisions, wantCollisions)
	}
	sameIdentity := reset.PackagePath == allow.PackagePath && reset.Name == allow.Name && reset.ID == allow.ID
	if sameIdentity || reset.Source.Path == allow.Source.Path {
		t.Errorf("Reset and Guard.Allow unexpectedly share an identity or source path: Reset=(%q,%q,%q,%q), Allow=(%q,%q,%q,%q)", reset.PackagePath, reset.Name, reset.ID, reset.Source.Path, allow.PackagePath, allow.Name, allow.ID, allow.Source.Path)
	}
	t.Logf("COLLISION: todo.Reset and guard.Allow have the same canonical role graph; their package/name/ID/source identities remain distinct")
	t.Logf("COMPARISON: todo.Next differs from guard.Allow=%t and branch.Toggle=%t; todo.Reset differs from branch.Toggle=%t", canonical["todo.Next"] != canonical["guard.Allow"], canonical["todo.Next"] != canonical["branch.Toggle"], canonical["todo.Reset"] != canonical["branch.Toggle"])
	t.Logf("DISPATCH implications: Reset is Allow-shaped despite its distinct identity; Next is neither Allow-shaped nor Toggle-shaped; no todo refinement or dispatch change is made here")
}

func todoShapeSourcePath(t *testing.T) string {
	t.Helper()
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok {
		t.Fatal("could not locate todo_shape_test.go")
	}
	return filepath.Clean(filepath.Join(filepath.Dir(thisFile), "..", "..", "examples", "todo", "core.go"))
}

func todoShapeLoad(t *testing.T, packagePath, name string) *ir.Function {
	t.Helper()
	fn, err := ssaextract.LoadAndExtract(packagePath, name)
	if err != nil {
		t.Fatalf("LoadAndExtract(%q, %q): %v", packagePath, name, err)
	}
	if fn == nil {
		t.Fatalf("LoadAndExtract(%q, %q) returned nil", packagePath, name)
	}
	if err := ir.ValidateFunction(fn); err != nil {
		t.Fatalf("ir.ValidateFunction(%s.%s): %v", packagePath, name, err)
	}
	return fn
}

func todoShapeCheckSource(t *testing.T, fn *ir.Function, sourcePath string) {
	t.Helper()
	contents, err := os.ReadFile(sourcePath)
	if err != nil {
		t.Fatalf("read pinned todo source: %v", err)
	}
	actualHash := fmt.Sprintf("%x", sha256.Sum256(contents))
	if actualHash != todoShapeCoreSHA256 {
		t.Errorf("core.go SHA-256 = %s, want pinned %s", actualHash, todoShapeCoreSHA256)
	}
	if got := fmt.Sprintf("%x", fn.Source.SHA256); got != todoShapeCoreSHA256 {
		t.Errorf("extracted source SHA-256 = %s, want pinned %s", got, todoShapeCoreSHA256)
	}
	if got := fmt.Sprintf("%x", fn.Source.SHA256); got != actualHash {
		t.Errorf("extracted source SHA-256 = %s, recomputed source hash = %s", got, actualHash)
	}
}

func todoShapeCheckDeclarationAndBindings(t *testing.T, fn *ir.Function, sourcePath string, declarationLine, declarationColumn int, wantParameters []todoShapeSourceParameter) {
	t.Helper()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, sourcePath, nil, 0)
	if err != nil {
		t.Fatalf("parse todo core.go: %v", err)
	}
	var declaration *ast.FuncDecl
	for _, node := range file.Decls {
		candidate, ok := node.(*ast.FuncDecl)
		if ok && candidate.Recv == nil && candidate.Name.Name == fn.Name {
			if declaration != nil {
				t.Fatalf("todo source has duplicate %s declarations", fn.Name)
			}
			declaration = candidate
		}
	}
	if declaration == nil {
		t.Fatalf("todo source has no package-level %s declaration", fn.Name)
	}
	declarationPosition := fset.PositionFor(declaration.Name.Pos(), false)
	if declarationPosition.Line != declarationLine || declarationPosition.Column != declarationColumn {
		t.Errorf("%s AST declaration position = %d:%d, want %d:%d", fn.Name, declarationPosition.Line, declarationPosition.Column, declarationLine, declarationColumn)
	}

	var sourceParameters []todoShapeSourceParameter
	for _, field := range declaration.Type.Params.List {
		for _, identifier := range field.Names {
			position := fset.PositionFor(identifier.Pos(), false)
			sourceParameters = append(sourceParameters, todoShapeSourceParameter{name: identifier.Name, line: position.Line, column: position.Column})
		}
	}
	if !reflect.DeepEqual(sourceParameters, wantParameters) {
		t.Fatalf("%s AST parameters = %+v, want ordered %+v", fn.Name, sourceParameters, wantParameters)
	}

	var parameters []*ir.Value
	for _, value := range fn.Values {
		if value.Kind == ir.ValueParameter {
			parameters = append(parameters, value)
		}
	}
	if len(parameters) != len(wantParameters) {
		t.Fatalf("%s has %d IR parameters, want %d", fn.Name, len(parameters), len(wantParameters))
	}
	for i, want := range wantParameters {
		wantPosition := ir.SourcePos{File: sourcePath, Line: want.line, Column: want.column}
		var matches []*ir.Value
		for _, value := range parameters {
			if value.Type == ir.TypeBool && value.Source == wantPosition {
				matches = append(matches, value)
			}
		}
		if len(matches) != 1 {
			t.Fatalf("%s parameter %d (%s at %+v) has %d IR matches, want one", fn.Name, i, want.name, wantPosition, len(matches))
		}
		if matches[0] != parameters[i] {
			t.Errorf("%s source parameter %d (%s) binds to %s, but signature-order parameter %d is %s", fn.Name, i, want.name, matches[0].ID, i, parameters[i].ID)
		}
		t.Logf("%s parameter[%d] source-name=%q position=%+v -> value=%s (signature order %d)", fn.Name, i, want.name, wantPosition, matches[0].ID, i)
	}
}

func todoShapeCheckPositionFiles(t *testing.T, fn *ir.Function, sourcePath string) {
	t.Helper()
	for _, value := range fn.Values {
		if value.Source.File != "" && filepath.Clean(value.Source.File) != filepath.Clean(sourcePath) {
			t.Errorf("%s value %s has foreign source file %q", fn.Name, value.ID, value.Source.File)
		}
	}
	for _, block := range fn.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Source.File != "" && filepath.Clean(instruction.Source.File) != filepath.Clean(sourcePath) {
				t.Errorf("%s block %s %s has foreign source file %q", fn.Name, block.ID, instruction.Op, instruction.Source.File)
			}
		}
	}
}

func todoShapeRootSummary(fn *ir.Function) string {
	if fn == nil || fn.Entry == nil || len(fn.Entry.Instructions) != 1 {
		return "unrecognized"
	}
	entry := fn.Entry
	instruction := entry.Instructions[0]
	if instruction.Op != ir.OpBranch || len(instruction.Operands) != 1 || len(entry.Successors) != 2 {
		return "unrecognized"
	}
	return fmt.Sprintf("entry=%s branch(condition=%s) true=%s false=%s", entry.ID, instruction.Operands[0].ID, entry.Successors[0].ID, entry.Successors[1].ID)
}

func todoShapeReachableBlocks(entry *ir.Block) []*ir.Block {
	if entry == nil {
		return nil
	}
	seen := make(map[*ir.Block]bool)
	var ordered []*ir.Block
	worklist := []*ir.Block{entry}
	for len(worklist) != 0 {
		block := worklist[0]
		worklist = worklist[1:]
		if seen[block] {
			continue
		}
		seen[block] = true
		ordered = append(ordered, block)
		worklist = append(worklist, block.Successors...)
	}
	return ordered
}

func todoShapeReachableIDs(blocks []*ir.Block) []ir.BlockID {
	ids := make([]ir.BlockID, len(blocks))
	for i, block := range blocks {
		ids[i] = block.ID
	}
	return ids
}

func todoShapeOperationCount(fn *ir.Function, operation ir.Op) int {
	count := 0
	for _, block := range fn.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Op == operation {
				count++
			}
		}
	}
	return count
}

// todoShapeStructure preserves the extractor's actual value/block order, IDs,
// source line/column positions, operation order, operands, constants, ordered
// successors, phi inputs, and returns. File names are reduced to their base;
// todoShapeCheckPositionFiles separately pins every nonempty file to core.go.
func todoShapeStructure(fn *ir.Function) string {
	var out strings.Builder
	fmt.Fprintf(&out, "entry=%s;values=[", todoShapeBlockID(fn.Entry))
	for i, value := range fn.Values {
		if i != 0 {
			out.WriteByte(',')
		}
		fmt.Fprintf(&out, "%s:%s:%s@%s", value.ID, value.Type, value.Kind, todoShapePosition(value.Source))
		if value.Constant != nil {
			fmt.Fprintf(&out, ":constant={%s,%t,%d}", value.Constant.Type, value.Constant.Bool, value.Constant.Int)
		}
	}
	out.WriteString("];blocks=[")
	phis, returns := 0, 0
	for i, block := range fn.Blocks {
		if i != 0 {
			out.WriteByte(',')
		}
		fmt.Fprintf(&out, "%s:successors=[", block.ID)
		for j, successor := range block.Successors {
			if j != 0 {
				out.WriteByte(',')
			}
			out.WriteString(string(successor.ID))
		}
		out.WriteString("];instructions=[")
		for j, instruction := range block.Instructions {
			if j != 0 {
				out.WriteByte(',')
			}
			if instruction.Op == ir.OpPhi {
				phis++
			}
			if instruction.Op == ir.OpReturn {
				returns++
			}
			fmt.Fprintf(&out, "%s(result=%s,operands=[", instruction.Op, todoShapeValueID(instruction.Result))
			for k, operand := range instruction.Operands {
				if k != 0 {
					out.WriteByte(',')
				}
				out.WriteString(string(operand.ID))
			}
			fmt.Fprintf(&out, "],source=%s,phi=", todoShapePosition(instruction.Source))
			if instruction.Phi == nil {
				out.WriteByte('-')
			} else {
				fmt.Fprintf(&out, "{%s,inputs=[", todoShapeValueID(instruction.Phi.Result))
				for k, input := range instruction.Phi.Inputs {
					if k != 0 {
						out.WriteByte(',')
					}
					fmt.Fprintf(&out, "%s:%s", input.Block.ID, input.Value.ID)
				}
				out.WriteString("]}")
			}
			out.WriteByte(')')
		}
		out.WriteByte(']')
	}
	fmt.Fprintf(&out, "];phis=%d;returns=%d", phis, returns)
	return out.String()
}

func todoShapePosition(position ir.SourcePos) string {
	if position == (ir.SourcePos{}) {
		return "-"
	}
	return fmt.Sprintf("%s:%d:%d", filepath.Base(position.File), position.Line, position.Column)
}

func todoShapeValueID(value *ir.Value) string {
	if value == nil {
		return "-"
	}
	return string(value.ID)
}

func todoShapeBlockID(block *ir.Block) string {
	if block == nil {
		return "-"
	}
	return string(block.ID)
}

func todoShapeLogFunction(t *testing.T, fn *ir.Function) {
	t.Helper()
	for i, value := range fn.Values {
		t.Logf("%s value[%d] id=%s type=%s kind=%s source=%+v constant=%+v", fn.Name, i, value.ID, value.Type, value.Kind, value.Source, value.Constant)
	}
	for i, block := range fn.Blocks {
		t.Logf("%s block[%d] id=%s ordered-successors=%v", fn.Name, i, block.ID, todoShapeReachableIDs(block.Successors))
		for j, instruction := range block.Instructions {
			operands := make([]ir.ValueID, len(instruction.Operands))
			for k, operand := range instruction.Operands {
				operands[k] = operand.ID
			}
			t.Logf("%s block[%s] instruction[%d] op=%s result=%s operands=%v source=%+v", fn.Name, block.ID, j, instruction.Op, todoShapeValueID(instruction.Result), operands, instruction.Source)
			if instruction.Phi != nil {
				inputs := make([]string, len(instruction.Phi.Inputs))
				for k, input := range instruction.Phi.Inputs {
					inputs[k] = fmt.Sprintf("from=%s value=%s", input.Block.ID, input.Value.ID)
				}
				t.Logf("%s block[%s] phi result=%s inputs=%v", fn.Name, block.ID, todoShapeValueID(instruction.Phi.Result), inputs)
			}
		}
	}
}

// todoShapeCanonicalFingerprint deliberately omits IDs, paths, hashes, and
// source positions. Blocks are labeled in entry/successor discovery order;
// parameters, constants, and instruction results receive role labels.
func todoShapeCanonicalFingerprint(fn *ir.Function) (string, error) {
	if err := ir.ValidateFunction(fn); err != nil {
		return "", err
	}
	blocks, blockLabels, err := todoShapeDiscoveryBlocks(fn.Entry)
	if err != nil {
		return "", err
	}
	if len(blocks) != len(fn.Blocks) {
		return "", fmt.Errorf("canonical fingerprint requires all blocks to be entry-reachable")
	}

	valueLabels := make(map[*ir.Value]string, len(fn.Values))
	parameterIndex, constantIndex, resultIndex := 0, 0, 0
	for _, value := range fn.Values {
		switch value.Kind {
		case ir.ValueParameter:
			valueLabels[value] = fmt.Sprintf("p%d", parameterIndex)
			parameterIndex++
		case ir.ValueConstant:
			valueLabels[value] = fmt.Sprintf("c%d", constantIndex)
			constantIndex++
		}
	}
	for _, block := range blocks {
		for _, instruction := range block.Instructions {
			if instruction.Result == nil {
				continue
			}
			if _, exists := valueLabels[instruction.Result]; exists {
				return "", fmt.Errorf("value %s has multiple role labels", instruction.Result.ID)
			}
			valueLabels[instruction.Result] = fmt.Sprintf("r%d", resultIndex)
			resultIndex++
		}
	}
	if len(valueLabels) != len(fn.Values) {
		return "", fmt.Errorf("labeled %d of %d values", len(valueLabels), len(fn.Values))
	}

	var out strings.Builder
	fmt.Fprintf(&out, "signature=%v->%v;values=[", fn.Signature.Params, fn.Signature.Results)
	for i, value := range fn.Values {
		if i != 0 {
			out.WriteByte(',')
		}
		label := valueLabels[value]
		fmt.Fprintf(&out, "%s:%s", label, value.Kind)
		if value.Kind == ir.ValueConstant {
			if value.Constant == nil {
				return "", fmt.Errorf("constant %s has no payload", value.ID)
			}
			fmt.Fprintf(&out, "(%t)", value.Constant.Bool)
		}
	}
	out.WriteString("];")
	for i, block := range blocks {
		if i != 0 {
			out.WriteByte(';')
		}
		fmt.Fprintf(&out, "B%d:", i)
		for j, instruction := range block.Instructions {
			if j != 0 {
				out.WriteByte(',')
			}
			resultLabel := "-"
			if instruction.Result != nil {
				resultLabel = valueLabels[instruction.Result]
			}
			fmt.Fprintf(&out, "%s(result=%s,operands=[", instruction.Op, resultLabel)
			for k, operand := range instruction.Operands {
				if k != 0 {
					out.WriteByte(',')
				}
				label := valueLabels[operand]
				if label == "" {
					return "", fmt.Errorf("operand %s has no role label", operand.ID)
				}
				out.WriteString(label)
			}
			out.WriteString("]")
			if instruction.Phi != nil {
				out.WriteString(",phi=[")
				for k, input := range instruction.Phi.Inputs {
					if k != 0 {
						out.WriteByte(',')
					}
					blockLabel, ok := blockLabels[input.Block]
					valueLabel := valueLabels[input.Value]
					if !ok || valueLabel == "" {
						return "", fmt.Errorf("phi input %d has no role labels", k)
					}
					fmt.Fprintf(&out, "[%s:%s]", blockLabel, valueLabel)
				}
				out.WriteByte(']')
			}
			out.WriteByte(')')
		}
		if len(block.Successors) != 0 {
			out.WriteString("->[")
			for j, successor := range block.Successors {
				if j != 0 {
					out.WriteByte(',')
				}
				out.WriteString(blockLabels[successor])
			}
			out.WriteByte(']')
		}
	}
	return out.String(), nil
}

func todoShapeDiscoveryBlocks(entry *ir.Block) ([]*ir.Block, map[*ir.Block]string, error) {
	if entry == nil {
		return nil, nil, fmt.Errorf("nil entry")
	}
	labels := map[*ir.Block]string{entry: "B0"}
	blocks := []*ir.Block{entry}
	for i := 0; i < len(blocks); i++ {
		for _, successor := range blocks[i].Successors {
			if _, exists := labels[successor]; exists {
				continue
			}
			labels[successor] = fmt.Sprintf("B%d", len(blocks))
			blocks = append(blocks, successor)
		}
	}
	return blocks, labels, nil
}

// TestTodoRefinementIntegration proves the actual extracted Todo functions,
// rather than a re-encoded fixture. Evaluation is intentionally only a
// post-check oracle over all four literal input rows; the refinement itself is
// established by CheckRefinement with an independent expected term and proof.
func TestTodoRefinementIntegration(t *testing.T) {
	tests := []struct {
		name        string
		secondParam string
		expected    func() tt.Term
		certificate func() tt.Proof
		// Rows are (done=false, second=false), (false,true),
		// (true,false), (true,true).
		want [4]bool
	}{
		{
			name:        "Next",
			secondParam: "toggle",
			expected:    todoproof.ExpectedNextTerm,
			certificate: todoproof.NextCertificate,
			want:        [4]bool{false, true, true, false},
		},
		{
			name:        "Reset",
			secondParam: "reset",
			expected:    todoproof.ExpectedResetTerm,
			certificate: todoproof.ResetCertificate,
			want:        [4]bool{false, false, true, false},
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fn := todoShapeLoad(t, todoShapePackage, test.name)
			params := make([]ssaextract.ParameterBinding, 0, 2)
			for _, value := range fn.Values {
				if value.Kind != ir.ValueParameter {
					continue
				}
				name := "done"
				if len(params) == 1 {
					name = test.secondParam
				}
				params = append(params, ssaextract.ParameterBinding{Value: value.ID, Name: name})
			}
			if len(params) != 2 {
				t.Fatalf("extracted %s has %d parameters, want 2", test.name, len(params))
			}
			mapping, err := ssaextract.Translate(fn, params)
			if err != nil {
				t.Fatalf("Translate(%s): %v", test.name, err)
			}
			property := ssaextract.Property{Expected: test.expected(), Proof: test.certificate()}
			if err := ssaextract.CheckRefinement(fn, mapping.Entry, mapping, property); err != nil {
				t.Fatalf("CheckRefinement(%s): %v", test.name, err)
			}
			if test.name == "Next" {
				if err := ssaextract.CheckTodoNextRefinement(fn, mapping.Entry, mapping, property); err != nil {
					t.Fatalf("CheckTodoNextRefinement: %v", err)
				}
			} else if err := ssaextract.CheckTodoResetRefinement(fn, mapping.Entry, mapping, property); err != nil {
				t.Fatalf("CheckTodoResetRefinement: %v", err)
			}

			for row, want := range test.want {
				done := row >= 2
				second := row%2 == 1
				environment := tt.Environment{
					"done":           tt.BoolValue(done),
					test.secondParam: tt.BoolValue(second),
				}
				value, err := tt.Eval(mapping.Root.Term, environment)
				if err != nil {
					t.Fatalf("post-check Eval(%s, row=%d): %v", test.name, row, err)
				}
				got, ok := value.Bool()
				if !ok || got != want {
					t.Fatalf("post-check Eval(%s, row=%d) = (%v,%t), want literal %t", test.name, row, value, ok, want)
				}
			}
			t.Logf("%s real LoadAndExtract+Translate+CheckRefinement passed; exhaustive literal rows=%v", test.name, test.want)
		})
	}
}
