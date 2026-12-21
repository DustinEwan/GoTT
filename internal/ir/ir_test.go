package ir

import (
	"crypto/sha256"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

type tinyGraph struct {
	function   *Function
	parameter  *Value
	falseValue *Value
	phiValue   *Value
	entry      *Block
	left       *Block
	right      *Block
	merge      *Block
}

// newTinyGraph builds a branch/phi graph without relying on SSA-generated
// names or on the order of instructions within a block.
func newTinyGraph() *tinyGraph {
	parameter := &Value{
		ID:     "argument",
		Type:   TypeBool,
		Kind:   ValueParameter,
		Source: SourcePos{File: "tiny.go", Line: 3, Column: 14},
	}
	falseValue := &Value{
		ID:       "false",
		Type:     TypeBool,
		Kind:     ValueConstant,
		Source:   SourcePos{File: "tiny.go", Line: 5, Column: 12},
		Constant: &Constant{Type: TypeBool, Bool: false},
	}
	phiValue := &Value{
		ID:     "merged",
		Type:   TypeBool,
		Kind:   ValuePhi,
		Source: SourcePos{File: "tiny.go", Line: 7, Column: 2},
	}

	entry := &Block{ID: "entry"}
	left := &Block{ID: "left"}
	right := &Block{ID: "right"}
	merge := &Block{ID: "merge"}

	branchPosition := SourcePos{File: "tiny.go", Line: 4, Column: 2}
	entry.Instructions = []*Instruction{{
		Op:       OpBranch,
		Operands: []*Value{parameter},
		Source:   branchPosition,
	}}
	entry.Successors = []*Block{left, right}
	left.Instructions = []*Instruction{{Op: OpJump}}
	left.Successors = []*Block{merge}
	right.Instructions = []*Instruction{{Op: OpJump}}
	right.Successors = []*Block{merge}

	phiPosition := SourcePos{File: "tiny.go", Line: 6, Column: 2}
	merge.Instructions = []*Instruction{
		{
			Op:     OpPhi,
			Result: phiValue,
			Source: phiPosition,
			Phi: &Phi{
				Result: phiValue,
				Inputs: []PhiInput{
					{Value: parameter, Block: left},
					{Value: falseValue, Block: right},
				},
			},
		},
		{
			Op:       OpReturn,
			Operands: []*Value{phiValue},
			Source:   SourcePos{File: "tiny.go", Line: 7, Column: 2},
		},
	}

	source := SourceFile{
		Path:   "tiny.go",
		SHA256: sha256.Sum256([]byte("package tiny\n")),
	}
	function := &Function{
		ID:          "tiny-function",
		PackagePath: "example.com/tiny",
		Name:        "Tiny",
		Signature: Signature{
			Params:  []Type{TypeBool},
			Results: []Type{TypeBool},
		},
		Source:   source,
		Position: SourcePos{File: source.Path, Line: 2, Column: 1},
		Entry:    entry,
		Blocks:   []*Block{entry, left, right, merge},
		Values:   []*Value{parameter, falseValue, phiValue},
	}
	return &tinyGraph{
		function:   function,
		parameter:  parameter,
		falseValue: falseValue,
		phiValue:   phiValue,
		entry:      entry,
		left:       left,
		right:      right,
		merge:      merge,
	}
}

func TestHashFileAndSourcePositions(t *testing.T) {
	dir := t.TempDir()
	path := filepath.Join(dir, "source.go")
	contents := []byte("package example\n\nfunc Allow() bool { return true }\n")
	if err := os.WriteFile(path, contents, 0o600); err != nil {
		t.Fatalf("write source fixture: %v", err)
	}

	source, err := HashFile(path)
	if err != nil {
		t.Fatalf("HashFile() error = %v", err)
	}
	wantHash := sha256.Sum256(contents)
	if source.Path != path {
		t.Errorf("HashFile() path = %q, want %q", source.Path, path)
	}
	if source.SHA256 != wantHash {
		t.Errorf("HashFile() SHA256 = %x, want %x", source.SHA256, wantHash)
	}

	graph := newTinyGraph()
	graph.function.Source = source
	graph.function.Position = SourcePos{File: path, Line: 3, Column: 6}
	graph.entry.Instructions[0].Source = SourcePos{File: path, Line: 4, Column: 2}
	if err := ValidateFunction(graph.function); err != nil {
		t.Fatalf("ValidateFunction() with hashed source error = %v", err)
	}
	if graph.function.Source.SHA256 != wantHash {
		t.Errorf("function source hash changed during validation")
	}
	if got, want := graph.function.Position, (SourcePos{File: path, Line: 3, Column: 6}); got != want {
		t.Errorf("function position = %+v, want %+v", got, want)
	}
	if got, want := graph.entry.Instructions[0].Source, (SourcePos{File: path, Line: 4, Column: 2}); got != want {
		t.Errorf("instruction position = %+v, want %+v", got, want)
	}

	if _, err := HashFile(filepath.Join(dir, "missing.go")); err == nil {
		t.Error("HashFile() with a missing file returned nil error")
	}
}

func TestValidateFunctionAcceptsTinyGraph(t *testing.T) {
	graph := newTinyGraph()
	if err := ValidateFunction(graph.function); err != nil {
		t.Fatalf("ValidateFunction() error = %v", err)
	}
	if graph.function.Entry != graph.entry {
		t.Error("entry block identity was not preserved")
	}
	if len(graph.merge.Instructions[0].Phi.Inputs) != 2 {
		t.Error("phi inputs were not preserved")
	}
}

func TestValidateFunctionRejectsBrokenReferences(t *testing.T) {
	tests := []struct {
		name   string
		mutate func(*tinyGraph)
		want   string
	}{
		{
			name: "successor outside function",
			mutate: func(g *tinyGraph) {
				g.entry.Successors = append(g.entry.Successors, &Block{ID: "outside"})
			},
			want: "outside the function",
		},
		{
			name: "nil successor",
			mutate: func(g *tinyGraph) {
				g.entry.Successors[0] = nil
			},
			want: "successor",
		},
		{
			name: "operand outside function",
			mutate: func(g *tinyGraph) {
				g.entry.Instructions[0].Operands = []*Value{{
					ID: "ghost", Type: TypeBool, Kind: ValueParameter,
				}}
			},
			want: "operand",
		},
		{
			name: "instruction result outside function",
			mutate: func(g *tinyGraph) {
				g.merge.Instructions[1].Result = &Value{
					ID: "ghost-result", Type: TypeBool, Kind: ValueInstruction,
				}
			},
			want: "result",
		},
		{
			name: "phi value outside function",
			mutate: func(g *tinyGraph) {
				g.merge.Instructions[0].Phi.Inputs[0].Value = &Value{
					ID: "ghost-phi", Type: TypeBool, Kind: ValueParameter,
				}
			},
			want: "phi input",
		},
		{
			name: "phi block outside function",
			mutate: func(g *tinyGraph) {
				g.merge.Instructions[0].Phi.Inputs[0].Block = &Block{ID: "outside"}
			},
			want: "phi input",
		},
		{
			name: "phi block is not predecessor",
			mutate: func(g *tinyGraph) {
				g.merge.Instructions[0].Phi.Inputs[0].Block = g.entry
			},
			want: "not a predecessor",
		},
		{
			name: "phi result differs from instruction result",
			mutate: func(g *tinyGraph) {
				g.merge.Instructions[0].Phi.Result = g.parameter
			},
			want: "differs",
		},
	}

	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			graph := newTinyGraph()
			test.mutate(graph)
			err := ValidateFunction(graph.function)
			if err == nil {
				t.Fatal("ValidateFunction() returned nil error for broken graph")
			}
			if !strings.Contains(err.Error(), test.want) {
				t.Errorf("ValidateFunction() error = %q, want substring %q", err, test.want)
			}
		})
	}
}

func TestValidateFunctionRejectsDuplicateIDs(t *testing.T) {
	graph := newTinyGraph()
	graph.function.Values = append(graph.function.Values, &Value{
		ID: graph.parameter.ID, Type: TypeBool, Kind: ValueParameter,
	})
	if err := ValidateFunction(graph.function); err == nil || !strings.Contains(err.Error(), "duplicate value ID") {
		t.Errorf("ValidateFunction() error = %v, want duplicate value ID error", err)
	}
}
