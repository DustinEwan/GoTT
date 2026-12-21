// Synthetic fixture — mechanics only; not production verification
package leanexport

import (
	"bytes"
	"crypto/sha256"
	"math"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/internal/ir"
)

func syntheticBoolExportFunction() *ir.Function {
	left := &ir.Value{ID: "left", Type: ir.TypeBool, Kind: ir.ValueParameter}
	constant := &ir.Value{ID: "true", Type: ir.TypeBool, Kind: ir.ValueConstant, Constant: &ir.Constant{Type: ir.TypeBool, Bool: true}}
	andResult := &ir.Value{ID: "and", Type: ir.TypeBool, Kind: ir.ValueInstruction}
	orResult := &ir.Value{ID: "or", Type: ir.TypeBool, Kind: ir.ValueInstruction}
	notResult := &ir.Value{ID: "not", Type: ir.TypeBool, Kind: ir.ValueInstruction}
	and := &ir.Instruction{Op: ir.OpAnd, Result: andResult, Operands: []*ir.Value{left, constant}}
	or := &ir.Instruction{Op: ir.OpOr, Result: orResult, Operands: []*ir.Value{andResult, constant}}
	not := &ir.Instruction{Op: ir.OpNot, Result: notResult, Operands: []*ir.Value{orResult}}
	ret := &ir.Instruction{Op: ir.OpReturn, Operands: []*ir.Value{notResult}}
	block := &ir.Block{ID: "entry", Instructions: []*ir.Instruction{and, or, not, ret}}
	return &ir.Function{
		ID: "synthetic", PackagePath: "example/synthetic", Name: "Calculate",
		Signature: ir.Signature{Params: []ir.Type{ir.TypeBool}, Results: []ir.Type{ir.TypeBool}},
		Source:    ir.SourceFile{Path: "synthetic.go", SHA256: sha256.Sum256([]byte("synthetic"))},
		Entry:     block, Blocks: []*ir.Block{block},
		Values: []*ir.Value{left, constant, andResult, orResult, notResult},
	}
}

func TestExportSyntheticBoolFragmentIsDeterministic(t *testing.T) {
	fn := syntheticBoolExportFunction()
	got, err := Export(fn, "Synthetic.Calculate")
	if err != nil {
		t.Fatalf("Export: %v", err)
	}
	want := "" +
		"def Synthetic.Calculate (arg0 : Bool) : Bool :=\n" +
		"  let v0 := (arg0 && true)\n" +
		"  let v1 := (v0 || true)\n" +
		"  let v2 := (!v1)\n" +
		"  v2\n"
	if !bytes.Equal(got, []byte(want)) {
		t.Fatalf("export mismatch\n got:\n%s\nwant:\n%s", got, want)
	}
	if bytes.Contains(got, []byte("Int")) || bytes.Contains(got, []byte("#print")) {
		t.Fatalf("export contains an unbounded integer mapping or audit command:\n%s", got)
	}
	again, err := ExportFunction(fn, "Synthetic.Calculate")
	if err != nil || !bytes.Equal(got, again) {
		t.Fatalf("ExportFunction is not identical: %v", err)
	}
	// Non-parameter value slice order is not semantically meaningful; IDs and
	// instruction order determine the rendered names.
	fn.Values[2], fn.Values[3] = fn.Values[3], fn.Values[2]
	reordered, err := Export(fn, "Synthetic.Calculate")
	if err != nil || !bytes.Equal(got, reordered) {
		t.Fatalf("reordering values changed export: %v", err)
	}
}

func TestExportSyntheticBoolFragmentAllowsZeroParameters(t *testing.T) {
	fn := syntheticBoolExportFunction()
	fn.Signature.Params = nil
	fn.Values = fn.Values[1:]
	fn.Entry.Instructions[0].Operands[0] = fn.Values[0]
	got, err := Export(fn, "Synthetic.Calculate")
	if err != nil {
		t.Fatalf("Export with zero parameters: %v", err)
	}
	want := "" +
		"def Synthetic.Calculate : Bool :=\n" +
		"  let v0 := (true && true)\n" +
		"  let v1 := (v0 || true)\n" +
		"  let v2 := (!v1)\n" +
		"  v2\n"
	if !bytes.Equal(got, []byte(want)) {
		t.Fatalf("zero-parameter export mismatch\n got:\n%s\nwant:\n%s", got, want)
	}
}

func TestExportSyntheticRejectsIntegerAndTamperedIR(t *testing.T) {
	tests := []struct {
		name   string
		mutate func(*ir.Function)
		want   string
	}{
		{name: "integer parameter", mutate: func(fn *ir.Function) {
			fn.Signature.Params[0] = ir.TypeInt
			fn.Values[0].Type = ir.TypeInt
		}, want: "TypeInt"},
		{name: "integer result", mutate: func(fn *ir.Function) {
			fn.Signature.Results[0] = ir.TypeInt
		}, want: "integer"},
		{name: "integer constant", mutate: func(fn *ir.Function) {
			fn.Values[1].Type = ir.TypeInt
			fn.Values[1].Constant = &ir.Constant{Type: ir.TypeInt, Int: math.MaxInt64}
		}, want: "overflow"},
		{name: "integer operand omitted from values", mutate: func(fn *ir.Function) {
			fn.Entry.Instructions[0].Operands[0] = &ir.Value{ID: "hidden", Type: ir.TypeInt, Kind: ir.ValueParameter}
		}, want: "invalid function IR"},
		{name: "arithmetic", mutate: func(fn *ir.Function) {
			fn.Entry.Instructions[0].Op = ir.OpAdd
		}, want: "unsupported"},
		{name: "xor", mutate: func(fn *ir.Function) {
			fn.Entry.Instructions[0].Op = ir.OpXor
		}, want: "unsupported"},
		{name: "forward reference", mutate: func(fn *ir.Function) {
			fn.Entry.Instructions[0], fn.Entry.Instructions[1] = fn.Entry.Instructions[1], fn.Entry.Instructions[0]
		}, want: "defined before"},
		{name: "multiple results", mutate: func(fn *ir.Function) {
			fn.Signature.Results = append(fn.Signature.Results, ir.TypeBool)
		}, want: "exactly one Bool result"},
		{name: "control flow", mutate: func(fn *ir.Function) {
			fn.Entry.Successors = []*ir.Block{fn.Entry}
		}, want: "successors"},
		{name: "extra block", mutate: func(fn *ir.Function) {
			fn.Blocks = append(fn.Blocks, &ir.Block{ID: "extra"})
		}, want: "one entry block"},
		{name: "extra parameter", mutate: func(fn *ir.Function) {
			fn.Values = append([]*ir.Value{{ID: "extra", Type: ir.TypeBool, Kind: ir.ValueParameter}}, fn.Values...)
		}, want: "parameter beyond its signature"},
		{name: "two Bool parameters with reordered values", mutate: func(fn *ir.Function) {
			right := &ir.Value{ID: "right", Type: ir.TypeBool, Kind: ir.ValueParameter}
			fn.Signature.Params = append(fn.Signature.Params, ir.TypeBool)
			fn.Entry.Instructions[0].Operands[1] = right
			fn.Values = append([]*ir.Value{right, fn.Values[0]}, fn.Values[1:]...)
		}, want: "zero or one Bool parameter"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fn := syntheticBoolExportFunction()
			test.mutate(fn)
			got, err := Export(fn, "Synthetic.Calculate")
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("Export error = %v, want fragment %q", err, test.want)
			}
			if got != nil {
				t.Fatalf("Export returned source after rejecting tampered IR:\n%s", got)
			}
		})
	}
	for _, name := range []string{"", "Bad Name", "Bad\nName", "Bad/Name", "Bad..Name", "\xff"} {
		if got, err := Export(syntheticBoolExportFunction(), name); err == nil || got != nil {
			t.Fatalf("Export accepted unsafe declaration name %q: source=%q error=%v", name, got, err)
		}
	}
}
