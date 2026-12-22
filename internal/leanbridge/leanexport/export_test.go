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

// syntheticSigned64GeqFunction is a mechanics-only fixture with the approved
// shape, not a production binding or a proof fixture.
func syntheticSigned64GeqFunction() *ir.Function {
	parameter := &ir.Value{ID: "synthetic_parameter", Type: ir.TypeInt, Kind: ir.ValueParameter}
	constant := &ir.Value{
		ID: "synthetic_three", Type: ir.TypeInt, Kind: ir.ValueConstant,
		Constant: &ir.Constant{Type: ir.TypeInt, Int: 3},
	}
	result := &ir.Value{ID: "synthetic_comparison", Type: ir.TypeBool, Kind: ir.ValueInstruction}
	geq := &ir.Instruction{Op: ir.OpGeq, Result: result, Operands: []*ir.Value{parameter, constant}}
	ret := &ir.Instruction{Op: ir.OpReturn, Operands: []*ir.Value{result}}
	block := &ir.Block{ID: "synthetic_entry", Instructions: []*ir.Instruction{geq, ret}}
	return &ir.Function{
		ID: "synthetic_signed64_geq", PackagePath: "example/synthetic", Name: "Signed64Geq",
		Signature: ir.Signature{Params: []ir.Type{ir.TypeInt}, Results: []ir.Type{ir.TypeBool}},
		Source:    ir.SourceFile{Path: "synthetic.go", SHA256: sha256.Sum256([]byte("synthetic signed 64 geq"))},
		Entry:     block, Blocks: []*ir.Block{block},
		Values: []*ir.Value{parameter, constant, result},
	}
}

func TestExportSigned64GeqSyntheticGoldenAndDeterministic(t *testing.T) {
	const declaration = "Synthetic.Signed64Geq"
	want := "" +
		"def Synthetic.Signed64Geq (arg0 : Int) : Bool :=\n" +
		"  if arg0 >= (3 : Int) then true else false\n"
	fn := syntheticSigned64GeqFunction()
	for iteration := 0; iteration < 3; iteration++ {
		got, err := ExportSigned64Geq(fn, declaration)
		if err != nil {
			t.Fatalf("ExportSigned64Geq iteration %d: %v", iteration, err)
		}
		if !bytes.Equal(got, []byte(want)) {
			t.Fatalf("ExportSigned64Geq iteration %d mismatch\n got:\n%s\nwant:\n%s", iteration, got, want)
		}
		if !bytes.HasSuffix(got, []byte("\n")) {
			t.Fatalf("ExportSigned64Geq output lacks a final newline: %q", got)
		}
		if bytes.Contains(got, []byte(":=\n  arg0 >= (3 : Int)\n")) {
			t.Fatalf("ExportSigned64Geq emitted a Prop comparison as the Bool body:\n%s", got)
		}
		for _, forbidden := range []string{"theorem", "proof", "spec", "expected", "#print"} {
			if bytes.Contains(got, []byte(forbidden)) {
				t.Fatalf("ExportSigned64Geq output contains proof, specification, or audit material %q:\n%s", forbidden, got)
			}
		}
	}
}

func TestExportSigned64GeqSyntheticAppConstantAndDeclaration(t *testing.T) {
	tests := []struct {
		name         string
		constant     int64
		declaration  string
		constantText string
	}{
		{name: "app constant and names", constant: 5, declaration: "GoTT.Backoff.Implementation", constantText: "5"},
		{name: "negative", constant: -7, declaration: "External.LowerBound", constantText: "-7"},
		{name: "minimum int64", constant: math.MinInt64, declaration: "External.Minimum", constantText: "-9223372036854775808"},
		{name: "maximum int64", constant: math.MaxInt64, declaration: "External.Maximum", constantText: "9223372036854775807"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fn := syntheticSigned64GeqFunction()
			fn.Values[1].Constant.Int = test.constant
			want := "def " + test.declaration + " (arg0 : Int) : Bool :=\n" +
				"  if arg0 >= (" + test.constantText + " : Int) then true else false\n"
			if fixed, err := ExportSigned64Geq(fn, test.declaration); err == nil || fixed != nil || !strings.Contains(err.Error(), "exactly 3") {
				t.Fatalf("fixed RestartCap exporter accepted app constant %d: source=%q error=%v", test.constant, fixed, err)
			}
			explicit, err := ExportSigned64GeqConstant(fn, test.declaration, test.constant)
			if err != nil {
				t.Fatalf("ExportSigned64GeqConstant rejected matching constant %d: %v", test.constant, err)
			}
			if !bytes.Equal(explicit, []byte(want)) {
				t.Fatalf("constant-aware export mismatch\n got:\n%s\nwant:\n%s", explicit, want)
			}
			if got, err := ExportSigned64GeqConstant(fn, test.declaration, test.constant+1); err == nil || got != nil || !strings.Contains(err.Error(), "authenticated constant") {
				t.Fatalf("ExportSigned64GeqConstant accepted mismatched constant: source=%q error=%v", got, err)
			}
		})
	}
}

func TestExportSigned64GeqSyntheticDeclarationValidation(t *testing.T) {
	for _, declaration := range []string{
		"Synthetic", "Signed64Geq", "Synthetic.Signed64Geq'",
		"Synthetic.Signed64Geq2", "Synthetic.Signed64Geq'.Next",
		"Synthetic.RestartCap.Implementation",
	} {
		got, err := ExportSigned64Geq(syntheticSigned64GeqFunction(), declaration)
		if err != nil {
			t.Errorf("ExportSigned64Geq rejected valid declaration %q: %v", declaration, err)
			continue
		}
		if !bytes.HasPrefix(got, []byte("def "+declaration+" ")) {
			t.Errorf("ExportSigned64Geq did not use declaration %q:\n%s", declaration, got)
		}
	}
	for _, declaration := range []string{
		"", "Bad Name", "Bad\nName", "Bad/Name", "Bad..Name", "\xff",
		"def", "by", "Synthetic.def", "Synthetic.by",
		"next", "Synthetic.next", "Synthetic._next", "_Signed64Geq",
		"Synthetic.123", "Synthetic.9lives", "Synthetic.'bad", "123.Synthetic",
		".Synthetic", "Synthetic.", "Synthetic..Name",
		"Synthetic.Éclair", "Synthetic.Signed64É", "Synthetic.Signed64Geq!",
	} {
		got, err := ExportSigned64Geq(syntheticSigned64GeqFunction(), declaration)
		if err == nil || got != nil {
			t.Errorf("ExportSigned64Geq accepted unsafe declaration %q: source=%q error=%v", declaration, got, err)
		}
	}
}

func TestExportSigned64GeqSyntheticRejectsInvalidInput(t *testing.T) {
	if got, err := ExportSigned64Geq(nil, "Synthetic.Signed64Geq"); err == nil || got != nil {
		t.Fatalf("ExportSigned64Geq accepted nil function: source=%q error=%v", got, err)
	}
	fn := syntheticSigned64GeqFunction()
	fn.Values[0].ID = ""
	if got, err := ExportSigned64Geq(fn, "Synthetic.Signed64Geq"); err == nil || got != nil || !strings.Contains(err.Error(), "invalid function IR") {
		t.Fatalf("ExportSigned64Geq accepted invalid IR: source=%q error=%v", got, err)
	}
}

func TestExportSigned64GeqSyntheticRejectsNonApprovedShapes(t *testing.T) {
	tests := []struct {
		name   string
		mutate func(*ir.Function)
		want   string
	}{
		{name: "wrong operand order", mutate: func(fn *ir.Function) {
			geq := fn.Entry.Instructions[0]
			geq.Operands[0], geq.Operands[1] = geq.Operands[1], geq.Operands[0]
		}, want: "operands"},
		{name: "wrong signature parameter type", mutate: func(fn *ir.Function) {
			fn.Signature.Params[0] = ir.TypeBool
		}, want: "TypeInt parameter"},
		{name: "wrong signature result type", mutate: func(fn *ir.Function) {
			fn.Signature.Results[0] = ir.TypeInt
		}, want: "TypeBool result"},
		{name: "wrong parameter value type", mutate: func(fn *ir.Function) {
			fn.Values[0].Type = ir.TypeBool
		}, want: "parameter value"},
		{name: "wrong constant value and payload types", mutate: func(fn *ir.Function) {
			fn.Values[1].Type = ir.TypeBool
			fn.Values[1].Constant.Type = ir.TypeBool
		}, want: "valid TypeInt constant"},
		{name: "wrong constant", mutate: func(fn *ir.Function) {
			fn.Values[1].Constant.Int = 4
		}, want: "exactly 3"},
		{name: "wrong instruction result type", mutate: func(fn *ir.Function) {
			fn.Values[2].Type = ir.TypeInt
		}, want: "instruction result value"},
		{name: "missing signature parameter", mutate: func(fn *ir.Function) {
			fn.Signature.Params = nil
		}, want: "TypeInt parameter"},
		{name: "missing signature result", mutate: func(fn *ir.Function) {
			fn.Signature.Results = nil
		}, want: "TypeBool result"},
		{name: "missing parameter value", mutate: func(fn *ir.Function) {
			fn.Values = fn.Values[1:]
			fn.Entry.Instructions[0].Operands[0] = fn.Values[0]
		}, want: "exactly three values"},
		{name: "missing constant value", mutate: func(fn *ir.Function) {
			parameter, result := fn.Values[0], fn.Values[2]
			fn.Values = []*ir.Value{parameter, result}
			fn.Entry.Instructions[0].Operands[1] = parameter
		}, want: "exactly three values"},
		{name: "missing instruction result value", mutate: func(fn *ir.Function) {
			fn.Values = fn.Values[:2]
			fn.Entry.Instructions[0].Result = nil
			fn.Entry.Instructions[1].Operands[0] = fn.Values[0]
		}, want: "exactly three values"},
		{name: "duplicate value", mutate: func(fn *ir.Function) {
			fn.Values = append(fn.Values, fn.Values[0])
		}, want: "invalid function IR"},
		{name: "extra value", mutate: func(fn *ir.Function) {
			fn.Values = append(fn.Values, &ir.Value{
				ID: "synthetic_extra", Type: ir.TypeBool, Kind: ir.ValueConstant,
				Constant: &ir.Constant{Type: ir.TypeBool, Bool: true},
			})
		}, want: "exactly three values"},
		{name: "missing Geq instruction", mutate: func(fn *ir.Function) {
			fn.Entry.Instructions = fn.Entry.Instructions[1:]
		}, want: "exactly two instructions"},
		{name: "missing return instruction", mutate: func(fn *ir.Function) {
			fn.Entry.Instructions = fn.Entry.Instructions[:1]
		}, want: "exactly two instructions"},
		{name: "duplicate instruction", mutate: func(fn *ir.Function) {
			fn.Entry.Instructions = append(fn.Entry.Instructions, fn.Entry.Instructions[0])
		}, want: "exactly two instructions"},
		{name: "extra instruction", mutate: func(fn *ir.Function) {
			fn.Entry.Instructions = append(fn.Entry.Instructions, &ir.Instruction{
				Op: ir.OpNot, Operands: []*ir.Value{fn.Values[2]},
			})
		}, want: "exactly two instructions"},
		{name: "extra block", mutate: func(fn *ir.Function) {
			fn.Blocks = append(fn.Blocks, &ir.Block{ID: "synthetic_extra_block"})
		}, want: "exactly one entry block"},
		{name: "successor", mutate: func(fn *ir.Function) {
			fn.Entry.Successors = []*ir.Block{fn.Entry}
		}, want: "successors"},
		{name: "unsupported Geq operation", mutate: func(fn *ir.Function) {
			fn.Entry.Instructions[0].Op = ir.OpAdd
		}, want: "Geq"},
		{name: "unsupported return operation", mutate: func(fn *ir.Function) {
			fn.Entry.Instructions[1].Op = ir.OpNot
		}, want: "final instruction"},
		{name: "phi instruction", mutate: func(fn *ir.Function) {
			geq := fn.Entry.Instructions[0]
			geq.Op = ir.OpPhi
			geq.Phi = &ir.Phi{Result: fn.Values[2]}
		}, want: "phi instructions"},
		{name: "phi value", mutate: func(fn *ir.Function) {
			fn.Values[2].Kind = ir.ValuePhi
		}, want: "phi values"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fn := syntheticSigned64GeqFunction()
			test.mutate(fn)
			got, err := ExportSigned64Geq(fn, "Synthetic.Signed64Geq")
			if err == nil || !strings.Contains(err.Error(), test.want) {
				t.Fatalf("ExportSigned64Geq error = %v, want fragment %q", err, test.want)
			}
			if got != nil {
				t.Fatalf("ExportSigned64Geq returned source after rejecting shape:\n%s", got)
			}
		})
	}
}

func TestExportSigned64GeqSyntheticDoesNotRelaxBoolExport(t *testing.T) {
	got, err := Export(syntheticSigned64GeqFunction(), "Synthetic.Signed64Geq")
	if err == nil || got != nil || !strings.Contains(err.Error(), "TypeInt") {
		t.Fatalf("Bool Export accepted the signed-int shape: source=%q error=%v", got, err)
	}
}
