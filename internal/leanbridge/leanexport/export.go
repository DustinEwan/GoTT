// Package leanexport translates only an explicitly supported, straight-line
// Boolean SSA fragment. It is not a general Lean proof exporter.
package leanexport

import (
	"fmt"
	"strings"
	"unicode"

	"github.com/DustinEwan/GoTT/internal/ir"
)

// Export renders exactly one straight-line function using zero or one Bool
// parameter, a Bool result, Boolean constants, and/or/not, and return. Integer
// types, multiple parameters, arithmetic, control flow, phi nodes, and every
// other operation are rejected before any Lean source is produced. Multiple
// same-type parameters are not bound from unnamed IR value order. There is
// deliberately no implicit unbounded Lean Int mapping and therefore no implicit
// overflow semantics.
func Export(function *ir.Function, declaration string) ([]byte, error) {
	if function == nil {
		return nil, fmt.Errorf("cannot export a nil function")
	}
	if len(function.Signature.Params) > 1 {
		return nil, fmt.Errorf("only zero or one Bool parameter is supported; multiple parameters have ambiguous ordered bindings")
	}
	if err := ir.ValidateFunction(function); err != nil {
		return nil, fmt.Errorf("invalid function IR: %w", err)
	}
	if err := validateLeanDeclaration(declaration); err != nil {
		return nil, err
	}
	if len(function.Blocks) != 1 || function.Entry == nil || function.Entry != function.Blocks[0] {
		return nil, fmt.Errorf("only one entry block is supported")
	}
	entry := function.Entry
	if len(entry.Successors) != 0 {
		return nil, fmt.Errorf("control-flow successors are unsupported")
	}
	if len(function.Signature.Results) != 1 || function.Signature.Results[0] != ir.TypeBool {
		return nil, fmt.Errorf("exactly one Bool result is required; integer and unbounded domains are unsupported")
	}
	for index, parameter := range function.Signature.Params {
		if parameter != ir.TypeBool {
			if parameter == ir.TypeInt {
				return nil, fmt.Errorf("parameter %d has TypeInt; explicit width/domain semantics are required", index)
			}
			return nil, fmt.Errorf("parameter %d is not Bool", index)
		}
	}

	// Reject every integer-bearing shape, including operands or constants that
	// a caller omitted from Function.Values, before interpreting any operation.
	for index, parameter := range function.Signature.Params {
		if parameter == ir.TypeInt {
			return nil, fmt.Errorf("parameter %d has TypeInt; explicit width/domain semantics are required", index)
		}
	}
	if function.Signature.Results[0] == ir.TypeInt {
		return nil, fmt.Errorf("result has TypeInt; explicit width/domain semantics are required")
	}
	for _, value := range function.Values {
		if value == nil {
			return nil, fmt.Errorf("function contains a nil value")
		}
		if value.Type == ir.TypeInt || (value.Constant != nil && value.Constant.Type == ir.TypeInt) {
			return nil, fmt.Errorf("value %q has TypeInt; explicit width/domain and overflow semantics are required", value.ID)
		}
		if value.Type != ir.TypeBool {
			return nil, fmt.Errorf("value %q is not Bool", value.ID)
		}
	}
	for _, instruction := range entry.Instructions {
		if instruction == nil {
			return nil, fmt.Errorf("entry block contains a nil instruction")
		}
		if instruction.Result != nil && instruction.Result.Type == ir.TypeInt {
			return nil, fmt.Errorf("instruction result has TypeInt; explicit width/domain semantics are required")
		}
		for _, operand := range instruction.Operands {
			if operand == nil {
				return nil, fmt.Errorf("instruction has a nil operand")
			}
			if operand.Type == ir.TypeInt {
				return nil, fmt.Errorf("operand %q has TypeInt; explicit width/domain semantics are required", operand.ID)
			}
			if operand.Type != ir.TypeBool {
				return nil, fmt.Errorf("operand %q is not Bool", operand.ID)
			}
		}
	}

	parameters := make(map[*ir.Value]int, len(function.Signature.Params))
	constants := make(map[*ir.Value]bool)
	registered := make(map[*ir.Value]struct{}, len(function.Values))
	for _, value := range function.Values {
		registered[value] = struct{}{}
		switch value.Kind {
		case ir.ValueParameter:
			if value.Constant != nil {
				return nil, fmt.Errorf("parameter %q has a constant payload", value.ID)
			}
		case ir.ValueConstant:
			if value.Constant == nil || value.Constant.Type != ir.TypeBool || value.Constant.Int != 0 {
				return nil, fmt.Errorf("constant %q is not an exact Bool constant", value.ID)
			}
			constants[value] = value.Constant.Bool
		case ir.ValueInstruction:
			// Instruction producers are bound while walking the block below.
		case ir.ValuePhi, ir.ValueKindInvalid:
			return nil, fmt.Errorf("value %q has unsupported kind %s", value.ID, value.Kind)
		default:
			return nil, fmt.Errorf("value %q has unsupported kind %d", value.ID, value.Kind)
		}
	}
	if len(function.Values) < len(function.Signature.Params) {
		return nil, fmt.Errorf("function has fewer values than signature parameters")
	}
	// The supported signature has at most one parameter. Bind that sole
	// parameter only when it is the corresponding first value; never infer
	// ordered bindings for multiple same-type parameters from value-slice order.
	for index := range function.Signature.Params {
		value := function.Values[index]
		if value.Kind != ir.ValueParameter {
			return nil, fmt.Errorf("signature parameter %d is not a parameter value", index)
		}
		parameters[value] = index
	}
	for _, value := range function.Values {
		if value.Kind == ir.ValueParameter {
			if _, bound := parameters[value]; !bound {
				return nil, fmt.Errorf("function has a parameter beyond its signature")
			}
		}
	}
	if len(parameters) != len(function.Signature.Params) {
		return nil, fmt.Errorf("function parameters do not match its signature")
	}

	names := make(map[*ir.Value]string, len(parameters)+len(entry.Instructions))
	defined := make(map[*ir.Value]struct{}, len(parameters)+len(constants))
	for value, index := range parameters {
		names[value] = fmt.Sprintf("arg%d", index)
		defined[value] = struct{}{}
	}
	for value := range constants {
		defined[value] = struct{}{}
	}
	produced := make(map[*ir.Value]struct{})
	instructionResultCount := 0
	for _, value := range function.Values {
		if value.Kind == ir.ValueInstruction {
			instructionResultCount++
		}
	}

	var body strings.Builder
	var final string
	for index, instruction := range entry.Instructions {
		switch instruction.Op {
		case ir.OpAnd, ir.OpOr:
			if len(instruction.Operands) != 2 {
				return nil, fmt.Errorf("Boolean %s requires exactly two operands", instruction.Op)
			}
		case ir.OpNot:
			if len(instruction.Operands) != 1 {
				return nil, fmt.Errorf("Boolean not requires exactly one operand")
			}
		case ir.OpReturn:
			if index != len(entry.Instructions)-1 || instruction.Result != nil || len(instruction.Operands) != 1 {
				return nil, fmt.Errorf("return must be the final instruction with exactly one operand and no result")
			}
		default:
			return nil, fmt.Errorf("operation %q is unsupported; only Bool and/or/not and return are supported", instruction.Op)
		}
		for _, operand := range instruction.Operands {
			if _, ok := defined[operand]; !ok {
				return nil, fmt.Errorf("operand %q is not defined before instruction %d", operand.ID, index)
			}
		}
		if instruction.Op == ir.OpReturn {
			final = leanOperand(instruction.Operands[0], names, constants)
			continue
		}
		result := instruction.Result
		if result == nil || result.Kind != ir.ValueInstruction || result.Type != ir.TypeBool {
			return nil, fmt.Errorf("Boolean instruction %d must produce one registered Bool result", index)
		}
		if _, ok := registered[result]; !ok {
			return nil, fmt.Errorf("instruction result %q is absent from function values", result.ID)
		}
		if _, duplicate := produced[result]; duplicate {
			return nil, fmt.Errorf("instruction result %q has multiple producers", result.ID)
		}
		name := fmt.Sprintf("v%d", index)
		names[result] = name
		produced[result] = struct{}{}
		defined[result] = struct{}{}
		switch instruction.Op {
		case ir.OpAnd:
			fmt.Fprintf(&body, "  let %s := (%s && %s)\n", name,
				leanOperand(instruction.Operands[0], names, constants), leanOperand(instruction.Operands[1], names, constants))
		case ir.OpOr:
			fmt.Fprintf(&body, "  let %s := (%s || %s)\n", name,
				leanOperand(instruction.Operands[0], names, constants), leanOperand(instruction.Operands[1], names, constants))
		case ir.OpNot:
			fmt.Fprintf(&body, "  let %s := (!%s)\n", name, leanOperand(instruction.Operands[0], names, constants))
		}
	}
	if len(produced) != instructionResultCount {
		return nil, fmt.Errorf("function values contain an instruction result without a producer in the entry block")
	}
	if final == "" {
		return nil, fmt.Errorf("function has no return instruction")
	}

	var output strings.Builder
	fmt.Fprintf(&output, "def %s", declaration)
	for index := range function.Signature.Params {
		fmt.Fprintf(&output, " (arg%d : Bool)", index)
	}
	output.WriteString(" : Bool :=\n")
	output.WriteString(body.String())
	output.WriteString("  ")
	output.WriteString(final)
	output.WriteByte('\n')
	return []byte(output.String()), nil
}

// ExportFunction preserves the original internal entry point while Export
// makes the deliberately narrow contract explicit.
func ExportFunction(function *ir.Function, declaration string) ([]byte, error) {
	return Export(function, declaration)
}

// ExportSigned64Geq is the fixed RestartCapReached exporter. It renders only
// the approved comparison shape with the pinned constant 3. App-owned bindings
// must use ExportSigned64GeqConstant with their authenticated constant.
func ExportSigned64Geq(function *ir.Function, declaration string) ([]byte, error) {
	const restartCapConstant int64 = 3
	return exportSigned64Geq(function, declaration, restartCapConstant, true)
}

// ExportSigned64GeqConstant renders the same single approved signed-int64 >=
// and Return shape with any exact int64 constant supplied by authenticated app
// metadata.
// A mismatch is rejected rather than silently exporting a different comparison.
func ExportSigned64GeqConstant(function *ir.Function, declaration string, constant int64) ([]byte, error) {
	return exportSigned64Geq(function, declaration, constant, false)
}

func exportSigned64Geq(function *ir.Function, declaration string, requiredConstant int64, fixedRestartCap bool) ([]byte, error) {
	if function == nil {
		return nil, fmt.Errorf("cannot export a nil function")
	}
	if err := ir.ValidateFunction(function); err != nil {
		return nil, fmt.Errorf("invalid function IR: %w", err)
	}
	if err := validateSigned64LeanDeclaration(declaration); err != nil {
		return nil, err
	}
	if len(function.Blocks) != 1 || function.Entry == nil || function.Entry != function.Blocks[0] {
		return nil, fmt.Errorf("exactly one entry block is required")
	}
	entry := function.Entry
	if len(entry.Successors) != 0 {
		return nil, fmt.Errorf("control-flow successors are unsupported")
	}
	if len(function.Signature.Params) != 1 || function.Signature.Params[0] != ir.TypeInt {
		return nil, fmt.Errorf("exactly one TypeInt parameter is required")
	}
	if len(function.Signature.Results) != 1 || function.Signature.Results[0] != ir.TypeBool {
		return nil, fmt.Errorf("exactly one TypeBool result is required")
	}
	if len(function.Values) != 3 {
		return nil, fmt.Errorf("exactly three values are required: parameter, constant, and instruction result")
	}
	if len(entry.Instructions) != 2 {
		return nil, fmt.Errorf("exactly two instructions are required: Geq and return")
	}

	var parameter, constant, result *ir.Value
	parameterCount, constantCount, resultCount := 0, 0, 0
	for _, value := range function.Values {
		switch value.Kind {
		case ir.ValueParameter:
			parameterCount++
			parameter = value
			if value.Type != ir.TypeInt {
				return nil, fmt.Errorf("parameter value %q is not TypeInt", value.ID)
			}
		case ir.ValueConstant:
			constantCount++
			constant = value
			if value.Type != ir.TypeInt || value.Constant == nil || value.Constant.Type != ir.TypeInt {
				return nil, fmt.Errorf("constant value %q is not a valid TypeInt constant", value.ID)
			}
			if value.Constant.Int != requiredConstant {
				if fixedRestartCap {
					return nil, fmt.Errorf("constant value %q is not exactly 3", value.ID)
				}
				return nil, fmt.Errorf("constant value %q is %d, want authenticated constant %d", value.ID, value.Constant.Int, requiredConstant)
			}
		case ir.ValueInstruction:
			resultCount++
			result = value
			if value.Type != ir.TypeBool {
				return nil, fmt.Errorf("instruction result value %q is not TypeBool", value.ID)
			}
		case ir.ValuePhi:
			return nil, fmt.Errorf("phi values are unsupported")
		default:
			return nil, fmt.Errorf("value %q has unsupported kind %s", value.ID, value.Kind)
		}
	}
	if parameterCount != 1 || constantCount != 1 || resultCount != 1 {
		return nil, fmt.Errorf("function values must contain exactly one parameter, constant, and instruction result")
	}
	for _, instruction := range entry.Instructions {
		if instruction.Op == ir.OpPhi || instruction.Phi != nil {
			return nil, fmt.Errorf("phi instructions are unsupported")
		}
	}

	geq := entry.Instructions[0]
	ret := entry.Instructions[1]
	if ret.Op != ir.OpReturn || ret.Result != nil || len(ret.Operands) != 1 || ret.Operands[0] != result {
		return nil, fmt.Errorf("final instruction must return the Geq result with no result value")
	}
	if geq.Op != ir.OpGeq || geq.Result != result || len(geq.Operands) != 2 {
		return nil, fmt.Errorf("first instruction must be Geq producing the registered Bool result")
	}
	if geq.Operands[0] != parameter || geq.Operands[1] != constant {
		if fixedRestartCap {
			return nil, fmt.Errorf("Geq operands must be the parameter followed by the constant 3")
		}
		return nil, fmt.Errorf("Geq operands must be the parameter followed by the registered constant")
	}

	// A Lean comparison is a Prop. Make the decision explicitly so the
	// definition has the IR's Bool result type. Formatting an int64 keeps every
	// signed 64-bit constant exact, including the minimum value.
	output := fmt.Sprintf("def %s (arg0 : Int) : Bool :=\n  if arg0 >= (%d : Int) then true else false\n", declaration, constant.Constant.Int)
	return []byte(output), nil
}

func leanOperand(value *ir.Value, names map[*ir.Value]string, constants map[*ir.Value]bool) string {
	if constant, ok := constants[value]; ok {
		if constant {
			return "true"
		}
		return "false"
	}
	return names[value]
}

// validateSigned64LeanDeclaration applies a deliberately conservative ASCII
// grammar to every dot-separated component. Each component starts with an
// ASCII uppercase letter and continues with ASCII letters, digits, underscores,
// or apostrophes. Export continues to use validateLeanDeclaration unchanged.
func validateSigned64LeanDeclaration(declaration string) error {
	if declaration == "" {
		return fmt.Errorf("Lean declaration name is empty")
	}
	for _, component := range strings.Split(declaration, ".") {
		if component == "" {
			return fmt.Errorf("Lean declaration name has an empty component")
		}
		for index := 0; index < len(component); index++ {
			char := component[index]
			if index == 0 {
				if char < 'A' || char > 'Z' {
					return fmt.Errorf("Lean declaration component %q must start with an ASCII uppercase letter", component)
				}
				continue
			}
			if !((char >= 'A' && char <= 'Z') || (char >= 'a' && char <= 'z') ||
				(char >= '0' && char <= '9') || char == '_' || char == '\'') {
				return fmt.Errorf("Lean declaration component %q contains unsupported character %q", component, char)
			}
		}
	}
	return nil
}

func validateLeanDeclaration(declaration string) error {
	if declaration == "" {
		return fmt.Errorf("Lean declaration name is empty")
	}
	for index, r := range declaration {
		if index == 0 && !unicode.IsLetter(r) && r != '_' {
			return fmt.Errorf("Lean declaration name must start with a letter or underscore")
		}
		if !unicode.IsLetter(r) && !unicode.IsDigit(r) && r != '_' && r != '\'' && r != '.' {
			return fmt.Errorf("Lean declaration name contains unsupported character %q", r)
		}
	}
	if strings.HasPrefix(declaration, ".") || strings.HasSuffix(declaration, ".") || strings.Contains(declaration, "..") {
		return fmt.Errorf("Lean declaration name has an empty component")
	}
	return nil
}
