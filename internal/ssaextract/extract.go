// Package ssaextract extracts the supported Go SSA subset into the source-
// identified GoTT intermediate representation.
package ssaextract

import (
	"fmt"
	"go/constant"
	"go/token"
	"go/types"

	"github.com/DustinEwan/GoTT/internal/ir"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// ExtractFunction builds SSA for pkg and extracts the package-level function
// whose declared name is exactly functionName. The package must have been
// loaded with syntax and type information, for example with
// packages.LoadSyntax. Package and dependency errors are rejected.
//
// The supported value types are Go bool and int (including defined types with
// those underlying types), and empty structs, which are represented as IR
// Unit. No-result functions have an empty IR result list; they are not
// implicitly given a Unit result. IDs are assigned by the extractor and do not
// depend on SSA value or block names.
//
// Branch successors retain the x/tools SSA order: the true destination is
// first and the false destination is second. Phi inputs retain the order of
// the containing block's SSA predecessors.
func ExtractFunction(pkg *packages.Package, functionName string) (result *ir.Function, err error) {
	// The SSA builder uses panics for some malformed-input invariants. Turn
	// those into extraction errors rather than allowing a partially built IR
	// value to escape.
	defer func() {
		if recovered := recover(); recovered != nil {
			result = nil
			err = fmt.Errorf("ssaextract: SSA construction or extraction panicked: %v", recovered)
		}
	}()

	if pkg == nil {
		return nil, fmt.Errorf("ssaextract: nil package")
	}
	if functionName == "" {
		return nil, fmt.Errorf("ssaextract: empty function name")
	}
	if err := checkPackageErrors(pkg, make(map[*packages.Package]bool)); err != nil {
		return nil, fmt.Errorf("ssaextract: %w", err)
	}
	if pkg.Types == nil || pkg.Fset == nil || pkg.TypesInfo == nil || len(pkg.Syntax) == 0 {
		return nil, fmt.Errorf("ssaextract: package %q lacks syntax or type information", pkg.PkgPath)
	}

	program, ssaPackages := ssautil.Packages(
		[]*packages.Package{pkg},
		ssa.SanityCheckFunctions|ssa.BuildSerially,
	)
	if program == nil || len(ssaPackages) != 1 || ssaPackages[0] == nil {
		return nil, fmt.Errorf("ssaextract: could not construct SSA for package %q", pkg.PkgPath)
	}
	ssaPackage := ssaPackages[0]
	ssaFunction := ssaPackage.Func(functionName)
	if ssaFunction == nil {
		return nil, fmt.Errorf("ssaextract: function %q not found in package %q", functionName, pkg.PkgPath)
	}
	if ssaFunction.Name() != functionName || ssaFunction.Pkg != ssaPackage {
		return nil, fmt.Errorf("ssaextract: function %q has inconsistent SSA identity", functionName)
	}
	declared := pkg.Types.Scope().Lookup(functionName)
	if declared == nil || declared != ssaFunction.Object() {
		return nil, fmt.Errorf("ssaextract: function %q does not match its declared Go object", functionName)
	}
	if ssaFunction.Synthetic != "" || ssaFunction.Object() == nil {
		return nil, fmt.Errorf("ssaextract: function %q is synthetic or has no source declaration", functionName)
	}
	if ssaFunction.Signature == nil || ssaFunction.Signature.Recv() != nil {
		return nil, fmt.Errorf("ssaextract: function %q is not a package-level function with a signature", functionName)
	}
	if ssaFunction.Signature.Variadic() || ssaFunction.Signature.TypeParams() != nil || ssaFunction.TypeParams() != nil || ssaFunction.TypeArgs() != nil {
		return nil, fmt.Errorf("ssaextract: function %q uses unsupported variadic or generic signature", functionName)
	}

	program.Build()
	if ssaFunction.Blocks == nil {
		return nil, fmt.Errorf("ssaextract: function %q has no SSA body", functionName)
	}
	if len(ssaFunction.Blocks) == 0 || ssaFunction.Blocks[0] == nil {
		return nil, fmt.Errorf("ssaextract: function %q has no SSA entry block", functionName)
	}
	if ssaFunction.Recover != nil {
		return nil, fmt.Errorf("ssaextract: function %q uses unsupported recover control flow", functionName)
	}
	if len(ssaFunction.FreeVars) != 0 {
		return nil, fmt.Errorf("ssaextract: function %q has unsupported free variables", functionName)
	}

	packagePath := pkg.PkgPath
	if packagePath == "" && ssaFunction.Pkg.Pkg != nil {
		packagePath = ssaFunction.Pkg.Pkg.Path()
	}
	if packagePath == "" {
		return nil, fmt.Errorf("ssaextract: function %q has an empty package path", functionName)
	}
	if ssaFunction.Pkg.Pkg != nil && ssaFunction.Pkg.Pkg.Path() != packagePath {
		return nil, fmt.Errorf("ssaextract: package path mismatch for function %q", functionName)
	}

	declaration := sourcePosition(pkg.Fset, ssaFunction.Pos())
	if declaration.File == "" || declaration.Line == 0 {
		return nil, fmt.Errorf("ssaextract: function %q has no usable declaration position", functionName)
	}
	source, err := ir.HashFile(declaration.File)
	if err != nil {
		return nil, fmt.Errorf("ssaextract: hash declaration source: %w", err)
	}

	out := &ir.Function{
		ID:          packagePath + "." + functionName,
		PackagePath: packagePath,
		Name:        functionName,
		Source:      source,
		Position:    declaration,
	}
	extractor := &extractor{
		ssaFunction: ssaFunction,
		fset:        pkg.Fset,
		function:    out,
		values:      make(map[ssa.Value]*ir.Value),
		blocks:      make(map[*ssa.BasicBlock]*ir.Block),
	}
	if err := extractor.extract(); err != nil {
		return nil, fmt.Errorf("ssaextract: function %q: %w", functionName, err)
	}
	if err := ir.ValidateFunction(out); err != nil {
		return nil, fmt.Errorf("ssaextract: invalid extracted function %q: %w", functionName, err)
	}
	return out, nil
}

// LoadAndExtract loads pattern with syntax and type information and extracts
// functionName from the single matching package. A pattern matching zero or
// multiple packages is rejected rather than choosing an arbitrary package.
func LoadAndExtract(pattern, functionName string) (*ir.Function, error) {
	loaded, err := packages.Load(&packages.Config{Mode: packages.LoadSyntax}, pattern)
	if err != nil {
		return nil, fmt.Errorf("ssaextract: load package pattern %q: %w", pattern, err)
	}
	if len(loaded) != 1 {
		return nil, fmt.Errorf("ssaextract: pattern %q matched %d packages; want exactly one", pattern, len(loaded))
	}
	return ExtractFunction(loaded[0], functionName)
}

type extractor struct {
	ssaFunction *ssa.Function
	fset        *token.FileSet
	function    *ir.Function
	values      map[ssa.Value]*ir.Value
	blocks      map[*ssa.BasicBlock]*ir.Block
}

func (e *extractor) extract() error {
	if err := e.extractSignature(); err != nil {
		return err
	}
	if err := e.registerBlocks(); err != nil {
		return err
	}
	if err := e.registerInstructionValues(); err != nil {
		return err
	}
	if err := e.validateCFG(); err != nil {
		return err
	}
	if err := e.extractBlocks(); err != nil {
		return err
	}
	return nil
}

func (e *extractor) extractSignature() error {
	signature := e.ssaFunction.Signature
	if signature.Params().Len() != len(e.ssaFunction.Params) {
		return fmt.Errorf("SSA parameter count %d does not match signature count %d", len(e.ssaFunction.Params), signature.Params().Len())
	}

	e.function.Signature.Params = make([]ir.Type, signature.Params().Len())
	for i := 0; i < signature.Params().Len(); i++ {
		parameter := e.ssaFunction.Params[i]
		if parameter == nil {
			return fmt.Errorf("SSA parameter %d is nil", i)
		}
		parameterType := signature.Params().At(i).Type()
		if !types.Identical(parameterType, parameter.Type()) {
			return fmt.Errorf("SSA parameter %d type differs from signature", i)
		}
		converted, err := convertType(parameterType)
		if err != nil {
			return fmt.Errorf("parameter %d: %w", i, err)
		}
		e.function.Signature.Params[i] = converted
		if _, err := e.addValue(parameter, converted, ir.ValueParameter, nil); err != nil {
			return err
		}
	}

	e.function.Signature.Results = make([]ir.Type, signature.Results().Len())
	for i := 0; i < signature.Results().Len(); i++ {
		converted, err := convertType(signature.Results().At(i).Type())
		if err != nil {
			return fmt.Errorf("result %d: %w", i, err)
		}
		e.function.Signature.Results[i] = converted
	}
	return nil
}

func (e *extractor) registerBlocks() error {
	for i, block := range e.ssaFunction.Blocks {
		if block == nil {
			return fmt.Errorf("SSA block %d is nil", i)
		}
		if block.Parent() != e.ssaFunction || block.Index != i {
			return fmt.Errorf("SSA block %d has inconsistent parent or index", i)
		}
		if _, exists := e.blocks[block]; exists {
			return fmt.Errorf("SSA block %d occurs more than once", i)
		}
		converted := &ir.Block{ID: ir.BlockID(fmt.Sprintf("b%d", i))}
		e.blocks[block] = converted
		e.function.Blocks = append(e.function.Blocks, converted)
	}
	e.function.Entry = e.blocks[e.ssaFunction.Blocks[0]]
	if e.function.Entry == nil {
		return fmt.Errorf("SSA entry block is not registered")
	}
	return nil
}

func (e *extractor) registerInstructionValues() error {
	for blockIndex, block := range e.ssaFunction.Blocks {
		for instructionIndex, instruction := range block.Instrs {
			if instruction == nil {
				return fmt.Errorf("block %d instruction %d is nil", blockIndex, instructionIndex)
			}
			if instruction.Parent() != e.ssaFunction || instruction.Block() != block {
				return fmt.Errorf("block %d instruction %d has inconsistent parent or block", blockIndex, instructionIndex)
			}
			value, ok := instruction.(ssa.Value)
			if !ok {
				continue
			}
			if _, isInstruction := value.(ssa.Instruction); !isInstruction {
				return fmt.Errorf("block %d instruction %d is an unsupported non-instruction value %T", blockIndex, instructionIndex, value)
			}
			converted, err := convertType(value.Type())
			if err != nil {
				return fmt.Errorf("block %d instruction %d result: %w", blockIndex, instructionIndex, err)
			}
			kind := ir.ValueInstruction
			if _, ok := value.(*ssa.Phi); ok {
				kind = ir.ValuePhi
			}
			if _, err := e.addValue(value, converted, kind, nil); err != nil {
				return fmt.Errorf("block %d instruction %d: %w", blockIndex, instructionIndex, err)
			}
		}
	}
	return nil
}

func (e *extractor) validateCFG() error {
	for blockIndex, block := range e.ssaFunction.Blocks {
		if len(block.Instrs) == 0 {
			return fmt.Errorf("SSA block %d is empty", blockIndex)
		}
		seenNonPhi := false
		for instructionIndex, instruction := range block.Instrs {
			_, isPhi := instruction.(*ssa.Phi)
			if isPhi && seenNonPhi {
				return fmt.Errorf("block %d has a phi after a non-phi instruction", blockIndex)
			}
			if !isPhi {
				seenNonPhi = true
			}
			if instructionIndex < len(block.Instrs)-1 {
				switch instruction.(type) {
				case *ssa.If, *ssa.Jump, *ssa.Return:
					return fmt.Errorf("block %d has control transfer before its final instruction", blockIndex)
				}
			}
		}

		last := block.Instrs[len(block.Instrs)-1]
		switch last := last.(type) {
		case *ssa.If:
			if len(block.Succs) != 2 {
				return fmt.Errorf("block %d if has %d successors; want 2", blockIndex, len(block.Succs))
			}
		case *ssa.Jump:
			if len(block.Succs) != 1 {
				return fmt.Errorf("block %d jump has %d successors; want 1", blockIndex, len(block.Succs))
			}
		case *ssa.Return:
			if len(block.Succs) != 0 {
				return fmt.Errorf("block %d return has successors", blockIndex)
			}
		default:
			return fmt.Errorf("block %d has unsupported or missing terminator %T", blockIndex, last)
		}
	}

	for _, block := range e.ssaFunction.Blocks {
		converted := e.blocks[block]
		for _, successor := range block.Succs {
			if successor == nil {
				return fmt.Errorf("block %q has a nil successor", converted.ID)
			}
			successorIR, ok := e.blocks[successor]
			if !ok {
				return fmt.Errorf("block %q has a successor outside the function", converted.ID)
			}
			converted.Successors = append(converted.Successors, successorIR)
		}
		for _, predecessor := range block.Preds {
			if predecessor == nil {
				return fmt.Errorf("block %q has a nil predecessor", converted.ID)
			}
			if _, ok := e.blocks[predecessor]; !ok {
				return fmt.Errorf("block %q has a predecessor outside the function", converted.ID)
			}
			if !hasSuccessor(predecessor, block) {
				return fmt.Errorf("block %q predecessor does not list it as a successor", converted.ID)
			}
		}
		for _, successor := range block.Succs {
			if !hasPredecessor(successor, block) {
				return fmt.Errorf("block %q successor does not list it as a predecessor", converted.ID)
			}
		}
	}
	return nil
}

func (e *extractor) extractBlocks() error {
	for _, block := range e.ssaFunction.Blocks {
		convertedBlock := e.blocks[block]
		for _, instruction := range block.Instrs {
			converted, err := e.extractInstruction(block, instruction)
			if err != nil {
				return fmt.Errorf("block %q: %w", convertedBlock.ID, err)
			}
			convertedBlock.Instructions = append(convertedBlock.Instructions, converted)
		}
	}
	return nil
}

func (e *extractor) extractInstruction(block *ssa.BasicBlock, instruction ssa.Instruction) (*ir.Instruction, error) {
	source := sourcePosition(e.fset, instruction.Pos())
	switch instruction := instruction.(type) {
	case *ssa.Phi:
		if len(instruction.Edges) != len(block.Preds) {
			return nil, fmt.Errorf("phi has %d edges for %d predecessors", len(instruction.Edges), len(block.Preds))
		}
		result := e.values[instruction]
		if result == nil || result.Kind != ir.ValuePhi {
			return nil, fmt.Errorf("phi result is not registered as a phi value")
		}
		inputs := make([]ir.PhiInput, 0, len(instruction.Edges))
		for i, edge := range instruction.Edges {
			value, err := e.value(edge)
			if err != nil {
				return nil, fmt.Errorf("phi input %d: %w", i, err)
			}
			if value.Type != result.Type {
				return nil, fmt.Errorf("phi input %d has type %s; result has type %s", i, value.Type, result.Type)
			}
			predecessor := block.Preds[i]
			predecessorIR := e.blocks[predecessor]
			if predecessorIR == nil {
				return nil, fmt.Errorf("phi input %d has an unregistered predecessor", i)
			}
			inputs = append(inputs, ir.PhiInput{Value: value, Block: predecessorIR})
		}
		return &ir.Instruction{
			Op:     ir.OpPhi,
			Result: result,
			Source: source,
			Phi:    &ir.Phi{Result: result, Inputs: inputs},
		}, nil

	case *ssa.BinOp:
		op, err := binaryOperation(instruction.Op)
		if err != nil {
			return nil, err
		}
		left, err := e.value(instruction.X)
		if err != nil {
			return nil, fmt.Errorf("left operand: %w", err)
		}
		right, err := e.value(instruction.Y)
		if err != nil {
			return nil, fmt.Errorf("right operand: %w", err)
		}
		result := e.values[instruction]
		if result == nil {
			return nil, fmt.Errorf("binary operation result is not registered")
		}
		if err := checkBinaryTypes(op, left, right, result); err != nil {
			return nil, err
		}
		return &ir.Instruction{Op: op, Result: result, Operands: []*ir.Value{left, right}, Source: source}, nil

	case *ssa.UnOp:
		if instruction.Op != token.NOT || instruction.CommaOk {
			return nil, fmt.Errorf("unsupported unary SSA operation %s", instruction.Op)
		}
		operand, err := e.value(instruction.X)
		if err != nil {
			return nil, fmt.Errorf("unary operand: %w", err)
		}
		result := e.values[instruction]
		if result == nil || operand.Type != ir.TypeBool || result.Type != ir.TypeBool {
			return nil, fmt.Errorf("Boolean not has inconsistent operand or result types")
		}
		return &ir.Instruction{Op: ir.OpNot, Result: result, Operands: []*ir.Value{operand}, Source: source}, nil

	case *ssa.If:
		condition, err := e.value(instruction.Cond)
		if err != nil {
			return nil, fmt.Errorf("branch condition: %w", err)
		}
		if condition.Type != ir.TypeBool {
			return nil, fmt.Errorf("branch condition has type %s; want Bool", condition.Type)
		}
		return &ir.Instruction{Op: ir.OpBranch, Operands: []*ir.Value{condition}, Source: source}, nil

	case *ssa.Jump:
		return &ir.Instruction{Op: ir.OpJump, Source: source}, nil

	case *ssa.Return:
		if len(instruction.Results) != len(e.function.Signature.Results) {
			return nil, fmt.Errorf("return has %d results; signature has %d", len(instruction.Results), len(e.function.Signature.Results))
		}
		operands := make([]*ir.Value, 0, len(instruction.Results))
		for i, result := range instruction.Results {
			value, err := e.value(result)
			if err != nil {
				return nil, fmt.Errorf("return result %d: %w", i, err)
			}
			if value.Type != e.function.Signature.Results[i] {
				return nil, fmt.Errorf("return result %d has type %s; signature has %s", i, value.Type, e.function.Signature.Results[i])
			}
			operands = append(operands, value)
		}
		return &ir.Instruction{Op: ir.OpReturn, Operands: operands, Source: source}, nil

	default:
		return nil, fmt.Errorf("unsupported SSA instruction %T", instruction)
	}
}

func (e *extractor) value(value ssa.Value) (*ir.Value, error) {
	if value == nil {
		return nil, fmt.Errorf("nil SSA value")
	}
	if converted := e.values[value]; converted != nil {
		return converted, nil
	}
	if constantValue, ok := value.(*ssa.Const); ok {
		convertedType, err := convertType(constantValue.Type())
		if err != nil {
			return nil, err
		}
		payload, err := makeConstant(constantValue, convertedType)
		if err != nil {
			return nil, err
		}
		return e.addValue(constantValue, convertedType, ir.ValueConstant, payload)
	}
	return nil, fmt.Errorf("unsupported or unregistered SSA value %T", value)
}

func (e *extractor) addValue(value ssa.Value, valueType ir.Type, kind ir.ValueKind, payload *ir.Constant) (*ir.Value, error) {
	if value == nil {
		return nil, fmt.Errorf("cannot register a nil SSA value")
	}
	if _, exists := e.values[value]; exists {
		return nil, fmt.Errorf("SSA value %T is registered more than once", value)
	}
	converted := &ir.Value{
		ID:       ir.ValueID(fmt.Sprintf("v%d", len(e.function.Values))),
		Type:     valueType,
		Kind:     kind,
		Source:   sourcePosition(e.fset, value.Pos()),
		Constant: payload,
	}
	e.values[value] = converted
	e.function.Values = append(e.function.Values, converted)
	return converted, nil
}

func convertType(goType types.Type) (ir.Type, error) {
	if goType == nil {
		return ir.TypeInvalid, fmt.Errorf("nil Go type")
	}
	switch underlying := goType.Underlying().(type) {
	case *types.Basic:
		switch underlying.Kind() {
		case types.Bool, types.UntypedBool:
			return ir.TypeBool, nil
		case types.Int, types.UntypedInt:
			return ir.TypeInt, nil
		}
	case *types.Struct:
		if underlying.NumFields() == 0 {
			return ir.TypeUnit, nil
		}
	}
	return ir.TypeInvalid, fmt.Errorf("unsupported Go type %s", goType)
}

func makeConstant(value *ssa.Const, valueType ir.Type) (*ir.Constant, error) {
	if value == nil {
		return nil, fmt.Errorf("nil SSA constant")
	}
	payload := &ir.Constant{Type: valueType}
	if value.Value == nil {
		// A nil constant payload in x/tools SSA denotes the zero value of
		// the constant's type. For the supported types these are false, zero,
		// and the sole empty-struct value respectively.
		return payload, nil
	}
	switch valueType {
	case ir.TypeBool:
		if value.Value.Kind() != constant.Bool {
			return nil, fmt.Errorf("Boolean constant has go/constant kind %s", value.Value.Kind())
		}
		payload.Bool = constant.BoolVal(value.Value)
	case ir.TypeInt:
		if value.Value.Kind() != constant.Int {
			return nil, fmt.Errorf("integer constant has go/constant kind %s", value.Value.Kind())
		}
		integer, exact := constant.Int64Val(value.Value)
		if !exact {
			return nil, fmt.Errorf("integer constant %s is not an exact int64", value.Value.ExactString())
		}
		payload.Int = integer
	case ir.TypeUnit:
		return nil, fmt.Errorf("empty-struct constant has a non-nil go/constant payload")
	default:
		return nil, fmt.Errorf("unsupported constant type %s", valueType)
	}
	return payload, nil
}

func binaryOperation(operation token.Token) (ir.Op, error) {
	switch operation {
	case token.ADD:
		return ir.OpAdd, nil
	case token.SUB:
		return ir.OpSub, nil
	case token.MUL:
		return ir.OpMul, nil
	case token.QUO:
		return ir.OpQuo, nil
	case token.REM:
		return ir.OpRem, nil
	case token.AND:
		return ir.OpAnd, nil
	case token.OR:
		return ir.OpOr, nil
	case token.XOR:
		return ir.OpXor, nil
	case token.EQL:
		return ir.OpEq, nil
	case token.NEQ:
		return ir.OpNe, nil
	case token.LSS:
		return ir.OpLss, nil
	case token.LEQ:
		return ir.OpLeq, nil
	case token.GTR:
		return ir.OpGtr, nil
	case token.GEQ:
		return ir.OpGeq, nil
	default:
		return ir.OpInvalid, fmt.Errorf("unsupported SSA binary operation %s", operation)
	}
}

func checkBinaryTypes(operation ir.Op, left, right, result *ir.Value) error {
	switch operation {
	case ir.OpAdd, ir.OpSub, ir.OpMul, ir.OpQuo, ir.OpRem:
		if left.Type != ir.TypeInt || right.Type != ir.TypeInt || result.Type != ir.TypeInt {
			return fmt.Errorf("%s requires integer operands and result", operation)
		}
	case ir.OpEq, ir.OpNe:
		if result.Type != ir.TypeBool || left.Type != right.Type {
			return fmt.Errorf("%s requires equal operand types and a Boolean result", operation)
		}
		switch left.Type {
		case ir.TypeBool, ir.TypeInt, ir.TypeUnit:
		default:
			return fmt.Errorf("%s has unsupported operand type %s", operation, left.Type)
		}
	case ir.OpLss, ir.OpLeq, ir.OpGtr, ir.OpGeq:
		if left.Type != ir.TypeInt || right.Type != ir.TypeInt || result.Type != ir.TypeBool {
			return fmt.Errorf("%s requires integer operands and a Boolean result", operation)
		}
	case ir.OpAnd, ir.OpOr, ir.OpXor:
		if left.Type != ir.TypeBool || right.Type != ir.TypeBool || result.Type != ir.TypeBool {
			return fmt.Errorf("%s requires Boolean operands and result", operation)
		}
	default:
		return fmt.Errorf("unsupported binary operation %q", operation)
	}
	return nil
}

func sourcePosition(fset *token.FileSet, position token.Pos) ir.SourcePos {
	if fset == nil || position == token.NoPos {
		return ir.SourcePos{}
	}
	// Use the unadjusted position so //line directives cannot change the
	// physical file whose contents are hashed.
	physical := fset.PositionFor(position, false)
	return ir.SourcePos{File: physical.Filename, Line: physical.Line, Column: physical.Column}
}

func hasSuccessor(block, successor *ssa.BasicBlock) bool {
	for _, candidate := range block.Succs {
		if candidate == successor {
			return true
		}
	}
	return false
}

func hasPredecessor(block, predecessor *ssa.BasicBlock) bool {
	for _, candidate := range block.Preds {
		if candidate == predecessor {
			return true
		}
	}
	return false
}

func checkPackageErrors(pkg *packages.Package, seen map[*packages.Package]bool) error {
	if pkg == nil {
		return fmt.Errorf("nil package in import graph")
	}
	if seen[pkg] {
		return nil
	}
	seen[pkg] = true
	if len(pkg.Errors) != 0 {
		return fmt.Errorf("package %q: %v", pkg.ID, pkg.Errors[0])
	}
	if len(pkg.TypeErrors) != 0 {
		return fmt.Errorf("package %q: %v", pkg.ID, pkg.TypeErrors[0])
	}
	if pkg.IllTyped {
		return fmt.Errorf("package %q is ill-typed", pkg.ID)
	}
	for _, imported := range pkg.Imports {
		if err := checkPackageErrors(imported, seen); err != nil {
			return err
		}
	}
	return nil
}
