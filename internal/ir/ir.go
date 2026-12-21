// Package ir defines the small, source-identified intermediate representation
// shared by SSA extraction and later refinement passes.
//
// The IR is a structural boundary, not a proof of correctness. In particular,
// a SourceFile SHA-256 hash can help detect stale source, but a hash alone does
// not prove that an extracted function, its translation, or a proof is correct.
package ir

import (
	"crypto/sha256"
	"fmt"
	"os"
)

// Type is the type of an IR value or a function parameter/result.
type Type uint8

const (
	// TypeInvalid is the zero value and must not be used for a typed value.
	TypeInvalid Type = iota
	// TypeBool is a Boolean value.
	TypeBool
	// TypeUnit is the unit value.
	TypeUnit
	// TypeInt is a signed integer value.
	TypeInt
)

// String returns a readable type name.
func (t Type) String() string {
	switch t {
	case TypeInvalid:
		return "invalid"
	case TypeBool:
		return "Bool"
	case TypeUnit:
		return "Unit"
	case TypeInt:
		return "Int"
	default:
		return fmt.Sprintf("Type(%d)", t)
	}
}

// Signature describes a function's parameter and result types. Parameter and
// result order is significant; names are deliberately not part of the IR.
type Signature struct {
	Params  []Type
	Results []Type
}

// SourceFile identifies source text and records its SHA-256 digest. Path is
// preserved exactly as supplied to HashFile; callers should use a consistent
// path representation when comparing SourcePos.File values.
//
// SHA256 is metadata for staleness checks, not a correctness proof.
type SourceFile struct {
	Path   string
	SHA256 [sha256.Size]byte
}

// SourcePos identifies a source location. Line and Column are one-based when
// known; zero means that the position is unknown. File is the source path, not
// a package or function name.
type SourcePos struct {
	File   string
	Line   int
	Column int
}

// ValueID is a function-local identifier for a value. IDs need not follow any
// particular SSA naming convention, but must be unique within a Function.
type ValueID string

// BlockID is a function-local identifier for a basic block. IDs need not follow
// any particular SSA naming convention, but must be unique within a Function.
type BlockID string

// ValueKind describes how a value is produced.
type ValueKind uint8

const (
	// ValueKindInvalid is the zero value and must not be used for a value.
	ValueKindInvalid ValueKind = iota
	// ValueParameter is a function parameter.
	ValueParameter
	// ValueConstant is a constant value with a Constant payload.
	ValueConstant
	// ValueInstruction is the result of a non-phi instruction.
	ValueInstruction
	// ValuePhi is the result of a phi instruction.
	ValuePhi
)

// String returns a readable value-kind name.
func (k ValueKind) String() string {
	switch k {
	case ValueKindInvalid:
		return "invalid"
	case ValueParameter:
		return "parameter"
	case ValueConstant:
		return "constant"
	case ValueInstruction:
		return "instruction"
	case ValuePhi:
		return "phi"
	default:
		return fmt.Sprintf("ValueKind(%d)", k)
	}
}

// Constant is the payload of a ValueConstant. Type must match the containing
// Value's Type. Bool is meaningful for TypeBool, Int for TypeInt, and TypeUnit
// has no payload; fields not selected by Type are ignored.
type Constant struct {
	Type Type
	Bool bool
	Int  int64
}

// Value is a typed SSA value. ID is function-local and Source preserves the
// value's source position when one is available. Constant is required only for
// ValueConstant and must be nil for other value kinds.
type Value struct {
	ID       ValueID
	Type     Type
	Kind     ValueKind
	Source   SourcePos
	Constant *Constant
}

// Op identifies an instruction operation. It is a string-based enum so an
// extractor can retain a stable operation identifier without importing x/tools.
// ValidateFunction checks only that Op is non-empty; translation/refinement
// code must reject operations it does not support.
type Op string

const (
	// OpInvalid is the zero value and is not a valid instruction operation.
	OpInvalid Op = ""
	// OpAdd is integer addition.
	OpAdd Op = "add"
	// OpSub is integer subtraction.
	OpSub Op = "sub"
	// OpMul is integer multiplication.
	OpMul Op = "mul"
	// OpQuo is integer division.
	OpQuo Op = "quo"
	// OpRem is integer remainder.
	OpRem Op = "rem"
	// OpAnd is Boolean conjunction.
	OpAnd Op = "and"
	// OpOr is Boolean disjunction.
	OpOr Op = "or"
	// OpXor is Boolean exclusive disjunction.
	OpXor Op = "xor"
	// OpNot is Boolean negation.
	OpNot Op = "not"
	// OpEq is equality.
	OpEq Op = "eq"
	// OpNe is inequality.
	OpNe Op = "ne"
	// OpLss is the less-than comparison.
	OpLss Op = "lss"
	// OpLeq is the less-than-or-equal comparison.
	OpLeq Op = "leq"
	// OpGtr is the greater-than comparison.
	OpGtr Op = "gtr"
	// OpGeq is the greater-than-or-equal comparison.
	OpGeq Op = "geq"
	// OpJump is an unconditional control-flow edge.
	OpJump Op = "jump"
	// OpBranch is a conditional control-flow edge; its first operand is the
	// condition and its successors are the true and false destinations,
	// respectively. The true destination is first and the false is second.
	OpBranch Op = "branch"
	// OpReturn returns the instruction's operands as function results.
	OpReturn Op = "return"
	// OpPhi is a phi instruction and requires a non-nil Instruction.Phi.
	OpPhi Op = "phi"
)

// PhiInput associates an incoming value with the predecessor block through
// which that value enters a phi instruction.
type PhiInput struct {
	Value *Value
	Block *Block
}

// Phi describes the result and incoming edges of a phi instruction. Inputs are
// unordered for validation purposes; each input must name a registered value
// and a block with an edge to the phi's containing block.
type Phi struct {
	Result *Value
	Inputs []PhiInput
}

// Instruction is one IR instruction. Result may be nil for instructions that
// do not produce a value. Operands are registered values, and Source preserves
// the instruction's source position. Phi is non-nil exactly for OpPhi.
type Instruction struct {
	Op       Op
	Result   *Value
	Operands []*Value
	Source   SourcePos
	Phi      *Phi
}

// Block is a basic block. Instructions and Successors are slices of graph
// edges/nodes; their order is not used by validation. Duplicate successor
// edges are permitted because they can represent distinct CFG edges.
type Block struct {
	ID           BlockID
	Instructions []*Instruction
	Successors   []*Block
}

// Function is a source-identified function and its complete local value/CFG
// graph. ID is a stable extractor-assigned identity, while PackagePath and Name
// preserve the Go function identity. Source and Position identify the function
// declaration. Entry explicitly identifies the entry block, so Blocks need not
// be ordered with the entry first.
type Function struct {
	ID          string
	PackagePath string
	Name        string
	Signature   Signature
	Source      SourceFile
	Position    SourcePos
	Entry       *Block
	Blocks      []*Block
	Values      []*Value
}

// HashFile reads path and returns its SourceFile identity and SHA-256 digest.
// The digest supports staleness checks only; it does not establish that the
// file, its extraction, or any later proof is correct.
func HashFile(path string) (SourceFile, error) {
	contents, err := os.ReadFile(path)
	if err != nil {
		return SourceFile{}, fmt.Errorf("ir: hash source %q: %w", path, err)
	}
	return SourceFile{Path: path, SHA256: sha256.Sum256(contents)}, nil
}

// ValidateFunction checks structural integrity of fn: identifiers are present
// and unique, all blocks/values/instructions referenced by the graph are
// registered, successors stay within the function, and phi inputs refer to
// registered values and actual predecessor blocks. It does not require SSA
// names, instruction order, block order, or a particular phi-input order.
//
// Validation is deliberately structural. It does not re-read or re-hash source
// files, check operation-specific typing, or prove SSA/TT correspondence. Such
// checks belong to extraction, translation, and refinement respectively.
func ValidateFunction(fn *Function) error {
	if fn == nil {
		return fmt.Errorf("ir: nil function")
	}
	if len(fn.Blocks) == 0 {
		return fmt.Errorf("ir: function %q has no blocks", fn.ID)
	}

	valueSet := make(map[*Value]struct{}, len(fn.Values))
	valueIDs := make(map[ValueID]struct{}, len(fn.Values))
	for i, value := range fn.Values {
		if value == nil {
			return fmt.Errorf("ir: function %q value %d is nil", fn.ID, i)
		}
		if value.ID == "" {
			return fmt.Errorf("ir: function %q value %d has an empty ID", fn.ID, i)
		}
		if _, exists := valueIDs[value.ID]; exists {
			return fmt.Errorf("ir: function %q has duplicate value ID %q", fn.ID, value.ID)
		}
		if _, exists := valueSet[value]; exists {
			return fmt.Errorf("ir: function %q contains value %q more than once", fn.ID, value.ID)
		}
		if err := validateValue(value); err != nil {
			return fmt.Errorf("ir: function %q value %q: %w", fn.ID, value.ID, err)
		}
		valueSet[value] = struct{}{}
		valueIDs[value.ID] = struct{}{}
	}

	blockSet := make(map[*Block]struct{}, len(fn.Blocks))
	blockIDs := make(map[BlockID]struct{}, len(fn.Blocks))
	for i, block := range fn.Blocks {
		if block == nil {
			return fmt.Errorf("ir: function %q block %d is nil", fn.ID, i)
		}
		if block.ID == "" {
			return fmt.Errorf("ir: function %q block %d has an empty ID", fn.ID, i)
		}
		if _, exists := blockIDs[block.ID]; exists {
			return fmt.Errorf("ir: function %q has duplicate block ID %q", fn.ID, block.ID)
		}
		if _, exists := blockSet[block]; exists {
			return fmt.Errorf("ir: function %q contains block %q more than once", fn.ID, block.ID)
		}
		blockSet[block] = struct{}{}
		blockIDs[block.ID] = struct{}{}
	}

	if fn.Entry == nil {
		return fmt.Errorf("ir: function %q has no entry block", fn.ID)
	}
	if _, ok := blockSet[fn.Entry]; !ok {
		return fmt.Errorf("ir: function %q entry block %q is outside the function", fn.ID, fn.Entry.ID)
	}

	// Build predecessor sets while checking every successor reference. A set,
	// rather than a count, intentionally permits duplicate CFG edges.
	predecessors := make(map[*Block]map[*Block]struct{}, len(fn.Blocks))
	for _, block := range fn.Blocks {
		for i, successor := range block.Successors {
			if successor == nil {
				return fmt.Errorf("ir: block %q successor %d is nil", block.ID, i)
			}
			if _, ok := blockSet[successor]; !ok {
				return fmt.Errorf("ir: block %q successor %d refers to block %q outside the function", block.ID, i, successor.ID)
			}
			if predecessors[successor] == nil {
				predecessors[successor] = make(map[*Block]struct{})
			}
			predecessors[successor][block] = struct{}{}
		}
	}

	for _, block := range fn.Blocks {
		for i, instruction := range block.Instructions {
			if instruction == nil {
				return fmt.Errorf("ir: block %q instruction %d is nil", block.ID, i)
			}
			if instruction.Op == OpInvalid {
				return fmt.Errorf("ir: block %q instruction %d has an invalid operation", block.ID, i)
			}
			if (instruction.Op == OpPhi) != (instruction.Phi != nil) {
				return fmt.Errorf("ir: block %q instruction %d has inconsistent phi operation/payload", block.ID, i)
			}
			if instruction.Result != nil {
				if _, ok := valueSet[instruction.Result]; !ok {
					return fmt.Errorf("ir: block %q instruction %d result %q is outside the function", block.ID, i, instruction.Result.ID)
				}
			}
			for j, operand := range instruction.Operands {
				if operand == nil {
					return fmt.Errorf("ir: block %q instruction %d operand %d is nil", block.ID, i, j)
				}
				if _, ok := valueSet[operand]; !ok {
					return fmt.Errorf("ir: block %q instruction %d operand %d value %q is outside the function", block.ID, i, j, operand.ID)
				}
			}

			if instruction.Phi == nil {
				continue
			}
			phi := instruction.Phi
			if phi.Result == nil {
				return fmt.Errorf("ir: block %q instruction %d phi has no result", block.ID, i)
			}
			if _, ok := valueSet[phi.Result]; !ok {
				return fmt.Errorf("ir: block %q instruction %d phi result %q is outside the function", block.ID, i, phi.Result.ID)
			}
			if instruction.Result != phi.Result {
				return fmt.Errorf("ir: block %q instruction %d phi result differs from instruction result", block.ID, i)
			}
			for j, input := range phi.Inputs {
				if input.Value == nil {
					return fmt.Errorf("ir: block %q instruction %d phi input %d has a nil value", block.ID, i, j)
				}
				if _, ok := valueSet[input.Value]; !ok {
					return fmt.Errorf("ir: block %q instruction %d phi input %d value %q is outside the function", block.ID, i, j, input.Value.ID)
				}
				if input.Block == nil {
					return fmt.Errorf("ir: block %q instruction %d phi input %d has a nil block", block.ID, i, j)
				}
				if _, ok := blockSet[input.Block]; !ok {
					return fmt.Errorf("ir: block %q instruction %d phi input %d block %q is outside the function", block.ID, i, j, input.Block.ID)
				}
				if _, ok := predecessors[block][input.Block]; !ok {
					return fmt.Errorf("ir: block %q instruction %d phi input %d block %q is not a predecessor", block.ID, i, j, input.Block.ID)
				}
			}
		}
	}

	return nil
}

func validateValue(value *Value) error {
	switch value.Type {
	case TypeBool, TypeUnit, TypeInt:
	default:
		return fmt.Errorf("invalid type %s", value.Type)
	}
	switch value.Kind {
	case ValueParameter, ValueConstant, ValueInstruction, ValuePhi:
	default:
		return fmt.Errorf("invalid kind %s", value.Kind)
	}

	if value.Kind == ValueConstant {
		if value.Constant == nil {
			return fmt.Errorf("constant value has no payload")
		}
		if value.Constant.Type != value.Type {
			return fmt.Errorf("constant type %s does not match value type %s", value.Constant.Type, value.Type)
		}
	} else if value.Constant != nil {
		return fmt.Errorf("non-constant value has a constant payload")
	}
	return nil
}
