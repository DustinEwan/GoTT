// Package tt provides a small, dynamically checked core language.
package tt

import (
	"errors"
	"fmt"
)

var (
	ErrIllFormed       = errors.New("ill-formed term")
	ErrUnsupported     = errors.New("unsupported operation")
	ErrUnboundVariable = errors.New("unbound variable")
	ErrTypeMismatch    = errors.New("type mismatch")
)

// TypeKind identifies the kind of a Type.
type TypeKind uint8

const (
	BoolKind TypeKind = iota
	UnitKind
	ArrowKind
	IntKind
)

// Type is a Bool, Unit, Int, or function type.
type Type interface {
	Kind() TypeKind
	// ArrowParts returns the argument and result types. It returns nil, nil for
	// non-function types.
	ArrowParts() (from, to Type)
	Equal(other Type) bool
	String() string
	isType()
}

type basicType struct {
	kind TypeKind
}

func (t basicType) Kind() TypeKind           { return t.kind }
func (t basicType) ArrowParts() (Type, Type) { return nil, nil }
func (t basicType) String() string           { return t.kind.String() }
func (t basicType) isType()                  {}
func (t basicType) Equal(other Type) bool {
	otherBasic, ok := other.(basicType)
	return ok && t.kind == otherBasic.kind
}
func (t TypeKind) String() string {
	switch t {
	case BoolKind:
		return "Bool"
	case UnitKind:
		return "Unit"
	case ArrowKind:
		return "Arrow"
	case IntKind:
		return "Int"
	default:
		return fmt.Sprintf("TypeKind(%d)", t)
	}
}

type arrowType struct {
	from Type
	to   Type
}

func (t arrowType) Kind() TypeKind           { return ArrowKind }
func (t arrowType) ArrowParts() (Type, Type) { return t.from, t.to }
func (t arrowType) String() string {
	if t.from == nil || t.to == nil {
		return "<invalid arrow>"
	}
	return t.from.String() + " -> " + t.to.String()
}
func (t arrowType) isType() {}
func (t arrowType) Equal(other Type) bool {
	otherArrow, ok := other.(arrowType)
	if !ok || t.from == nil || t.to == nil || otherArrow.from == nil || otherArrow.to == nil {
		return false
	}
	return t.from.Equal(otherArrow.from) && t.to.Equal(otherArrow.to)
}

// BoolType returns the Boolean type.
func BoolType() Type { return basicType{kind: BoolKind} }

// UnitType returns the Unit type.
func UnitType() Type { return basicType{kind: UnitKind} }

// IntType returns the integer type. Integer operations are deliberately
// limited to the explicit comparison terms below; no arithmetic is implied.
func IntType() Type { return basicType{kind: IntKind} }

// Arrow returns the function type from -> to.
func Arrow(from, to Type) Type { return arrowType{from: from, to: to} }

// Term is a node in the core language AST.
type Term interface {
	isTerm()
}

// BoolConst is a Boolean literal.
type BoolConst struct {
	Value bool
}

func (BoolConst) isTerm() {}

// UnitConst is the Unit literal.
type UnitConst struct{}

func (UnitConst) isTerm() {}

// IntConst is an integer literal. Its width follows the Go int model used by
// this slice; no arithmetic or overflow operation is provided.
type IntConst struct {
	Value int
}

func (IntConst) isTerm() {}

// Var refers to a variable by name.
type Var struct {
	Name string
}

func (Var) isTerm() {}

// Fun is an annotated, lexically scoped function. Recursion is not implicit.
type Fun struct {
	Param      string
	ParamType  Type
	ResultType Type
	Body       Term
}

func (Fun) isTerm() {}

// App applies Function to Argument.
type App struct {
	Function Term
	Argument Term
}

func (App) isTerm() {}

// If evaluates Condition and then evaluates exactly one branch.
type If struct {
	Condition Term
	Then      Term
	Else      Term
}

func (If) isTerm() {}

// Eq compares Left and Right. Equality is supported for Bool and Unit values.
type Eq struct {
	Left  Term
	Right Term
}

func (Eq) isTerm() {}

// Lss compares two integer terms and returns a Boolean result.
type Lss struct {
	Left  Term
	Right Term
}

func (Lss) isTerm() {}
