package tt

import "fmt"

// Value is a Boolean, Unit, Int, or function result of evaluation.
type Value interface {
	Type() Type
	// Bool returns the Boolean payload and whether this is a Boolean value.
	Bool() (bool, bool)
	// Int returns the integer payload and whether this is an Int value.
	Int() (int, bool)
	IsUnit() bool
	isValue()
}

type scalarValue struct {
	typ     Type
	boolean bool
	integer int
}

func (v scalarValue) Type() Type { return v.typ }
func (v scalarValue) Bool() (bool, bool) {
	if v.typ.Kind() != BoolKind {
		return false, false
	}
	return v.boolean, true
}
func (v scalarValue) Int() (int, bool) {
	if v.typ.Kind() != IntKind {
		return 0, false
	}
	return v.integer, true
}
func (v scalarValue) IsUnit() bool { return v.typ.Kind() == UnitKind }
func (v scalarValue) isValue()     {}

// BoolValue constructs a Boolean value.
func BoolValue(value bool) Value { return scalarValue{typ: BoolType(), boolean: value} }

// UnitValue constructs the Unit value.
func UnitValue() Value { return scalarValue{typ: UnitType()} }

// IntValue constructs an integer value.
func IntValue(value int) Value { return scalarValue{typ: IntType(), integer: value} }

type closureValue struct {
	fun Fun
	env Environment
}

func (v closureValue) Type() Type         { return Arrow(v.fun.ParamType, v.fun.ResultType) }
func (v closureValue) Bool() (bool, bool) { return false, false }
func (v closureValue) Int() (int, bool)   { return 0, false }
func (v closureValue) IsUnit() bool       { return false }
func (v closureValue) isValue()           {}

// Environment maps variable names to values. Eval does not mutate it.
type Environment map[string]Value

const evalMaxDepth = 1000

type evalState struct {
	active map[Term]struct{}
}

// Eval evaluates term using lexical scoping and dynamic operation checks.
func Eval(term Term, env Environment) (Value, error) {
	return eval(term, env, &evalState{active: make(map[Term]struct{})}, 0)
}

// evalPointer returns the identity of a non-nil pointer term. Pointer identity
// is used only while that term is on the active evaluation path.
func evalPointer(term Term) (Term, bool) {
	switch t := term.(type) {
	case *BoolConst:
		return t, t != nil
	case *UnitConst:
		return t, t != nil
	case *IntConst:
		return t, t != nil
	case *Var:
		return t, t != nil
	case *Fun:
		return t, t != nil
	case *App:
		return t, t != nil
	case *If:
		return t, t != nil
	case *Eq:
		return t, t != nil
	case *Lss:
		return t, t != nil
	default:
		return nil, false
	}
}

func eval(term Term, env Environment, state *evalState, depth int) (Value, error) {
	if depth > evalMaxDepth {
		return nil, fmt.Errorf("%w: excessive recursion depth", ErrIllFormed)
	}
	if pointer, ok := evalPointer(term); ok {
		if _, exists := state.active[pointer]; exists {
			return nil, fmt.Errorf("%w: cyclic term", ErrIllFormed)
		}
		state.active[pointer] = struct{}{}
		defer delete(state.active, pointer)
	}

	switch t := term.(type) {
	case BoolConst:
		return BoolValue(t.Value), nil
	case *BoolConst:
		if t == nil {
			return nil, fmt.Errorf("%w: nil Boolean constant", ErrIllFormed)
		}
		return BoolValue(t.Value), nil
	case UnitConst:
		return UnitValue(), nil
	case *UnitConst:
		if t == nil {
			return nil, fmt.Errorf("%w: nil Unit constant", ErrIllFormed)
		}
		return UnitValue(), nil
	case IntConst:
		return IntValue(t.Value), nil
	case *IntConst:
		if t == nil {
			return nil, fmt.Errorf("%w: nil integer constant", ErrIllFormed)
		}
		return IntValue(t.Value), nil
	case Var:
		return evalVar(t, env)
	case *Var:
		if t == nil {
			return nil, fmt.Errorf("%w: nil variable", ErrIllFormed)
		}
		return evalVar(*t, env)
	case Fun:
		return evalFun(t, env)
	case *Fun:
		if t == nil {
			return nil, fmt.Errorf("%w: nil function", ErrIllFormed)
		}
		return evalFun(*t, env)
	case App:
		return evalApp(t, env, state, depth)
	case *App:
		if t == nil {
			return nil, fmt.Errorf("%w: nil application", ErrIllFormed)
		}
		return evalApp(*t, env, state, depth)
	case If:
		return evalIf(t, env, state, depth)
	case *If:
		if t == nil {
			return nil, fmt.Errorf("%w: nil conditional", ErrIllFormed)
		}
		return evalIf(*t, env, state, depth)
	case Eq:
		return evalEq(t, env, state, depth)
	case *Eq:
		if t == nil {
			return nil, fmt.Errorf("%w: nil equality", ErrIllFormed)
		}
		return evalEq(*t, env, state, depth)
	case Lss:
		return evalLss(t, env, state, depth)
	case *Lss:
		if t == nil {
			return nil, fmt.Errorf("%w: nil less-than comparison", ErrIllFormed)
		}
		return evalLss(*t, env, state, depth)
	case nil:
		return nil, fmt.Errorf("%w: nil term", ErrIllFormed)
	default:
		return nil, fmt.Errorf("%w: %T", ErrUnsupported, term)
	}
}

func evalVar(v Var, env Environment) (Value, error) {
	if v.Name == "" {
		return nil, fmt.Errorf("%w: empty variable name", ErrIllFormed)
	}
	value, ok := env[v.Name]
	if !ok {
		return nil, fmt.Errorf("%w: %s", ErrUnboundVariable, v.Name)
	}
	if err := checkValue(value); err != nil {
		return nil, fmt.Errorf("variable %s: %w", v.Name, err)
	}
	return value, nil
}

func evalFun(f Fun, env Environment) (Value, error) {
	if f.Param == "" || f.Body == nil || !validType(f.ParamType) || !validType(f.ResultType) {
		return nil, fmt.Errorf("%w: malformed function", ErrIllFormed)
	}
	return closureValue{fun: f, env: cloneEnvironment(env)}, nil
}

func evalApp(a App, env Environment, state *evalState, depth int) (Value, error) {
	function, err := eval(a.Function, env, state, depth+1)
	if err != nil {
		return nil, err
	}
	closure, ok := function.(closureValue)
	if !ok {
		return nil, fmt.Errorf("%w: application of non-function", ErrTypeMismatch)
	}
	argument, err := eval(a.Argument, env, state, depth+1)
	if err != nil {
		return nil, err
	}
	if err := checkValue(argument); err != nil {
		return nil, err
	}
	if !argument.Type().Equal(closure.fun.ParamType) {
		return nil, fmt.Errorf("%w: expected %s, got %s", ErrTypeMismatch, closure.fun.ParamType, argument.Type())
	}
	bodyEnv := cloneEnvironment(closure.env)
	bodyEnv[closure.fun.Param] = argument
	result, err := eval(closure.fun.Body, bodyEnv, state, depth+1)
	if err != nil {
		return nil, err
	}
	if err := checkValue(result); err != nil {
		return nil, err
	}
	if !result.Type().Equal(closure.fun.ResultType) {
		return nil, fmt.Errorf("%w: expected result %s, got %s", ErrTypeMismatch, closure.fun.ResultType, result.Type())
	}
	return result, nil
}

func evalIf(i If, env Environment, state *evalState, depth int) (Value, error) {
	condition, err := eval(i.Condition, env, state, depth+1)
	if err != nil {
		return nil, err
	}
	boolean, ok := condition.Bool()
	if !ok {
		return nil, fmt.Errorf("%w: condition is not Bool", ErrTypeMismatch)
	}
	if boolean {
		return eval(i.Then, env, state, depth+1)
	}
	return eval(i.Else, env, state, depth+1)
}

func evalLss(l Lss, env Environment, state *evalState, depth int) (Value, error) {
	left, err := eval(l.Left, env, state, depth+1)
	if err != nil {
		return nil, err
	}
	right, err := eval(l.Right, env, state, depth+1)
	if err != nil {
		return nil, err
	}
	if err := checkValue(left); err != nil {
		return nil, err
	}
	if err := checkValue(right); err != nil {
		return nil, err
	}
	if left.Type().Kind() != IntKind || right.Type().Kind() != IntKind {
		return nil, fmt.Errorf("%w: less-than requires two Int operands", ErrTypeMismatch)
	}
	leftInt, leftOK := left.Int()
	rightInt, rightOK := right.Int()
	if !leftOK || !rightOK {
		return nil, fmt.Errorf("%w: invalid Int operand", ErrIllFormed)
	}
	return BoolValue(leftInt < rightInt), nil
}

func evalEq(e Eq, env Environment, state *evalState, depth int) (Value, error) {
	left, err := eval(e.Left, env, state, depth+1)
	if err != nil {
		return nil, err
	}
	right, err := eval(e.Right, env, state, depth+1)
	if err != nil {
		return nil, err
	}
	if err := checkValue(left); err != nil {
		return nil, err
	}
	if err := checkValue(right); err != nil {
		return nil, err
	}
	if !left.Type().Equal(right.Type()) {
		return nil, fmt.Errorf("%w: cannot compare %s and %s", ErrTypeMismatch, left.Type(), right.Type())
	}
	switch left.Type().Kind() {
	case BoolKind:
		leftBool, _ := left.Bool()
		rightBool, _ := right.Bool()
		return BoolValue(leftBool == rightBool), nil
	case UnitKind:
		return BoolValue(true), nil
	default:
		return nil, fmt.Errorf("%w: equality on %s", ErrUnsupported, left.Type())
	}
}

// BoolDomain is the ordered Boolean domain: false, true.
// It is retained for compatibility; EnumerateBool uses a private fixed domain.
// It must be treated as read-only.
var BoolDomain = []Value{BoolValue(false), BoolValue(true)}

// Binding records one variable assignment in a BoolCase.
type Binding struct {
	Name  string
	Value Value
}

// BoolCase records a complete assignment and the term's result.
type BoolCase struct {
	Bindings []Binding
	Result   Value
}

// EnumerateBool evaluates term for every Boolean assignment to variables.
// Variables are nested in argument order, with the last variable varying fastest.
func EnumerateBool(term Term, variables ...string) ([]BoolCase, error) {
	domain := [2]Value{BoolValue(false), BoolValue(true)}
	seen := make(map[string]struct{}, len(variables))
	for _, name := range variables {
		if name == "" {
			return nil, fmt.Errorf("%w: empty enumeration variable", ErrIllFormed)
		}
		if _, duplicate := seen[name]; duplicate {
			return nil, fmt.Errorf("%w: duplicate enumeration variable %s", ErrIllFormed, name)
		}
		seen[name] = struct{}{}
	}

	env := make(Environment, len(variables))
	bindings := make([]Binding, len(variables))
	cases := make([]BoolCase, 0)
	var enumerate func(int) error
	enumerate = func(index int) error {
		if index == len(variables) {
			result, err := Eval(term, env)
			if err != nil {
				return err
			}
			cases = append(cases, BoolCase{
				Bindings: append([]Binding(nil), bindings...),
				Result:   result,
			})
			return nil
		}
		name := variables[index]
		for _, value := range domain {
			if value == nil {
				return fmt.Errorf("%w: Boolean domain contains a nil value", ErrIllFormed)
			}
			if _, ok := value.Bool(); !ok || value.Type().Kind() != BoolKind {
				return fmt.Errorf("%w: BoolDomain contains a non-Boolean value", ErrIllFormed)
			}
			env[name] = value
			bindings[index] = Binding{Name: name, Value: value}
			if err := enumerate(index + 1); err != nil {
				return err
			}
		}
		delete(env, name)
		return nil
	}
	if err := enumerate(0); err != nil {
		return nil, err
	}
	return cases, nil
}

func cloneEnvironment(env Environment) Environment {
	clone := make(Environment, len(env)+1)
	for name, value := range env {
		clone[name] = value
	}
	return clone
}

func validType(typ Type) bool {
	switch t := typ.(type) {
	case basicType:
		return t.kind == BoolKind || t.kind == UnitKind || t.kind == IntKind
	case *basicType:
		return t != nil && (t.kind == BoolKind || t.kind == UnitKind || t.kind == IntKind)
	case arrowType:
		return validType(t.from) && validType(t.to)
	case *arrowType:
		return t != nil && validType(t.from) && validType(t.to)
	default:
		return false
	}
}

func checkValue(value Value) error {
	if value == nil {
		return fmt.Errorf("%w: nil value", ErrIllFormed)
	}
	switch v := value.(type) {
	case scalarValue:
		if !validType(v.typ) {
			return fmt.Errorf("%w: invalid value", ErrIllFormed)
		}
		return nil
	case *scalarValue:
		if v == nil {
			return fmt.Errorf("%w: nil value", ErrIllFormed)
		}
		return checkValue(*v)
	case closureValue:
		if !validType(v.fun.ParamType) || !validType(v.fun.ResultType) || v.fun.Param == "" || v.fun.Body == nil {
			return fmt.Errorf("%w: invalid closure", ErrIllFormed)
		}
		return nil
	case *closureValue:
		if v == nil {
			return fmt.Errorf("%w: nil value", ErrIllFormed)
		}
		return checkValue(*v)
	default:
		return fmt.Errorf("%w: invalid value %T", ErrUnsupported, value)
	}
}
