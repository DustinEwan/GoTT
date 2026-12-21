package tt

import (
	"errors"
	"testing"
)

func evalBool(t *testing.T, term Term, env Environment) bool {
	t.Helper()
	value, err := Eval(term, env)
	if err != nil {
		t.Fatalf("Eval() error = %v", err)
	}
	result, ok := value.Bool()
	if !ok {
		t.Fatalf("Eval() returned %s, want Bool", value.Type())
	}
	return result
}

func TestEvalConstantsVariablesAndUnit(t *testing.T) {
	for _, term := range []Term{BoolConst{Value: true}, &BoolConst{Value: true}} {
		if !evalBool(t, term, nil) {
			t.Fatal("Boolean constant evaluated to false")
		}
	}

	unit, err := Eval(UnitConst{}, nil)
	if err != nil {
		t.Fatalf("Eval(UnitConst) error = %v", err)
	}
	if !unit.IsUnit() || !unit.Type().Equal(UnitType()) {
		t.Fatalf("Unit value = type %v, IsUnit %v", unit.Type(), unit.IsUnit())
	}
	if _, ok := unit.Bool(); ok {
		t.Fatal("Unit value reported a Boolean payload")
	}

	env := Environment{"x": BoolValue(true)}
	if !evalBool(t, Var{Name: "x"}, env) || !evalBool(t, &Var{Name: "x"}, env) {
		t.Fatal("variable lookup did not return its environment value")
	}
}

func TestFunctionsApplicationAndLexicalScoping(t *testing.T) {
	identity := Fun{
		Param:      "x",
		ParamType:  BoolType(),
		ResultType: BoolType(),
		Body:       Var{Name: "x"},
	}
	if !evalBool(t, App{Function: identity, Argument: BoolConst{Value: true}}, nil) {
		t.Fatal("identity application evaluated to false")
	}

	functionValue, err := Eval(identity, nil)
	if err != nil {
		t.Fatalf("Eval(function) error = %v", err)
	}
	if !functionValue.Type().Equal(Arrow(BoolType(), BoolType())) {
		t.Fatalf("function type = %v", functionValue.Type())
	}
	if _, ok := functionValue.Bool(); ok || functionValue.IsUnit() {
		t.Fatal("function value reported scalar payload")
	}

	// The inner function must capture x=true, not a later binding of x.
	makeAdder := Fun{
		Param:      "captured",
		ParamType:  BoolType(),
		ResultType: Arrow(BoolType(), BoolType()),
		Body: Fun{
			Param:      "argument",
			ParamType:  BoolType(),
			ResultType: BoolType(),
			Body: If{
				Condition: Var{Name: "captured"},
				Then:      Var{Name: "argument"},
				Else:      BoolConst{Value: false},
			},
		},
	}
	partial := App{Function: makeAdder, Argument: BoolConst{Value: true}}
	if !evalBool(t, App{Function: partial, Argument: BoolConst{Value: true}}, nil) {
		t.Fatal("closure did not preserve its captured binding")
	}

	env := Environment{"x": BoolValue(true)}
	shadowed := App{Function: identity, Argument: BoolConst{Value: false}}
	if evalBool(t, shadowed, env) {
		t.Fatal("function parameter did not shadow the environment")
	}
	if value, _ := env["x"].Bool(); !value {
		t.Fatal("application mutated the caller environment")
	}
}

func TestConditionalsAndEquality(t *testing.T) {
	tests := []struct {
		name string
		term Term
		want bool
	}{
		{
			name: "then branch is lazy",
			term: If{Condition: BoolConst{Value: true}, Then: BoolConst{Value: true}, Else: Var{Name: "missing"}},
			want: true,
		},
		{
			name: "else branch is lazy",
			term: If{Condition: BoolConst{Value: false}, Then: Var{Name: "missing"}, Else: BoolConst{Value: false}},
			want: false,
		},
		{name: "equal booleans", term: Eq{Left: BoolConst{Value: true}, Right: BoolConst{Value: true}}, want: true},
		{name: "unequal booleans", term: Eq{Left: BoolConst{Value: true}, Right: BoolConst{Value: false}}, want: false},
		{name: "unit equality", term: Eq{Left: UnitConst{}, Right: &UnitConst{}}, want: true},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if got := evalBool(t, test.term, nil); got != test.want {
				t.Fatalf("Eval() = %v, want %v", got, test.want)
			}
		})
	}
}

func TestEvalIsDeterministic(t *testing.T) {
	env := Environment{"x": BoolValue(true)}
	term := App{
		Function: Fun{Param: "x", ParamType: BoolType(), ResultType: BoolType(), Body: Var{Name: "x"}},
		Argument: Var{Name: "x"},
	}
	for iteration := 0; iteration < 3; iteration++ {
		if !evalBool(t, term, env) {
			t.Fatalf("evaluation %d returned false", iteration)
		}
		if len(env) != 1 {
			t.Fatalf("evaluation %d changed environment: %v", iteration, env)
		}
	}
}

func TestEvalRejectsCyclicPointerTerms(t *testing.T) {
	tests := []struct {
		name     string
		makeTerm func() Term
	}{
		{
			name: "application",
			makeTerm: func() Term {
				var a App
				a.Function = &a
				return &a
			},
		},
		{
			name: "conditional",
			makeTerm: func() Term {
				i := &If{Condition: BoolConst{Value: true}}
				i.Then = i
				return i
			},
		},
		{
			name: "equality",
			makeTerm: func() Term {
				e := &Eq{}
				e.Left = e
				return e
			},
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			_, err := Eval(test.makeTerm(), nil)
			if !errors.Is(err, ErrIllFormed) {
				t.Fatalf("Eval() error = %v, want ErrIllFormed", err)
			}
		})
	}
}

func TestEvalRejectsExcessiveDepth(t *testing.T) {
	var term Term = BoolConst{Value: true}
	for i := 0; i <= evalMaxDepth; i++ {
		term = If{
			Condition: BoolConst{Value: true},
			Then:      term,
			Else:      BoolConst{Value: false},
		}
	}
	_, err := Eval(term, nil)
	if !errors.Is(err, ErrIllFormed) {
		t.Fatalf("Eval() error = %v, want ErrIllFormed", err)
	}
}

func TestEnumerateBoolOrderAndBindings(t *testing.T) {
	if len(BoolDomain) != 2 {
		t.Fatalf("len(BoolDomain) = %d, want 2", len(BoolDomain))
	}
	for index, want := range []bool{false, true} {
		got, ok := BoolDomain[index].Bool()
		if !ok || got != want {
			t.Fatalf("BoolDomain[%d] = (%v, %v), want (%v, true)", index, got, ok, want)
		}
	}

	term := If{
		Condition: Var{Name: "x"},
		Then:      Var{Name: "y"},
		Else:      BoolConst{Value: false},
	}
	cases, err := EnumerateBool(term, "x", "y")
	if err != nil {
		t.Fatalf("EnumerateBool() error = %v", err)
	}
	wantResults := []bool{false, false, false, true}
	wantBindings := [][2]bool{{false, false}, {false, true}, {true, false}, {true, true}}
	if len(cases) != len(wantResults) {
		t.Fatalf("len(cases) = %d, want %d", len(cases), len(wantResults))
	}
	for index, testCase := range cases {
		if len(testCase.Bindings) != 2 {
			t.Fatalf("case %d has %d bindings", index, len(testCase.Bindings))
		}
		for bindingIndex, name := range []string{"x", "y"} {
			binding := testCase.Bindings[bindingIndex]
			value, ok := binding.Value.Bool()
			if binding.Name != name || !ok || value != wantBindings[index][bindingIndex] {
				t.Fatalf("case %d binding %d = %+v (%v, %v)", index, bindingIndex, binding, value, ok)
			}
		}
		result, ok := testCase.Result.Bool()
		if !ok || result != wantResults[index] {
			t.Fatalf("case %d result = (%v, %v), want %v", index, result, ok, wantResults[index])
		}
	}

	closedCases, err := EnumerateBool(BoolConst{Value: true})
	if err != nil || len(closedCases) != 1 || len(closedCases[0].Bindings) != 0 {
		t.Fatalf("closed enumeration = %+v, %v", closedCases, err)
	}
}

func TestEnumerateBoolIgnoresExportedBoolDomainChanges(t *testing.T) {
	original := BoolDomain
	defer func() { BoolDomain = original }()

	tests := []struct {
		name   string
		domain []Value
	}{
		{name: "duplicate values", domain: []Value{BoolValue(true), BoolValue(true)}},
		{name: "nil entry", domain: []Value{BoolValue(false), nil}},
		{name: "nil slice", domain: nil},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			BoolDomain = test.domain
			cases, err := EnumerateBool(Var{Name: "x"}, "x")
			if err != nil {
				t.Fatalf("EnumerateBool() error = %v", err)
			}
			if len(cases) != 2 {
				t.Fatalf("len(cases) = %d, want 2", len(cases))
			}
			for index, want := range []bool{false, true} {
				if len(cases[index].Bindings) != 1 {
					t.Fatalf("case %d bindings = %v, want one", index, cases[index].Bindings)
				}
				value := cases[index].Bindings[0].Value
				if value == nil {
					t.Fatalf("case %d binding value is nil", index)
				}
				got, ok := value.Bool()
				if !ok || got != want {
					t.Fatalf("case %d binding = (%v, %v), want (%v, true)", index, got, ok, want)
				}
			}
		})
	}
}

func TestEvalUnboundVariable(t *testing.T) {
	_, err := Eval(Var{Name: "missing"}, Environment{})
	if !errors.Is(err, ErrUnboundVariable) {
		t.Fatalf("Eval(unbound) error = %v, want ErrUnboundVariable", err)
	}
}

type unsupportedTerm struct{}

func (unsupportedTerm) isTerm() {}

func TestEvalIllFormedAndUnsupportedTerms(t *testing.T) {
	illFormed := []struct {
		name string
		term Term
	}{
		{name: "nil", term: nil},
		{name: "typed nil", term: (*BoolConst)(nil)},
		{name: "empty variable", term: Var{}},
		{name: "empty parameter", term: Fun{ParamType: BoolType(), ResultType: BoolType(), Body: BoolConst{}}},
		{name: "missing parameter type", term: Fun{Param: "x", ResultType: BoolType(), Body: Var{Name: "x"}}},
		{name: "missing result type", term: Fun{Param: "x", ParamType: BoolType(), Body: Var{Name: "x"}}},
		{name: "missing body", term: Fun{Param: "x", ParamType: BoolType(), ResultType: BoolType()}},
		{name: "missing application function", term: App{Argument: UnitConst{}}},
	}
	for _, test := range illFormed {
		t.Run(test.name, func(t *testing.T) {
			_, err := Eval(test.term, nil)
			if !errors.Is(err, ErrIllFormed) {
				t.Fatalf("Eval() error = %v, want ErrIllFormed", err)
			}
		})
	}

	if _, err := Eval(unsupportedTerm{}, nil); !errors.Is(err, ErrUnsupported) {
		t.Fatalf("Eval(unsupported) error = %v, want ErrUnsupported", err)
	}
	function := Fun{Param: "x", ParamType: BoolType(), ResultType: BoolType(), Body: Var{Name: "x"}}
	if _, err := Eval(Eq{Left: function, Right: function}, nil); !errors.Is(err, ErrUnsupported) {
		t.Fatalf("function equality error = %v, want ErrUnsupported", err)
	}
	if _, err := EnumerateBool(BoolConst{}, "x", "x"); !errors.Is(err, ErrIllFormed) {
		t.Fatalf("duplicate enumeration variable error = %v, want ErrIllFormed", err)
	}
}

func TestEvalTypeMismatches(t *testing.T) {
	identity := Fun{Param: "x", ParamType: BoolType(), ResultType: BoolType(), Body: Var{Name: "x"}}
	wrongResult := Fun{Param: "x", ParamType: BoolType(), ResultType: UnitType(), Body: Var{Name: "x"}}
	tests := []struct {
		name string
		term Term
	}{
		{name: "apply scalar", term: App{Function: BoolConst{Value: true}, Argument: UnitConst{}}},
		{name: "wrong argument", term: App{Function: identity, Argument: UnitConst{}}},
		{name: "wrong result", term: App{Function: wrongResult, Argument: BoolConst{}}},
		{name: "non-Boolean condition", term: If{Condition: UnitConst{}, Then: BoolConst{}, Else: BoolConst{}}},
		{name: "incompatible equality", term: Eq{Left: BoolConst{}, Right: UnitConst{}}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			_, err := Eval(test.term, nil)
			if !errors.Is(err, ErrTypeMismatch) {
				t.Fatalf("Eval() error = %v, want ErrTypeMismatch", err)
			}
		})
	}
}

func TestEvalIntAndLessThan(t *testing.T) {
	value, err := Eval(IntConst{Value: -7}, nil)
	if err != nil {
		t.Fatalf("Eval(IntConst) error = %v", err)
	}
	if got, ok := value.Int(); !ok || got != -7 || value.Type().Kind() != IntKind {
		t.Fatalf("Int value = (%d, %t, %v)", got, ok, value.Type())
	}
	if _, ok := value.Bool(); ok || value.IsUnit() {
		t.Fatal("Int value reported a Boolean or Unit payload")
	}
	if got, ok := IntValue(9).Int(); !ok || got != 9 {
		t.Fatalf("IntValue accessor = (%d, %t)", got, ok)
	}

	minInt := -int(^uint(0)>>1) - 1
	maxInt := int(^uint(0) >> 1)
	tests := []struct {
		name string
		term Term
		env  Environment
		want bool
	}{
		{name: "negative", term: Lss{Left: &IntConst{Value: -1}, Right: IntConst{Value: 0}}, want: true},
		{name: "positive", term: &Lss{Left: IntConst{Value: 1}, Right: &IntConst{Value: 0}}, want: false},
		{name: "equal", term: Lss{Left: IntConst{Value: 0}, Right: IntConst{Value: 0}}, want: false},
		{name: "variable", term: Lss{Left: &Var{Name: "n"}, Right: IntConst{Value: 0}}, env: Environment{"n": IntValue(minInt)}, want: true},
		{name: "maxInt", term: Lss{Left: IntConst{Value: maxInt}, Right: IntConst{Value: minInt}}, want: false},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if got := evalBool(t, test.term, test.env); got != test.want {
				t.Fatalf("Eval() = %v, want %v", got, test.want)
			}
		})
	}
}

func TestEvalRejectsInvalidIntTerms(t *testing.T) {
	for _, term := range []Term{(*IntConst)(nil), (*Lss)(nil)} {
		if _, err := Eval(term, nil); !errors.Is(err, ErrIllFormed) {
			t.Fatalf("Eval(%T) error = %v, want ErrIllFormed", term, err)
		}
	}
	cyclic := &Lss{}
	cyclic.Left = cyclic
	if _, err := Eval(cyclic, nil); !errors.Is(err, ErrIllFormed) {
		t.Fatalf("cyclic Lss error = %v, want ErrIllFormed", err)
	}
	if _, err := Eval(Lss{Left: BoolConst{}, Right: IntConst{}}, nil); !errors.Is(err, ErrTypeMismatch) {
		t.Fatalf("non-Int Lss error = %v, want ErrTypeMismatch", err)
	}
	if _, err := Eval(Eq{Left: IntConst{}, Right: IntConst{}}, nil); !errors.Is(err, ErrUnsupported) {
		t.Fatalf("Int equality error = %v, want ErrUnsupported", err)
	}
}
