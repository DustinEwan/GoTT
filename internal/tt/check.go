package tt

import "fmt"

// TypeEnv maps variable names to their static types. Check treats it as
// read-only and extends it only in fresh maps for function scopes.
type TypeEnv map[string]Type

const (
	checkMaxDepth  = 1000
	checkMaxVisits = 100000
)

// checkState is local to one top-level checking or proof operation. The work
// budget is shared by every traversal, while active contains only pointer
// identities on the current recursion path. It is not a memoization cache.
type checkState struct {
	remaining int
	active    map[any]struct{}
}

type checkPair struct {
	left  any
	right any
}

func newCheckState() *checkState {
	return &checkState{remaining: checkMaxVisits, active: make(map[any]struct{})}
}

func (s *checkState) visit() error {
	if s.remaining <= 0 {
		return fmt.Errorf("%w: check work budget exhausted", ErrIllFormed)
	}
	s.remaining--
	return nil
}

func (s *checkState) enter(key any) (func(), error) {
	if err := s.visit(); err != nil {
		return nil, err
	}
	if key == nil {
		return nil, nil
	}
	if s.active == nil {
		s.active = make(map[any]struct{})
	}
	if _, exists := s.active[key]; exists {
		return nil, fmt.Errorf("%w: cyclic term or cyclic type in check", ErrIllFormed)
	}
	s.active[key] = struct{}{}
	return func() { delete(s.active, key) }, nil
}

// Pointer identities are collected separately from value nodes. Typed-nil
// pointers are left for the existing dereference checks to reject.
func checkTermPointer(term Term) (any, bool) {
	switch t := term.(type) {
	case *BoolConst:
		if t != nil {
			return t, true
		}
	case *UnitConst:
		if t != nil {
			return t, true
		}
	case *IntConst:
		if t != nil {
			return t, true
		}
	case *Var:
		if t != nil {
			return t, true
		}
	case *Fun:
		if t != nil {
			return t, true
		}
	case *App:
		if t != nil {
			return t, true
		}
	case *If:
		if t != nil {
			return t, true
		}
	case *Eq:
		if t != nil {
			return t, true
		}
	case *Lss:
		if t != nil {
			return t, true
		}
	}
	return nil, false
}

func checkTypePointer(typ Type) (any, bool) {
	switch t := typ.(type) {
	case *basicType:
		if t != nil {
			return t, true
		}
	case *arrowType:
		if t != nil {
			return t, true
		}
	}
	return nil, false
}

func (s *checkState) enterTerm(term Term) (func(), error) {
	pointer, ok := checkTermPointer(term)
	if !ok {
		return s.enter(nil)
	}
	return s.enter(pointer)
}

func (s *checkState) enterType(typ Type) (func(), error) {
	pointer, ok := checkTypePointer(typ)
	if !ok {
		return s.enter(nil)
	}
	return s.enter(pointer)
}

func checkTermPairKey(left, right Term) any {
	leftPointer, leftOK := checkTermPointer(left)
	rightPointer, rightOK := checkTermPointer(right)
	if !leftOK && !rightOK {
		return nil
	}
	return checkPair{left: leftPointer, right: rightPointer}
}

func checkTypePairKey(left, right Type) any {
	leftPointer, leftOK := checkTypePointer(left)
	rightPointer, rightOK := checkTypePointer(right)
	if !leftOK && !rightOK {
		return nil
	}
	return checkPair{left: leftPointer, right: rightPointer}
}

func (s *checkState) enterTermPair(left, right Term) (func(), error) {
	return s.enter(checkTermPairKey(left, right))
}

func (s *checkState) enterTypePair(left, right Type) (func(), error) {
	return s.enter(checkTypePairKey(left, right))
}

// Check statically checks term in env and returns its type.
func Check(term Term, env TypeEnv) (Type, error) {
	return checkTerm(term, env, newCheckState(), 0)
}

func checkTerm(term Term, env TypeEnv, state *checkState, depth int) (Type, error) {
	leave, enterErr := state.enterTerm(term)
	if enterErr != nil {
		return nil, enterErr
	}
	if leave != nil {
		defer leave()
	}
	if depth > checkMaxDepth {
		return nil, checkDepthError()
	}
	term, err := checkDereferenceTerm(term)
	if err != nil {
		return nil, err
	}
	if term == nil {
		return nil, fmt.Errorf("%w: nil term", ErrIllFormed)
	}

	switch t := term.(type) {
	case BoolConst:
		return BoolType(), nil
	case UnitConst:
		return UnitType(), nil
	case IntConst:
		return IntType(), nil
	case Var:
		return checkVarType(t.Name, env, state, depth)
	case Fun:
		return checkFunType(t, env, state, depth)
	case App:
		functionType, err := checkTerm(t.Function, env, state, depth+1)
		if err != nil {
			return nil, err
		}
		argumentType, err := checkTerm(t.Argument, env, state, depth+1)
		if err != nil {
			return nil, err
		}
		if functionType.Kind() != ArrowKind {
			return nil, fmt.Errorf("%w: application of non-function %s", ErrTypeMismatch, functionType)
		}
		from, to := functionType.ArrowParts()
		if from == nil || to == nil {
			return nil, fmt.Errorf("%w: malformed arrow type", ErrIllFormed)
		}
		typesEqual, err := checkTypesEqual(argumentType, from, state, depth+1)
		if err != nil {
			return nil, err
		}
		if !typesEqual {
			return nil, fmt.Errorf("%w: expected argument %s, got %s", ErrTypeMismatch, from, argumentType)
		}
		return to, nil
	case If:
		conditionType, err := checkTerm(t.Condition, env, state, depth+1)
		if err != nil {
			return nil, err
		}
		thenType, err := checkTerm(t.Then, env, state, depth+1)
		if err != nil {
			return nil, err
		}
		elseType, err := checkTerm(t.Else, env, state, depth+1)
		if err != nil {
			return nil, err
		}
		if conditionType.Kind() != BoolKind {
			return nil, fmt.Errorf("%w: condition is %s, not Bool", ErrTypeMismatch, conditionType)
		}
		typesEqual, err := checkTypesEqual(thenType, elseType, state, depth+1)
		if err != nil {
			return nil, err
		}
		if !typesEqual {
			return nil, fmt.Errorf("%w: branches have types %s and %s", ErrTypeMismatch, thenType, elseType)
		}
		return thenType, nil
	case Lss:
		leftType, err := checkTerm(t.Left, env, state, depth+1)
		if err != nil {
			return nil, err
		}
		rightType, err := checkTerm(t.Right, env, state, depth+1)
		if err != nil {
			return nil, err
		}
		if leftType.Kind() != IntKind || rightType.Kind() != IntKind {
			return nil, fmt.Errorf("%w: less-than requires two Int operands", ErrTypeMismatch)
		}
		return BoolType(), nil
	case Eq:
		leftType, err := checkTerm(t.Left, env, state, depth+1)
		if err != nil {
			return nil, err
		}
		rightType, err := checkTerm(t.Right, env, state, depth+1)
		if err != nil {
			return nil, err
		}
		typesEqual, err := checkTypesEqual(leftType, rightType, state, depth+1)
		if err != nil {
			return nil, err
		}
		if !typesEqual {
			return nil, fmt.Errorf("%w: cannot compare %s and %s", ErrTypeMismatch, leftType, rightType)
		}
		switch leftType.Kind() {
		case BoolKind, UnitKind:
			return BoolType(), nil
		default:
			return nil, fmt.Errorf("%w: equality on %s", ErrUnsupported, leftType)
		}
	default:
		return nil, fmt.Errorf("%w: %T", ErrUnsupported, term)
	}
}

func checkVarType(name string, env TypeEnv, state *checkState, depth int) (Type, error) {
	if name == "" {
		return nil, fmt.Errorf("%w: empty variable name", ErrIllFormed)
	}
	typ, ok := env[name]
	if !ok {
		return nil, fmt.Errorf("%w: %s", ErrUnboundVariable, name)
	}
	canonical, err := checkCanonicalType(typ, state, depth)
	if err != nil {
		return nil, fmt.Errorf("variable %s: %w", name, err)
	}
	return canonical, nil
}

func checkFunType(fun Fun, env TypeEnv, state *checkState, depth int) (Type, error) {
	if fun.Param == "" || fun.Body == nil {
		return nil, fmt.Errorf("%w: malformed function", ErrIllFormed)
	}
	paramType, err := checkCanonicalType(fun.ParamType, state, depth+1)
	if err != nil {
		return nil, fmt.Errorf("function parameter: %w", err)
	}
	resultType, err := checkCanonicalType(fun.ResultType, state, depth+1)
	if err != nil {
		return nil, fmt.Errorf("function result: %w", err)
	}

	bodyEnv := cloneCheckTypeEnv(env)
	bodyEnv[fun.Param] = paramType
	bodyType, err := checkTerm(fun.Body, bodyEnv, state, depth+1)
	if err != nil {
		return nil, err
	}
	typesEqual, err := checkTypesEqual(bodyType, resultType, state, depth+1)
	if err != nil {
		return nil, err
	}
	if !typesEqual {
		return nil, fmt.Errorf("%w: expected result %s, got %s", ErrTypeMismatch, resultType, bodyType)
	}
	return Arrow(paramType, resultType), nil
}

func cloneCheckTypeEnv(env TypeEnv) TypeEnv {
	clone := make(TypeEnv, len(env)+1)
	for name, typ := range env {
		clone[name] = typ
	}
	return clone
}

// checkDereferenceTerm makes value and pointer AST nodes follow the same
// checking and proof paths. It never modifies the referenced node.
func checkDereferenceTerm(term Term) (Term, error) {
	switch t := term.(type) {
	case *BoolConst:
		if t == nil {
			return nil, fmt.Errorf("%w: nil Boolean constant", ErrIllFormed)
		}
		return *t, nil
	case *UnitConst:
		if t == nil {
			return nil, fmt.Errorf("%w: nil Unit constant", ErrIllFormed)
		}
		return *t, nil
	case *IntConst:
		if t == nil {
			return nil, fmt.Errorf("%w: nil integer constant", ErrIllFormed)
		}
		return *t, nil
	case *Var:
		if t == nil {
			return nil, fmt.Errorf("%w: nil variable", ErrIllFormed)
		}
		return *t, nil
	case *Fun:
		if t == nil {
			return nil, fmt.Errorf("%w: nil function", ErrIllFormed)
		}
		return *t, nil
	case *App:
		if t == nil {
			return nil, fmt.Errorf("%w: nil application", ErrIllFormed)
		}
		return *t, nil
	case *If:
		if t == nil {
			return nil, fmt.Errorf("%w: nil conditional", ErrIllFormed)
		}
		return *t, nil
	case *Eq:
		if t == nil {
			return nil, fmt.Errorf("%w: nil equality", ErrIllFormed)
		}
		return *t, nil
	case *Lss:
		if t == nil {
			return nil, fmt.Errorf("%w: nil less-than comparison", ErrIllFormed)
		}
		return *t, nil
	default:
		return term, nil
	}
}

// checkCanonicalType validates a type and returns its value representation.
// In particular, it avoids calling methods on typed-nil or malformed types.
func checkCanonicalType(typ Type, state *checkState, depth int) (Type, error) {
	leave, enterErr := state.enterType(typ)
	if enterErr != nil {
		return nil, enterErr
	}
	if leave != nil {
		defer leave()
	}
	if depth > checkMaxDepth {
		return nil, checkDepthError()
	}
	if typ == nil {
		return nil, fmt.Errorf("%w: nil type", ErrIllFormed)
	}

	switch t := typ.(type) {
	case basicType:
		switch t.kind {
		case BoolKind:
			return BoolType(), nil
		case UnitKind:
			return UnitType(), nil
		case IntKind:
			return IntType(), nil
		default:
			return nil, fmt.Errorf("%w: invalid type kind %d", ErrIllFormed, t.kind)
		}
	case *basicType:
		if t == nil {
			return nil, fmt.Errorf("%w: nil basic type", ErrIllFormed)
		}
		return checkCanonicalType(*t, state, depth)
	case arrowType:
		if t.from == nil || t.to == nil {
			return nil, fmt.Errorf("%w: incomplete arrow type", ErrIllFormed)
		}
		from, err := checkCanonicalType(t.from, state, depth+1)
		if err != nil {
			return nil, err
		}
		to, err := checkCanonicalType(t.to, state, depth+1)
		if err != nil {
			return nil, err
		}
		return Arrow(from, to), nil
	case *arrowType:
		if t == nil {
			return nil, fmt.Errorf("%w: nil arrow type", ErrIllFormed)
		}
		return checkCanonicalType(*t, state, depth)
	default:
		return nil, fmt.Errorf("%w: unsupported type %T", ErrUnsupported, typ)
	}
}

// checkTypesEqual compares the supported type representations without
// relying on concrete pointer versus value representation. Pointer pairs are
// active only for the current comparison path, so shared aliases are valid.
func checkTypesEqual(left, right Type, state *checkState, depth int) (bool, error) {
	leave, enterErr := state.enterTypePair(left, right)
	if enterErr != nil {
		return false, enterErr
	}
	if leave != nil {
		defer leave()
	}
	if depth > checkMaxDepth {
		return false, checkDepthError()
	}
	if left == nil || right == nil {
		return false, nil
	}

	switch l := left.(type) {
	case basicType:
		switch r := right.(type) {
		case basicType:
			return l.kind == r.kind, nil
		case *basicType:
			return r != nil && l.kind == r.kind, nil
		}
	case *basicType:
		if l == nil {
			return false, nil
		}
		return checkTypesEqual(*l, right, state, depth)
	case arrowType:
		switch r := right.(type) {
		case arrowType:
			fromEqual, err := checkTypesEqual(l.from, r.from, state, depth+1)
			if err != nil || !fromEqual {
				return fromEqual, err
			}
			return checkTypesEqual(l.to, r.to, state, depth+1)
		case *arrowType:
			if r == nil {
				return false, nil
			}
			return checkTypesEqual(l, *r, state, depth)
		}
	case *arrowType:
		if l == nil {
			return false, nil
		}
		return checkTypesEqual(*l, right, state, depth)
	}
	return false, nil
}

func checkDepthError() error {
	return fmt.Errorf("%w: excessive recursion depth", ErrIllFormed)
}

// ProofKind identifies a proof rule.
type ProofKind int

const (
	ProofInvalid ProofKind = iota
	ProofRefl
	ProofCases
	// ProofIntCases splits on the exact sign predicate Lss(Var(n), IntConst(0))
	// for an Int variable n, rather than enumerating integer values.
	ProofIntCases
)

// Proof is a reflexivity, Boolean-case, or Int sign-case proof.
type Proof struct {
	Kind     ProofKind
	Variable string
	Cases    []ProofCase
}

// ProofCase proves one Boolean value of a case-split variable.
type ProofCase struct {
	Value bool
	Proof Proof
}

// CheckProof checks that left and right are equal Boolean terms using proof.
func CheckProof(env TypeEnv, left, right Term, proof Proof) error {
	return checkProof(env, left, right, proof, newCheckState(), 0)
}

func checkProof(env TypeEnv, left, right Term, proof Proof, state *checkState, depth int) error {
	if err := state.visit(); err != nil {
		return err
	}
	if depth > checkMaxDepth {
		return checkDepthError()
	}

	// Proof terms never bypass the ordinary static checks.
	leftType, err := checkTerm(left, env, state, depth)
	if err != nil {
		return err
	}
	rightType, err := checkTerm(right, env, state, depth)
	if err != nil {
		return err
	}
	if leftType.Kind() != BoolKind || rightType.Kind() != BoolKind {
		return fmt.Errorf("%w: proof sides must both be Bool", ErrTypeMismatch)
	}

	switch proof.Kind {
	case ProofRefl:
		if proof.Variable != "" || len(proof.Cases) != 0 {
			return fmt.Errorf("%w: reflexivity proof contains case data", ErrIllFormed)
		}
		normalizedLeft, err := normalizeCheckTerm(left, state, depth+1)
		if err != nil {
			return err
		}
		normalizedRight, err := normalizeCheckTerm(right, state, depth+1)
		if err != nil {
			return err
		}
		equal, err := checkTermsEqual(normalizedLeft, normalizedRight, state, depth+1)
		if err != nil {
			return err
		}
		if !equal {
			return fmt.Errorf("%w: normalized terms are not structurally equal", ErrTypeMismatch)
		}
		return nil
	case ProofCases:
		return checkProofCases(env, left, right, proof, state, depth)
	case ProofIntCases:
		return checkProofIntCases(env, left, right, proof, state, depth)
	default:
		return fmt.Errorf("%w: invalid proof kind %d", ErrIllFormed, proof.Kind)
	}
}

func checkProofCases(env TypeEnv, left, right Term, proof Proof, state *checkState, depth int) error {
	if proof.Variable == "" {
		return fmt.Errorf("%w: empty case-split variable", ErrIllFormed)
	}
	typ, ok := env[proof.Variable]
	if !ok {
		return fmt.Errorf("%w: %s", ErrUnboundVariable, proof.Variable)
	}
	canonical, err := checkCanonicalType(typ, state, depth+1)
	if err != nil {
		return fmt.Errorf("case variable %s: %w", proof.Variable, err)
	}
	if canonical.Kind() != BoolKind {
		return fmt.Errorf("%w: case variable %s is %s, not Bool", ErrTypeMismatch, proof.Variable, canonical)
	}
	if len(proof.Cases) != 2 {
		return fmt.Errorf("%w: Boolean case split needs exactly two cases", ErrIllFormed)
	}

	seen := [2]bool{}
	for _, proofCase := range proof.Cases {
		if proofCase.Proof.Kind != ProofRefl && proofCase.Proof.Kind != ProofCases {
			return fmt.Errorf("%w: invalid or zero case proof", ErrIllFormed)
		}
		index := 0
		if proofCase.Value {
			index = 1
		}
		if seen[index] {
			return fmt.Errorf("%w: duplicate Boolean case %t", ErrIllFormed, proofCase.Value)
		}
		seen[index] = true
	}
	if !seen[0] || !seen[1] {
		return fmt.Errorf("%w: missing Boolean case", ErrIllFormed)
	}

	for _, proofCase := range proof.Cases {
		replacement := BoolConst{Value: proofCase.Value}
		substitutedLeft, err := substituteCheckTerm(left, proof.Variable, replacement, state, depth+1)
		if err != nil {
			return err
		}
		substitutedRight, err := substituteCheckTerm(right, proof.Variable, replacement, state, depth+1)
		if err != nil {
			return err
		}
		if err := checkProof(env, substitutedLeft, substitutedRight, proofCase.Proof, state, depth+1); err != nil {
			return err
		}
	}
	return nil
}

// checkProofIntCases proves a Boolean equality by splitting on the exact
// sign predicate Lss(Var(n), IntConst(0)). It does not substitute numeric
// representatives: each branch replaces only free occurrences of that exact
// predicate by the branch's Boolean value.
func checkProofIntCases(env TypeEnv, left, right Term, proof Proof, state *checkState, depth int) error {
	if proof.Variable == "" {
		return fmt.Errorf("%w: empty Int case-split variable", ErrIllFormed)
	}
	typ, ok := env[proof.Variable]
	if !ok {
		return fmt.Errorf("%w: %s", ErrUnboundVariable, proof.Variable)
	}
	canonical, err := checkCanonicalType(typ, state, depth+1)
	if err != nil {
		return fmt.Errorf("Int case variable %s: %w", proof.Variable, err)
	}
	if canonical.Kind() != IntKind {
		return fmt.Errorf("%w: Int case variable %s is %s, not Int", ErrTypeMismatch, proof.Variable, canonical)
	}
	if len(proof.Cases) != 2 {
		return fmt.Errorf("%w: Int sign case split needs exactly two cases", ErrIllFormed)
	}

	// The certificate has a canonical false/true order. Keeping this order
	// also makes duplicate and missing-case mistakes explicit.
	for index, proofCase := range proof.Cases {
		want := index == 1
		if proofCase.Value != want {
			return fmt.Errorf("%w: Int sign cases must be false then true", ErrIllFormed)
		}
		leaf := proofCase.Proof
		if leaf.Kind != ProofRefl || leaf.Variable != "" || len(leaf.Cases) != 0 {
			return fmt.Errorf("%w: Int sign cases require plain reflexivity leaves", ErrIllFormed)
		}
	}

	for _, proofCase := range proof.Cases {
		replacement := BoolConst{Value: proofCase.Value}
		normalizedLeft, err := normalizeIntCaseCheckTerm(left, proof.Variable, replacement, state, depth+1)
		if err != nil {
			return err
		}
		normalizedRight, err := normalizeIntCaseCheckTerm(right, proof.Variable, replacement, state, depth+1)
		if err != nil {
			return err
		}
		if err := checkProof(env, normalizedLeft, normalizedRight, proofCase.Proof, state, depth+1); err != nil {
			return err
		}
	}
	return nil
}

// normalizeIntCaseCheckTerm alternates the branch-local predicate rewrite
// with the ordinary pure reductions until neither changes the term. The
// second pass is important when beta reduction or a conditional exposes a
// new occurrence of the predicate.
func normalizeIntCaseCheckTerm(term Term, variable string, replacement BoolConst, state *checkState, depth int) (Term, error) {
	current := term
	for {
		rewritten, err := rewriteIntCaseCheckTerm(current, variable, replacement, state, depth)
		if err != nil {
			return nil, err
		}
		normalized, err := normalizeCheckTerm(rewritten, state, depth+1)
		if err != nil {
			return nil, err
		}
		equal, err := checkTermsEqual(current, normalized, state, depth+1)
		if err != nil {
			return nil, err
		}
		if equal {
			return normalized, nil
		}
		current = normalized
	}
}

// rewriteIntCaseCheckTerm replaces only the exact free sign predicate. A
// function parameter with the same name shadows that predicate, so rewriting
// stops there. The replacement is a closed Boolean constant, and therefore
// cannot be captured by any other binder.
func rewriteIntCaseCheckTerm(term Term, variable string, replacement BoolConst, state *checkState, depth int) (Term, error) {
	leave, enterErr := state.enterTerm(term)
	if enterErr != nil {
		return nil, enterErr
	}
	if leave != nil {
		defer leave()
	}
	if depth > checkMaxDepth {
		return nil, checkDepthError()
	}
	term, err := checkDereferenceTerm(term)
	if err != nil {
		return nil, err
	}
	if term == nil {
		return nil, fmt.Errorf("%w: nil term", ErrIllFormed)
	}

	matches, err := matchesIntCasePredicate(term, variable)
	if err != nil {
		return nil, err
	}
	if matches {
		return replacement, nil
	}

	switch t := term.(type) {
	case BoolConst, UnitConst, IntConst, Var:
		return t, nil
	case Fun:
		if t.Param == "" || t.Body == nil {
			return nil, fmt.Errorf("%w: malformed function", ErrIllFormed)
		}
		if t.Param == variable {
			return t, nil
		}
		body, err := rewriteIntCaseCheckTerm(t.Body, variable, replacement, state, depth+1)
		if err != nil {
			return nil, err
		}
		return Fun{Param: t.Param, ParamType: t.ParamType, ResultType: t.ResultType, Body: body}, nil
	case App:
		function, err := rewriteIntCaseCheckTerm(t.Function, variable, replacement, state, depth+1)
		if err != nil {
			return nil, err
		}
		argument, err := rewriteIntCaseCheckTerm(t.Argument, variable, replacement, state, depth+1)
		if err != nil {
			return nil, err
		}
		return App{Function: function, Argument: argument}, nil
	case If:
		condition, err := rewriteIntCaseCheckTerm(t.Condition, variable, replacement, state, depth+1)
		if err != nil {
			return nil, err
		}
		thenTerm, err := rewriteIntCaseCheckTerm(t.Then, variable, replacement, state, depth+1)
		if err != nil {
			return nil, err
		}
		elseTerm, err := rewriteIntCaseCheckTerm(t.Else, variable, replacement, state, depth+1)
		if err != nil {
			return nil, err
		}
		return If{Condition: condition, Then: thenTerm, Else: elseTerm}, nil
	case Lss:
		left, err := rewriteIntCaseCheckTerm(t.Left, variable, replacement, state, depth+1)
		if err != nil {
			return nil, err
		}
		right, err := rewriteIntCaseCheckTerm(t.Right, variable, replacement, state, depth+1)
		if err != nil {
			return nil, err
		}
		return Lss{Left: left, Right: right}, nil
	case Eq:
		left, err := rewriteIntCaseCheckTerm(t.Left, variable, replacement, state, depth+1)
		if err != nil {
			return nil, err
		}
		right, err := rewriteIntCaseCheckTerm(t.Right, variable, replacement, state, depth+1)
		if err != nil {
			return nil, err
		}
		return Eq{Left: left, Right: right}, nil
	case nil:
		return nil, fmt.Errorf("%w: nil term", ErrIllFormed)
	default:
		return nil, fmt.Errorf("%w: %T", ErrUnsupported, term)
	}
}

// matchesIntCasePredicate performs a shallow structural match after
// dereferencing value/pointer nodes. The complete surrounding term has already
// received its ordinary static check before this helper is used.
func matchesIntCasePredicate(term Term, variable string) (bool, error) {
	term, err := checkDereferenceTerm(term)
	if err != nil {
		return false, err
	}
	comparison, ok := term.(Lss)
	if !ok {
		return false, nil
	}
	left, err := checkDereferenceTerm(comparison.Left)
	if err != nil {
		return false, err
	}
	right, err := checkDereferenceTerm(comparison.Right)
	if err != nil {
		return false, err
	}
	leftVar, leftOK := left.(Var)
	rightConst, rightOK := right.(IntConst)
	return leftOK && rightOK && leftVar.Name == variable && rightConst.Value == 0, nil
}

// normalizeCheckTerm performs only the small, pure reductions needed by proof
// checking. It deliberately does not evaluate variables or call Eval.
func normalizeCheckTerm(term Term, state *checkState, depth int) (Term, error) {
	leave, enterErr := state.enterTerm(term)
	if enterErr != nil {
		return nil, enterErr
	}
	if leave != nil {
		defer leave()
	}
	if depth > checkMaxDepth {
		return nil, checkDepthError()
	}
	term, err := checkDereferenceTerm(term)
	if err != nil {
		return nil, err
	}
	if term == nil {
		return nil, fmt.Errorf("%w: nil term", ErrIllFormed)
	}

	switch t := term.(type) {
	case BoolConst, UnitConst, IntConst, Var:
		return t, nil
	case Fun:
		if t.Param == "" || t.Body == nil {
			return nil, fmt.Errorf("%w: malformed function", ErrIllFormed)
		}
		body, err := normalizeCheckTerm(t.Body, state, depth+1)
		if err != nil {
			return nil, err
		}
		return Fun{Param: t.Param, ParamType: t.ParamType, ResultType: t.ResultType, Body: body}, nil
	case App:
		function, err := normalizeCheckTerm(t.Function, state, depth+1)
		if err != nil {
			return nil, err
		}
		argument, err := normalizeCheckTerm(t.Argument, state, depth+1)
		if err != nil {
			return nil, err
		}
		if fun, ok := function.(Fun); ok {
			substituted, err := substituteCheckTerm(fun.Body, fun.Param, argument, state, depth+1)
			if err != nil {
				return nil, err
			}
			return normalizeCheckTerm(substituted, state, depth+1)
		}
		return App{Function: function, Argument: argument}, nil
	case If:
		condition, err := normalizeCheckTerm(t.Condition, state, depth+1)
		if err != nil {
			return nil, err
		}
		thenTerm, err := normalizeCheckTerm(t.Then, state, depth+1)
		if err != nil {
			return nil, err
		}
		elseTerm, err := normalizeCheckTerm(t.Else, state, depth+1)
		if err != nil {
			return nil, err
		}
		if boolean, ok := condition.(BoolConst); ok {
			if boolean.Value {
				return thenTerm, nil
			}
			return elseTerm, nil
		}
		return If{Condition: condition, Then: thenTerm, Else: elseTerm}, nil
	case Lss:
		left, err := normalizeCheckTerm(t.Left, state, depth+1)
		if err != nil {
			return nil, err
		}
		right, err := normalizeCheckTerm(t.Right, state, depth+1)
		if err != nil {
			return nil, err
		}
		if leftInt, ok := left.(IntConst); ok {
			if rightInt, ok := right.(IntConst); ok {
				return BoolConst{Value: leftInt.Value < rightInt.Value}, nil
			}
		}
		return Lss{Left: left, Right: right}, nil
	case Eq:
		left, err := normalizeCheckTerm(t.Left, state, depth+1)
		if err != nil {
			return nil, err
		}
		right, err := normalizeCheckTerm(t.Right, state, depth+1)
		if err != nil {
			return nil, err
		}
		if leftBool, ok := left.(BoolConst); ok {
			if rightBool, ok := right.(BoolConst); ok {
				return BoolConst{Value: leftBool.Value == rightBool.Value}, nil
			}
		}
		if _, ok := left.(UnitConst); ok {
			if _, ok := right.(UnitConst); ok {
				return BoolConst{Value: true}, nil
			}
		}
		return Eq{Left: left, Right: right}, nil
	case nil:
		return nil, fmt.Errorf("%w: nil term", ErrIllFormed)
	default:
		return nil, fmt.Errorf("%w: %T", ErrUnsupported, term)
	}
}

// checkTermsEqual compares normalized ASTs structurally. Value and pointer
// nodes have already been dereferenced by normalizeCheckTerm.
func checkTermsEqual(left, right Term, state *checkState, depth int) (bool, error) {
	leave, enterErr := state.enterTermPair(left, right)
	if enterErr != nil {
		return false, enterErr
	}
	if leave != nil {
		defer leave()
	}
	if depth > checkMaxDepth {
		return false, checkDepthError()
	}
	leftTerm, err := checkDereferenceTerm(left)
	if err != nil {
		return false, err
	}
	rightTerm, err := checkDereferenceTerm(right)
	if err != nil {
		return false, err
	}
	if leftTerm == nil || rightTerm == nil {
		return false, fmt.Errorf("%w: nil term in structural comparison", ErrIllFormed)
	}

	switch l := leftTerm.(type) {
	case BoolConst:
		r, ok := rightTerm.(BoolConst)
		return ok && l.Value == r.Value, nil
	case UnitConst:
		_, ok := rightTerm.(UnitConst)
		return ok, nil
	case IntConst:
		r, ok := rightTerm.(IntConst)
		return ok && l.Value == r.Value, nil
	case Var:
		r, ok := rightTerm.(Var)
		return ok && l.Name == r.Name, nil
	case Fun:
		r, ok := rightTerm.(Fun)
		if !ok || l.Param != r.Param {
			return false, nil
		}
		paramTypesEqual, err := checkTypesEqual(l.ParamType, r.ParamType, state, depth+1)
		if err != nil {
			return false, err
		}
		if !paramTypesEqual {
			return false, nil
		}
		resultTypesEqual, err := checkTypesEqual(l.ResultType, r.ResultType, state, depth+1)
		if err != nil {
			return false, err
		}
		if !resultTypesEqual {
			return false, nil
		}
		return checkTermsEqual(l.Body, r.Body, state, depth+1)
	case App:
		r, ok := rightTerm.(App)
		if !ok {
			return false, nil
		}
		functionsEqual, err := checkTermsEqual(l.Function, r.Function, state, depth+1)
		if err != nil || !functionsEqual {
			return functionsEqual, err
		}
		return checkTermsEqual(l.Argument, r.Argument, state, depth+1)
	case If:
		r, ok := rightTerm.(If)
		if !ok {
			return false, nil
		}
		conditionsEqual, err := checkTermsEqual(l.Condition, r.Condition, state, depth+1)
		if err != nil || !conditionsEqual {
			return conditionsEqual, err
		}
		thensEqual, err := checkTermsEqual(l.Then, r.Then, state, depth+1)
		if err != nil || !thensEqual {
			return thensEqual, err
		}
		return checkTermsEqual(l.Else, r.Else, state, depth+1)
	case Lss:
		r, ok := rightTerm.(Lss)
		if !ok {
			return false, nil
		}
		leftsEqual, err := checkTermsEqual(l.Left, r.Left, state, depth+1)
		if err != nil || !leftsEqual {
			return leftsEqual, err
		}
		return checkTermsEqual(l.Right, r.Right, state, depth+1)
	case Eq:
		r, ok := rightTerm.(Eq)
		if !ok {
			return false, nil
		}
		leftsEqual, err := checkTermsEqual(l.Left, r.Left, state, depth+1)
		if err != nil || !leftsEqual {
			return leftsEqual, err
		}
		return checkTermsEqual(l.Right, r.Right, state, depth+1)
	case nil:
		return false, fmt.Errorf("%w: nil term in structural comparison", ErrIllFormed)
	default:
		return false, fmt.Errorf("%w: %T", ErrUnsupported, left)
	}
}

// checkCollectVars returns either free variables (freeOnly) or all variable
// names, including binders. Function parameters are removed from the free set.
func checkCollectVars(term Term, state *checkState, depth int, freeOnly bool) (map[string]struct{}, error) {
	leave, enterErr := state.enterTerm(term)
	if enterErr != nil {
		return nil, enterErr
	}
	if leave != nil {
		defer leave()
	}
	if depth > checkMaxDepth {
		return nil, checkDepthError()
	}
	term, err := checkDereferenceTerm(term)
	if err != nil {
		return nil, err
	}
	if term == nil {
		return nil, fmt.Errorf("%w: nil term", ErrIllFormed)
	}

	result := make(map[string]struct{})
	switch t := term.(type) {
	case BoolConst, UnitConst, IntConst:
		return result, nil
	case Var:
		if t.Name == "" {
			return nil, fmt.Errorf("%w: empty variable name", ErrIllFormed)
		}
		result[t.Name] = struct{}{}
		return result, nil
	case Fun:
		if t.Param == "" || t.Body == nil {
			return nil, fmt.Errorf("%w: malformed function", ErrIllFormed)
		}
		bodyVars, err := checkCollectVars(t.Body, state, depth+1, freeOnly)
		if err != nil {
			return nil, err
		}
		if freeOnly {
			delete(bodyVars, t.Param)
		} else {
			bodyVars[t.Param] = struct{}{}
		}
		return bodyVars, nil
	case App:
		functionVars, err := checkCollectVars(t.Function, state, depth+1, freeOnly)
		if err != nil {
			return nil, err
		}
		argumentVars, err := checkCollectVars(t.Argument, state, depth+1, freeOnly)
		if err != nil {
			return nil, err
		}
		for name := range argumentVars {
			functionVars[name] = struct{}{}
		}
		return functionVars, nil
	case If:
		conditionVars, err := checkCollectVars(t.Condition, state, depth+1, freeOnly)
		if err != nil {
			return nil, err
		}
		thenVars, err := checkCollectVars(t.Then, state, depth+1, freeOnly)
		if err != nil {
			return nil, err
		}
		elseVars, err := checkCollectVars(t.Else, state, depth+1, freeOnly)
		if err != nil {
			return nil, err
		}
		for name := range thenVars {
			conditionVars[name] = struct{}{}
		}
		for name := range elseVars {
			conditionVars[name] = struct{}{}
		}
		return conditionVars, nil
	case Lss:
		leftVars, err := checkCollectVars(t.Left, state, depth+1, freeOnly)
		if err != nil {
			return nil, err
		}
		rightVars, err := checkCollectVars(t.Right, state, depth+1, freeOnly)
		if err != nil {
			return nil, err
		}
		for name := range rightVars {
			leftVars[name] = struct{}{}
		}
		return leftVars, nil
	case Eq:
		leftVars, err := checkCollectVars(t.Left, state, depth+1, freeOnly)
		if err != nil {
			return nil, err
		}
		rightVars, err := checkCollectVars(t.Right, state, depth+1, freeOnly)
		if err != nil {
			return nil, err
		}
		for name := range rightVars {
			leftVars[name] = struct{}{}
		}
		return leftVars, nil
	case nil:
		return nil, fmt.Errorf("%w: nil term", ErrIllFormed)
	default:
		return nil, fmt.Errorf("%w: %T", ErrUnsupported, term)
	}
}

type checkSubstitution struct {
	state           *checkState
	target          string
	replacement     Term
	replacementFree map[string]struct{}
	replacementAll  map[string]struct{}
	nextFresh       int
}

// substituteCheckTerm performs one-pass, capture-avoiding substitution. If a
// binder would capture a free replacement variable, it is alpha-renamed first.
func substituteCheckTerm(term Term, target string, replacement Term, state *checkState, depth int) (Term, error) {
	if depth > checkMaxDepth {
		return nil, checkDepthError()
	}
	if target == "" {
		return nil, fmt.Errorf("%w: empty substitution variable", ErrIllFormed)
	}
	replacementFree, err := checkCollectVars(replacement, state, 0, true)
	if err != nil {
		return nil, err
	}
	replacementAll, err := checkCollectVars(replacement, state, 0, false)
	if err != nil {
		return nil, err
	}
	substitution := checkSubstitution{
		state:           state,
		target:          target,
		replacement:     replacement,
		replacementFree: replacementFree,
		replacementAll:  replacementAll,
	}
	return substitution.substitute(term, depth)
}

func (s *checkSubstitution) substitute(term Term, depth int) (Term, error) {
	leave, enterErr := s.state.enterTerm(term)
	if enterErr != nil {
		return nil, enterErr
	}
	if leave != nil {
		defer leave()
	}
	if depth > checkMaxDepth {
		return nil, checkDepthError()
	}
	term, err := checkDereferenceTerm(term)
	if err != nil {
		return nil, err
	}
	if term == nil {
		return nil, fmt.Errorf("%w: nil term", ErrIllFormed)
	}

	switch t := term.(type) {
	case BoolConst, UnitConst, IntConst:
		return t, nil
	case Var:
		if t.Name == "" {
			return nil, fmt.Errorf("%w: empty variable name", ErrIllFormed)
		}
		if t.Name == s.target {
			return s.replacement, nil
		}
		return t, nil
	case Fun:
		if t.Param == "" || t.Body == nil {
			return nil, fmt.Errorf("%w: malformed function", ErrIllFormed)
		}
		if t.Param == s.target {
			return t, nil
		}
		bodyFree, err := checkCollectVars(t.Body, s.state, depth+1, true)
		if err != nil {
			return nil, err
		}
		if _, occursFree := bodyFree[s.target]; !occursFree {
			return t, nil
		}

		param := t.Param
		body := t.Body
		if _, wouldCapture := s.replacementFree[param]; wouldCapture {
			used := make(map[string]struct{}, len(s.replacementAll)+1)
			bodyAll, err := checkCollectVars(body, s.state, depth+1, false)
			if err != nil {
				return nil, err
			}
			for name := range bodyAll {
				used[name] = struct{}{}
			}
			for name := range s.replacementAll {
				used[name] = struct{}{}
			}
			used[s.target] = struct{}{}
			used[param] = struct{}{}
			fresh := s.freshName(param, used)
			renamed, err := renameCheckBound(body, param, fresh, s.state, depth+1)
			if err != nil {
				return nil, err
			}
			param = fresh
			body = renamed
		}
		newBody, err := s.substitute(body, depth+1)
		if err != nil {
			return nil, err
		}
		return Fun{Param: param, ParamType: t.ParamType, ResultType: t.ResultType, Body: newBody}, nil
	case App:
		function, err := s.substitute(t.Function, depth+1)
		if err != nil {
			return nil, err
		}
		argument, err := s.substitute(t.Argument, depth+1)
		if err != nil {
			return nil, err
		}
		return App{Function: function, Argument: argument}, nil
	case If:
		condition, err := s.substitute(t.Condition, depth+1)
		if err != nil {
			return nil, err
		}
		thenTerm, err := s.substitute(t.Then, depth+1)
		if err != nil {
			return nil, err
		}
		elseTerm, err := s.substitute(t.Else, depth+1)
		if err != nil {
			return nil, err
		}
		return If{Condition: condition, Then: thenTerm, Else: elseTerm}, nil
	case Lss:
		left, err := s.substitute(t.Left, depth+1)
		if err != nil {
			return nil, err
		}
		right, err := s.substitute(t.Right, depth+1)
		if err != nil {
			return nil, err
		}
		return Lss{Left: left, Right: right}, nil
	case Eq:
		left, err := s.substitute(t.Left, depth+1)
		if err != nil {
			return nil, err
		}
		right, err := s.substitute(t.Right, depth+1)
		if err != nil {
			return nil, err
		}
		return Eq{Left: left, Right: right}, nil
	case nil:
		return nil, fmt.Errorf("%w: nil term", ErrIllFormed)
	default:
		return nil, fmt.Errorf("%w: %T", ErrUnsupported, term)
	}
}

func (s *checkSubstitution) freshName(base string, used map[string]struct{}) string {
	for {
		s.nextFresh++
		name := fmt.Sprintf("%s$fresh%d", base, s.nextFresh)
		if _, exists := used[name]; !exists {
			used[name] = struct{}{}
			return name
		}
	}
}

// renameCheckBound renames occurrences bound by an enclosing function
// parameter, stopping at nested functions that shadow that parameter.
func renameCheckBound(term Term, oldName, newName string, state *checkState, depth int) (Term, error) {
	leave, enterErr := state.enterTerm(term)
	if enterErr != nil {
		return nil, enterErr
	}
	if leave != nil {
		defer leave()
	}
	if depth > checkMaxDepth {
		return nil, checkDepthError()
	}
	term, err := checkDereferenceTerm(term)
	if err != nil {
		return nil, err
	}
	if term == nil {
		return nil, fmt.Errorf("%w: nil term", ErrIllFormed)
	}

	switch t := term.(type) {
	case BoolConst, UnitConst, IntConst:
		return t, nil
	case Var:
		if t.Name == "" {
			return nil, fmt.Errorf("%w: empty variable name", ErrIllFormed)
		}
		if t.Name == oldName {
			return Var{Name: newName}, nil
		}
		return t, nil
	case Fun:
		if t.Param == "" || t.Body == nil {
			return nil, fmt.Errorf("%w: malformed function", ErrIllFormed)
		}
		if t.Param == oldName {
			return t, nil
		}
		body, err := renameCheckBound(t.Body, oldName, newName, state, depth+1)
		if err != nil {
			return nil, err
		}
		return Fun{Param: t.Param, ParamType: t.ParamType, ResultType: t.ResultType, Body: body}, nil
	case App:
		function, err := renameCheckBound(t.Function, oldName, newName, state, depth+1)
		if err != nil {
			return nil, err
		}
		argument, err := renameCheckBound(t.Argument, oldName, newName, state, depth+1)
		if err != nil {
			return nil, err
		}
		return App{Function: function, Argument: argument}, nil
	case If:
		condition, err := renameCheckBound(t.Condition, oldName, newName, state, depth+1)
		if err != nil {
			return nil, err
		}
		thenTerm, err := renameCheckBound(t.Then, oldName, newName, state, depth+1)
		if err != nil {
			return nil, err
		}
		elseTerm, err := renameCheckBound(t.Else, oldName, newName, state, depth+1)
		if err != nil {
			return nil, err
		}
		return If{Condition: condition, Then: thenTerm, Else: elseTerm}, nil
	case Lss:
		left, err := renameCheckBound(t.Left, oldName, newName, state, depth+1)
		if err != nil {
			return nil, err
		}
		right, err := renameCheckBound(t.Right, oldName, newName, state, depth+1)
		if err != nil {
			return nil, err
		}
		return Lss{Left: left, Right: right}, nil
	case Eq:
		left, err := renameCheckBound(t.Left, oldName, newName, state, depth+1)
		if err != nil {
			return nil, err
		}
		right, err := renameCheckBound(t.Right, oldName, newName, state, depth+1)
		if err != nil {
			return nil, err
		}
		return Eq{Left: left, Right: right}, nil
	case nil:
		return nil, fmt.Errorf("%w: nil term", ErrIllFormed)
	default:
		return nil, fmt.Errorf("%w: %T", ErrUnsupported, term)
	}
}
