package ssaextract

import (
	"encoding/hex"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"sort"

	"github.com/DustinEwan/GoTT/internal/ir"
	fsmproof "github.com/DustinEwan/GoTT/internal/proofs/fsm"
	guardproof "github.com/DustinEwan/GoTT/internal/proofs/guard"
	"github.com/DustinEwan/GoTT/internal/tt"
)

var (
	// ErrUnsupported reports an operation or CFG outside the pure, acyclic
	// Boolean subset accepted by Translate, or an unsupported source parameter
	// declaration.
	ErrUnsupported = errors.New("ssaextract: unsupported refinement")
	// ErrIdentity reports a mismatch with the source-identified entrypoint.
	ErrIdentity = errors.New("ssaextract: entrypoint identity mismatch")
	// ErrMapping reports an incomplete, inconsistent, or unproved mapping.
	ErrMapping = errors.New("ssaextract: invalid refinement mapping")
)

// ParameterBinding associates an IR parameter with its core-language name.
// Bindings are in function-signature order.
type ParameterBinding struct {
	Value ir.ValueID
	Name  string
}

// Entrypoint is the source-identified function and parameter environment for
// a refinement certificate.
type Entrypoint struct {
	PackagePath string
	Name        string
	ID          string
	Signature   ir.Signature
	Source      ir.SourceFile
	Position    ir.SourcePos
	Params      []ParameterBinding
}

// ValueMapping is a certified core term for one IR value on one path.
type ValueMapping struct {
	Term  tt.Term
	Proof tt.Proof
}

// BlockMapping certifies one entry-to-block path. Values contains exactly the
// parameters, constants, and values defined on that path and available at the
// block. True and False correspond to successor indices zero and one; Next is
// used by OpJump.
type BlockMapping struct {
	Block  ir.BlockID
	Pred   ir.BlockID
	Values map[ir.ValueID]ValueMapping
	Term   tt.Term
	Proof  tt.Proof
	True   *BlockMapping
	False  *BlockMapping
	Next   *BlockMapping
}

// Mapping is a complete path-specific certificate for an entrypoint.
type Mapping struct {
	Entry Entrypoint
	Root  *BlockMapping
}

// Property states the expected Boolean term and its certificate.
type Property struct {
	Expected tt.Term
	Proof    tt.Proof
}

const (
	guardPackagePath = "github.com/DustinEwan/GoTT/examples/guard"
	guardFunctionID  = guardPackagePath + ".Allow"
	// guardSourceSHA256 is staleness metadata for the pinned production source;
	// it is not part of the proof.
	guardSourceSHA256 = "57404b6b6c8e6c9b570c66631876a817b72ad858c736c877df14e1569326dc47"

	fsmPackagePath = "github.com/DustinEwan/GoTT/examples/fsm"
	fsmFunctionID  = fsmPackagePath + ".Step"
	// fsmSourceSHA256 is staleness metadata for the pinned production source;
	// it is not part of the proof.
	fsmSourceSHA256 = "4309f34842f2bcd198bc0207386e7821928dc7b41aabea356e121feaad2557e4"
)

// Translate constructs a path-specific certificate for a pure, single-
// function, acyclic Boolean CFG. Parameters and constants must be Bool, and
// the function must have exactly one Bool result. The translation TCB is the
// structural IR checks and tt.CheckProof calls made here; it is not a general
// or whole-program verification. Source hashes are staleness/consistency
// metadata used for explicit production pinning, not authentication or
// correctness proofs.
func Translate(fn *ir.Function, params []ParameterBinding) (*Mapping, error) {
	translator, err := newRefinementTranslator(fn, params)
	if err != nil {
		return nil, err
	}
	root, err := translator.translateBlock(fn.Entry, nil, translator.initialValues)
	if err != nil {
		return nil, fmt.Errorf("ssaextract: translate function %q: %w", fn.ID, err)
	}
	return &Mapping{
		Entry: entrypointForFunction(fn, params),
		Root:  root,
	}, nil
}

// CheckRefinement independently checks the supplied certificate against fresh
// translation rules and then checks property with tt.CheckProof. Generic
// refinement requires complete, consistent source-backed identity metadata and
// has no synthetic-IR exception. Production Next, Reset, Step, Toggle, and
// Allow inputs are structurally dispatched to CheckTodoNextRefinement,
// CheckTodoResetRefinement, CheckFSMRefinement, CheckBranchRefinement, and
// CheckAllowRefinement, respectively. Those pinned checkers parse the production
// source, verify the declaration and exact extracted CFG, and require the
// independent pinned root and property. The TCB is limited to this pure,
// single-function, acyclic Boolean subset; this is not general or whole-program
// verification. Source hashes are staleness/consistency metadata used for
// explicit production pinning, not authentication or correctness proofs.
func CheckRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error {
	return checkRefinement(fn, want, mapping, property, false)
}

// CheckSyntheticRefinement independently checks a certificate. Metadata-present
// inputs use complete, consistent source-backed generic validation after
// production dispatch. The additional synthetic exception applies only when all
// function, entrypoint, value, and instruction source/position metadata are
// completely zero, the shape is genuinely different and non-production, and no
// production identity, production source path, or canonical production-like
// Next, Step, Toggle, or Allow shape selects a pinned checker. Reset is not a
// shape-only sentinel because its graph collides with Allow. A proven
// self-root/ProofRefl certificate may be accepted on a non-production path,
// but it is not production evidence. Production inputs are structurally dispatched
// to the Todo, FSM, Branch, and Allow pinned checkers just as they are by
// CheckRefinement; this API is not a substitute for the explicit pinned
// APIs. Source hashes are staleness/consistency metadata for explicit production
// pinning, not authentication or correctness proofs.
func CheckSyntheticRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error {
	return checkRefinement(fn, want, mapping, property, true)
}

type refinementSourceResolver func() (string, error)

func checkRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property, allowSynthetic bool) error {
	return checkRefinementWithResolvers(fn, want, mapping, property, allowSynthetic, resolveFSMSource, resolveGuardSource, resolveBranchSource, resolveTodoSource)
}

// The optional resolver list retains the existing branch-only internal test
// calling convention. The first optional resolver replaces the branch resolver
// and the second replaces the Todo resolver; omitted resolvers use production
// sources. This keeps resolver-injected dispatch fail-closed for every pinned
// family without changing the exported API.
func checkRefinementWithResolvers(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property, allowSynthetic bool, fsmResolver, guardResolver refinementSourceResolver, resolvers ...refinementSourceResolver) error {
	branchResolver := resolveBranchSource
	todoResolver := resolveTodoSource
	if len(resolvers) != 0 {
		branchResolver = resolvers[0]
	}
	if len(resolvers) > 1 {
		todoResolver = resolvers[1]
	}
	if err := preflightRefinementFunction(fn); err != nil {
		return err
	}
	if mapping == nil {
		return fmt.Errorf("%w: nil mapping", ErrMapping)
	}
	// A reachable cycle is never accepted by the metadata-free synthetic
	// exception. checkAcyclicReachableCFG also reports unreachable blocks as
	// ErrMapping; leave that case to the pinned/generic validators so an extra
	// unreachable block cannot change production-shape dispatch.
	if err := checkAcyclicReachableCFG(fn); err != nil && errors.Is(err, ErrUnsupported) {
		return err
	}
	// In the metadata-free synthetic case, defer fallback until all shape and
	// identity dispatch choices have had a chance to select a pinned checker.
	// Otherwise an earlier nonmatching shape could hide a later production shape
	// behind an unreachable-block ErrMapping.
	deferSyntheticFallback := allowSynthetic && !hasRefinementSourceMetadata(fn, want, mapping.Entry)
	// Todo dispatch precedes Guard: Reset has exactly the Allow role graph,
	// while Next has a dedicated shape sentinel for erased provenance. Any
	// retained Todo identity or core.go path therefore cannot fall through to
	// Guard, generic validation, or the synthetic exception.
	checkTodo, err := shouldCheckTodoRefinementWithResolverAndFallback(fn, want, mapping, allowSynthetic, todoResolver, deferSyntheticFallback)
	if err != nil {
		return err
	}
	if checkTodo {
		return checkTodoRefinementWithResolver(fn, want, mapping, property, todoResolver)
	}

	// Production FSM dispatch is deliberately shared by the generic and
	// synthetic APIs. In particular, synthetic IR must not turn a source-backed
	// FSM certificate into a caller-selected self-property proof.
	checkFSM, err := shouldCheckFSMRefinementWithResolverAndFallback(fn, want, mapping, allowSynthetic, fsmResolver, deferSyntheticFallback)
	if err != nil {
		return err
	}
	if checkFSM {
		return checkFSMRefinementWithResolver(fn, want, mapping, property, fsmResolver)
	}
	checkGuard, err := shouldCheckGuardRefinementWithResolverAndFallback(fn, want, mapping, allowSynthetic, guardResolver, deferSyntheticFallback)
	if err != nil {
		return err
	}
	if checkGuard {
		return checkGuardRefinementWithResolver(fn, want, mapping, property, guardResolver)
	}
	checkBranch, err := shouldCheckBranchRefinementWithResolverAndFallback(fn, want, mapping, allowSynthetic, branchResolver, deferSyntheticFallback)
	if err != nil {
		return err
	}
	if checkBranch {
		return checkBranchRefinementWithResolver(fn, want, mapping, property, branchResolver)
	}
	if deferSyntheticFallback {
		// This is the only metadata-free synthetic exit. Propagate every CFG
		// error, including unreachable blocks and unreachable cycles, before the
		// generic certificate checker can accept a self-property.
		if err := checkAcyclicReachableCFG(fn); err != nil {
			return err
		}
	}
	if err := validateGenericSourceIdentity(fn, want, mapping.Entry, allowSynthetic); err != nil {
		return err
	}
	if !functionMatchesEntrypoint(fn, want) {
		return fmt.Errorf("%w: function and want entrypoint differ", ErrIdentity)
	}
	if !equalEntrypoint(mapping.Entry, want) {
		return fmt.Errorf("%w: mapping entrypoint differs from want", ErrMapping)
	}
	if mapping.Root == nil {
		return fmt.Errorf("%w: nil root", ErrMapping)
	}

	checker, err := newCertificateChecker(fn, want.Params)
	if err != nil {
		return err
	}
	if err := checker.checkRoot(mapping.Root); err != nil {
		return err
	}
	return checkProperty(checker.ttEnv, mapping.Root.Term, property)
}

// CheckAllowRefinement checks a certificate only against the pinned production
// Allow function. It deliberately has no generic refinement dispatch: the
// pinned checker prevalidates the IR before inspecting source or traversing the
// CFG, so callers cannot bypass the Allow checks by changing identities.
func CheckAllowRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error {
	return checkGuardRefinement(fn, want, mapping, property)
}

// CheckFSMRefinement checks a certificate only against the pinned production
// Step function. It always invokes the pinned source, identity, CFG, root, and
// property checks; callers cannot select a generic or synthetic path by
// changing identity metadata. The required property is independently
// StepTerm plus TransitionProof, never mapping.Root.Term plus ProofRefl.
func CheckFSMRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error {
	return checkFSMRefinement(fn, want, mapping, property)
}

type valueDefinition struct {
	block       *ir.Block
	instruction *ir.Instruction
}

type refinementTranslator struct {
	fn            *ir.Function
	values        map[ir.ValueID]*ir.Value
	definitions   map[*ir.Value]valueDefinition
	parameters    map[ir.ValueID]ParameterBinding
	ttEnv         tt.TypeEnv
	initialValues map[ir.ValueID]ValueMapping
	path          map[*ir.Block]bool
}

type refinementMetadata struct {
	values      map[ir.ValueID]*ir.Value
	definitions map[*ir.Value]valueDefinition
	parameters  map[ir.ValueID]ParameterBinding
	ttEnv       tt.TypeEnv
}

// prepareRefinementMetadata validates the IR and parameter environment without
// constructing any core terms. Certificate checking uses this metadata with
// its own rule verifier rather than reusing Translate's expected terms.
func prepareRefinementMetadata(fn *ir.Function, params []ParameterBinding) (*refinementMetadata, error) {
	if err := preflightRefinementFunction(fn); err != nil {
		return nil, err
	}
	if len(fn.Signature.Results) != 1 || fn.Signature.Results[0] != ir.TypeBool {
		return nil, fmt.Errorf("%w: function must have exactly one Bool result", ErrUnsupported)
	}
	for i, typ := range fn.Signature.Params {
		if typ != ir.TypeBool {
			return nil, fmt.Errorf("%w: parameter %d has type %s", ErrUnsupported, i, typ)
		}
	}
	for _, value := range fn.Values {
		if value.Type != ir.TypeBool {
			return nil, fmt.Errorf("%w: value %q has type %s", ErrUnsupported, value.ID, value.Type)
		}
	}

	orderedParameters := functionParameters(fn)
	if len(orderedParameters) != len(fn.Signature.Params) {
		return nil, fmt.Errorf("%w: parameter values do not match signature", ErrMapping)
	}
	if len(params) != len(orderedParameters) {
		return nil, fmt.Errorf("%w: got %d parameter bindings, want %d", ErrMapping, len(params), len(orderedParameters))
	}
	parameters := make(map[ir.ValueID]ParameterBinding, len(params))
	ttEnv := make(tt.TypeEnv, len(params))
	names := make(map[string]struct{}, len(params))
	for i, binding := range params {
		if binding.Name == "" {
			return nil, fmt.Errorf("%w: parameter %d has an empty name", ErrMapping, i)
		}
		if _, exists := names[binding.Name]; exists {
			return nil, fmt.Errorf("%w: duplicate parameter name %q", ErrMapping, binding.Name)
		}
		if binding.Value != orderedParameters[i].ID {
			return nil, fmt.Errorf("%w: parameter %d binding %q is not in signature order", ErrMapping, i, binding.Value)
		}
		names[binding.Name] = struct{}{}
		parameters[binding.Value] = binding
		ttEnv[binding.Name] = tt.BoolType()
	}

	if err := checkAcyclicReachableCFG(fn); err != nil {
		return nil, err
	}
	definitions, err := indexValueDefinitions(fn)
	if err != nil {
		return nil, err
	}
	values := make(map[ir.ValueID]*ir.Value, len(fn.Values))
	for _, value := range fn.Values {
		values[value.ID] = value
	}
	return &refinementMetadata{
		values:      values,
		definitions: definitions,
		parameters:  parameters,
		ttEnv:       ttEnv,
	}, nil
}

func newRefinementTranslator(fn *ir.Function, params []ParameterBinding) (*refinementTranslator, error) {
	metadata, err := prepareRefinementMetadata(fn, params)
	if err != nil {
		return nil, err
	}
	translator := &refinementTranslator{
		fn:            fn,
		values:        metadata.values,
		definitions:   metadata.definitions,
		parameters:    metadata.parameters,
		ttEnv:         metadata.ttEnv,
		initialValues: make(map[ir.ValueID]ValueMapping),
		path:          make(map[*ir.Block]bool),
	}
	for _, value := range fn.Values {
		var term tt.Term
		switch value.Kind {
		case ir.ValueParameter:
			term = tt.Var{Name: metadata.parameters[value.ID].Name}
		case ir.ValueConstant:
			if value.Constant == nil || value.Constant.Type != ir.TypeBool {
				return nil, fmt.Errorf("%w: Boolean constant %q has malformed payload", ErrMapping, value.ID)
			}
			term = tt.BoolConst{Value: value.Constant.Bool}
		default:
			continue
		}
		mapping, err := certifiedValueMapping(translator.ttEnv, term, term)
		if err != nil {
			return nil, fmt.Errorf("%w: value %q: %v", ErrMapping, value.ID, err)
		}
		translator.initialValues[value.ID] = mapping
	}
	return translator, nil
}

func (t *refinementTranslator) translateBlock(block, pred *ir.Block, inherited map[ir.ValueID]ValueMapping) (*BlockMapping, error) {
	if t.path[block] {
		return nil, fmt.Errorf("%w: cycle or back edge at block %q", ErrUnsupported, block.ID)
	}
	t.path[block] = true
	defer delete(t.path, block)

	if len(block.Instructions) == 0 {
		return nil, fmt.Errorf("%w: block %q is empty", ErrMapping, block.ID)
	}
	values := cloneValueMappings(inherited)
	result := &BlockMapping{Block: block.ID, Values: values}
	if pred != nil {
		result.Pred = pred.ID
	}

	seenNonPhi := false
	last := len(block.Instructions) - 1
	for i, instruction := range block.Instructions {
		if i == last {
			switch instruction.Op {
			case ir.OpBranch, ir.OpJump, ir.OpReturn:
				return t.translateTerminator(block, pred, instruction, values, result)
			case ir.OpPhi, ir.OpAnd, ir.OpOr, ir.OpXor, ir.OpNot, ir.OpEq, ir.OpNe:
				return nil, fmt.Errorf("%w: block %q has no terminator", ErrMapping, block.ID)
			default:
				return nil, fmt.Errorf("%w: block %q has unknown operation %q", ErrUnsupported, block.ID, instruction.Op)
			}
		}

		switch instruction.Op {
		case ir.OpPhi:
			if seenNonPhi {
				return nil, fmt.Errorf("%w: block %q has a phi after a non-phi instruction", ErrMapping, block.ID)
			}
			if err := t.translatePhi(instruction, pred, values); err != nil {
				return nil, err
			}
		case ir.OpAnd, ir.OpOr, ir.OpXor, ir.OpNot, ir.OpEq, ir.OpNe:
			seenNonPhi = true
			if err := t.translatePure(instruction, values); err != nil {
				return nil, err
			}
		case ir.OpBranch, ir.OpJump, ir.OpReturn:
			return nil, fmt.Errorf("%w: block %q has a terminator before its final instruction", ErrMapping, block.ID)
		default:
			return nil, fmt.Errorf("%w: block %q has unknown operation %q", ErrUnsupported, block.ID, instruction.Op)
		}
	}
	return nil, fmt.Errorf("%w: block %q has no terminator", ErrMapping, block.ID)
}

func (t *refinementTranslator) translatePure(instruction *ir.Instruction, values map[ir.ValueID]ValueMapping) error {
	var left, right tt.Term
	var err error
	switch instruction.Op {
	case ir.OpNot:
		if len(instruction.Operands) != 1 {
			return fmt.Errorf("%w: not has %d operands, want 1", ErrMapping, len(instruction.Operands))
		}
		left, err = t.operandTerm(values, instruction.Operands[0])
		if err != nil {
			return err
		}
	case ir.OpAnd, ir.OpOr, ir.OpXor, ir.OpEq, ir.OpNe:
		if len(instruction.Operands) != 2 {
			return fmt.Errorf("%w: %s has %d operands, want 2", ErrMapping, instruction.Op, len(instruction.Operands))
		}
		left, err = t.operandTerm(values, instruction.Operands[0])
		if err != nil {
			return err
		}
		right, err = t.operandTerm(values, instruction.Operands[1])
		if err != nil {
			return err
		}
	default:
		return fmt.Errorf("%w: operation %q is not pure", ErrUnsupported, instruction.Op)
	}

	var rhs tt.Term
	switch instruction.Op {
	case ir.OpAnd:
		rhs = tt.If{Condition: left, Then: right, Else: tt.BoolConst{Value: false}}
	case ir.OpOr:
		rhs = tt.If{Condition: left, Then: tt.BoolConst{Value: true}, Else: right}
	case ir.OpXor:
		rhs = tt.If{Condition: left, Then: tt.If{Condition: right, Then: tt.BoolConst{Value: false}, Else: tt.BoolConst{Value: true}}, Else: right}
	case ir.OpNot:
		rhs = tt.If{Condition: left, Then: tt.BoolConst{Value: false}, Else: tt.BoolConst{Value: true}}
	case ir.OpEq:
		rhs = tt.Eq{Left: left, Right: right}
	case ir.OpNe:
		rhs = tt.If{Condition: tt.Eq{Left: left, Right: right}, Then: tt.BoolConst{Value: false}, Else: tt.BoolConst{Value: true}}
	default:
		return fmt.Errorf("%w: operation %q", ErrUnsupported, instruction.Op)
	}
	mapping, err := certifiedValueMapping(t.ttEnv, rhs, rhs)
	if err != nil {
		return fmt.Errorf("%w: value %q: %v", ErrMapping, instruction.Result.ID, err)
	}
	values[instruction.Result.ID] = mapping
	return nil
}

func (t *refinementTranslator) translatePhi(instruction *ir.Instruction, pred *ir.Block, values map[ir.ValueID]ValueMapping) error {
	if len(instruction.Operands) != 0 {
		return fmt.Errorf("%w: phi has ordinary operands", ErrMapping)
	}
	if pred == nil {
		return fmt.Errorf("%w: entry phi has no path predecessor", ErrMapping)
	}
	var selected *ir.PhiInput
	for i := range instruction.Phi.Inputs {
		input := &instruction.Phi.Inputs[i]
		if input.Block != pred {
			continue
		}
		if selected != nil {
			return fmt.Errorf("%w: phi %q has duplicate inputs for predecessor %q", ErrMapping, instruction.Result.ID, pred.ID)
		}
		selected = input
	}
	if selected == nil {
		return fmt.Errorf("%w: phi %q has no input for predecessor %q", ErrMapping, instruction.Result.ID, pred.ID)
	}
	term, err := t.operandTerm(values, selected.Value)
	if err != nil {
		return fmt.Errorf("%w: phi %q selected input is unavailable: %v", ErrMapping, instruction.Result.ID, err)
	}
	mapping, err := certifiedValueMapping(t.ttEnv, term, term)
	if err != nil {
		return fmt.Errorf("%w: phi %q: %v", ErrMapping, instruction.Result.ID, err)
	}
	values[instruction.Result.ID] = mapping
	return nil
}

func (t *refinementTranslator) translateTerminator(block, pred *ir.Block, instruction *ir.Instruction, values map[ir.ValueID]ValueMapping, result *BlockMapping) (*BlockMapping, error) {
	if instruction.Result != nil {
		return nil, fmt.Errorf("%w: terminator in block %q has a result", ErrMapping, block.ID)
	}
	var rhs tt.Term
	switch instruction.Op {
	case ir.OpBranch:
		if len(instruction.Operands) != 1 {
			return nil, fmt.Errorf("%w: branch has %d operands, want 1", ErrMapping, len(instruction.Operands))
		}
		if len(block.Successors) != 2 {
			return nil, fmt.Errorf("%w: branch block %q has %d successors, want 2", ErrMapping, block.ID, len(block.Successors))
		}
		condition, err := t.operandTerm(values, instruction.Operands[0])
		if err != nil {
			return nil, err
		}
		trueMapping, err := t.translateBlock(block.Successors[0], block, cloneValueMappings(values))
		if err != nil {
			return nil, err
		}
		falseMapping, err := t.translateBlock(block.Successors[1], block, cloneValueMappings(values))
		if err != nil {
			return nil, err
		}
		result.True = trueMapping
		result.False = falseMapping
		rhs = tt.If{Condition: condition, Then: trueMapping.Term, Else: falseMapping.Term}
	case ir.OpJump:
		if len(instruction.Operands) != 0 {
			return nil, fmt.Errorf("%w: jump has operands", ErrMapping)
		}
		if len(block.Successors) != 1 {
			return nil, fmt.Errorf("%w: jump block %q has %d successors, want 1", ErrMapping, block.ID, len(block.Successors))
		}
		next, err := t.translateBlock(block.Successors[0], block, cloneValueMappings(values))
		if err != nil {
			return nil, err
		}
		result.Next = next
		rhs = next.Term
	case ir.OpReturn:
		if len(block.Successors) != 0 {
			return nil, fmt.Errorf("%w: return block %q has successors", ErrMapping, block.ID)
		}
		if len(instruction.Operands) != 1 {
			return nil, fmt.Errorf("%w: return has %d operands, want 1", ErrMapping, len(instruction.Operands))
		}
		term, err := t.operandTerm(values, instruction.Operands[0])
		if err != nil {
			return nil, err
		}
		rhs = term
	default:
		return nil, fmt.Errorf("%w: operation %q is not a terminator", ErrUnsupported, instruction.Op)
	}

	proof := tt.Proof{Kind: tt.ProofRefl}
	if err := tt.CheckProof(t.ttEnv, rhs, rhs, proof); err != nil {
		return nil, fmt.Errorf("%w: block %q terminator proof: %v", ErrMapping, block.ID, err)
	}
	result.Term = rhs
	result.Proof = proof
	return result, nil
}

func (t *refinementTranslator) operandTerm(values map[ir.ValueID]ValueMapping, value *ir.Value) (tt.Term, error) {
	if value == nil {
		return nil, fmt.Errorf("%w: nil operand", ErrMapping)
	}
	registered := t.values[value.ID]
	if registered != value {
		return nil, fmt.Errorf("%w: operand %q is not the registered value", ErrMapping, value.ID)
	}
	mapping, ok := values[value.ID]
	if !ok || mapping.Term == nil {
		return nil, fmt.Errorf("%w: value %q is unavailable on this path", ErrMapping, value.ID)
	}
	return mapping.Term, nil
}

func certifiedValueMapping(env tt.TypeEnv, term, rhs tt.Term) (ValueMapping, error) {
	proof := tt.Proof{Kind: tt.ProofRefl}
	if err := tt.CheckProof(env, term, rhs, proof); err != nil {
		return ValueMapping{}, err
	}
	return ValueMapping{Term: term, Proof: proof}, nil
}

func checkAcyclicReachableCFG(fn *ir.Function) error {
	const (
		visiting = 1
		visited  = 2
	)
	state := make(map[*ir.Block]int, len(fn.Blocks))
	var visit func(*ir.Block) error
	visit = func(block *ir.Block) error {
		switch state[block] {
		case visiting:
			return fmt.Errorf("%w: cycle or back edge at block %q", ErrUnsupported, block.ID)
		case visited:
			return nil
		}
		state[block] = visiting
		for _, successor := range block.Successors {
			if err := visit(successor); err != nil {
				return err
			}
		}
		state[block] = visited
		return nil
	}
	if err := visit(fn.Entry); err != nil {
		return err
	}
	for _, block := range fn.Blocks {
		if state[block] != visited {
			return fmt.Errorf("%w: block %q is unreachable from entry", ErrMapping, block.ID)
		}
	}
	return nil
}

func indexValueDefinitions(fn *ir.Function) (map[*ir.Value]valueDefinition, error) {
	definitions := make(map[*ir.Value]valueDefinition)
	for _, block := range fn.Blocks {
		for _, instruction := range block.Instructions {
			if instruction.Result == nil {
				switch instruction.Op {
				case ir.OpPhi, ir.OpAnd, ir.OpOr, ir.OpXor, ir.OpNot, ir.OpEq, ir.OpNe:
					return nil, fmt.Errorf("%w: value-producing operation %q in block %q has no result", ErrMapping, instruction.Op, block.ID)
				}
				continue
			}
			switch instruction.Op {
			case ir.OpPhi:
				if instruction.Result.Kind != ir.ValuePhi {
					return nil, fmt.Errorf("%w: phi result %q has kind %s", ErrMapping, instruction.Result.ID, instruction.Result.Kind)
				}
			case ir.OpAnd, ir.OpOr, ir.OpXor, ir.OpNot, ir.OpEq, ir.OpNe:
				if instruction.Result.Kind != ir.ValueInstruction {
					return nil, fmt.Errorf("%w: pure result %q has kind %s", ErrMapping, instruction.Result.ID, instruction.Result.Kind)
				}
			case ir.OpBranch, ir.OpJump, ir.OpReturn:
				return nil, fmt.Errorf("%w: terminator in block %q has a result", ErrMapping, block.ID)
			default:
				return nil, fmt.Errorf("%w: unknown operation %q", ErrUnsupported, instruction.Op)
			}
			if _, exists := definitions[instruction.Result]; exists {
				return nil, fmt.Errorf("%w: value %q has duplicate definitions", ErrMapping, instruction.Result.ID)
			}
			definitions[instruction.Result] = valueDefinition{block: block, instruction: instruction}
		}
	}
	for _, value := range fn.Values {
		definition := definitions[value]
		switch value.Kind {
		case ir.ValueInstruction, ir.ValuePhi:
			if definition.instruction == nil {
				return nil, fmt.Errorf("%w: value %q has no definition", ErrMapping, value.ID)
			}
		case ir.ValueParameter, ir.ValueConstant:
			if definition.instruction != nil {
				return nil, fmt.Errorf("%w: %s value %q has an instruction definition", ErrMapping, value.Kind, value.ID)
			}
		}
	}
	return definitions, nil
}

// certificateChecker independently verifies a supplied mapping. It deliberately
// does not call Translate or use Translate-produced terms as rule RHSs.
type certificateChecker struct {
	fn         *ir.Function
	values     map[ir.ValueID]*ir.Value
	parameters map[ir.ValueID]ParameterBinding
	ttEnv      tt.TypeEnv
	path       map[*ir.Block]bool
	seen       map[*BlockMapping]struct{}
}

func newCertificateChecker(fn *ir.Function, params []ParameterBinding) (*certificateChecker, error) {
	metadata, err := prepareRefinementMetadata(fn, params)
	if err != nil {
		return nil, err
	}
	return &certificateChecker{
		fn:         fn,
		values:     metadata.values,
		parameters: metadata.parameters,
		ttEnv:      metadata.ttEnv,
		path:       make(map[*ir.Block]bool),
		seen:       make(map[*BlockMapping]struct{}),
	}, nil
}

func (c *certificateChecker) checkRoot(actual *BlockMapping) error {
	if actual == nil {
		return fmt.Errorf("%w: nil root", ErrMapping)
	}
	initialIDs := make(map[ir.ValueID]struct{})
	for _, value := range c.fn.Values {
		if value.Kind == ir.ValueParameter || value.Kind == ir.ValueConstant {
			initialIDs[value.ID] = struct{}{}
		}
	}
	return c.checkBlock(c.fn.Entry, nil, actual, nil, initialIDs, nil, true)
}

// checkBlock checks one supplied path node. inherited contains the supplied
// mappings certified at the parent path node; inheritedIDs is the independently
// derived set of values available on that path. At the root, initialIDs instead
// names the parameters and constants whose rules are checked directly from IR.
func (c *certificateChecker) checkBlock(block, pred *ir.Block, actual *BlockMapping, inherited map[ir.ValueID]ValueMapping, inheritedIDs map[ir.ValueID]struct{}, inheritedRules map[ir.ValueID]tt.Term, root bool) error {
	if actual == nil {
		return fmt.Errorf("%w: missing block mapping for %q", ErrMapping, block.ID)
	}
	if _, exists := c.seen[actual]; exists {
		return fmt.Errorf("%w: block mapping node is reused or cyclic", ErrMapping)
	}
	c.seen[actual] = struct{}{}
	if c.path[block] {
		return fmt.Errorf("%w: cycle or back edge at block %q", ErrUnsupported, block.ID)
	}
	c.path[block] = true
	defer delete(c.path, block)

	wantPred := ir.BlockID("")
	if pred != nil {
		wantPred = pred.ID
	}
	if actual.Block != block.ID || actual.Pred != wantPred {
		return fmt.Errorf("%w: block/path identity differs: got (%q,%q), want (%q,%q)", ErrMapping, actual.Block, actual.Pred, block.ID, wantPred)
	}
	if len(block.Instructions) == 0 {
		return fmt.Errorf("%w: block %q is empty", ErrMapping, block.ID)
	}

	expectedIDs := cloneValueIDSet(inheritedIDs)
	env := cloneValueMappings(inherited)
	rules := cloneTermMap(inheritedRules)
	if root {
		for id := range inheritedIDs {
			value := c.values[id]
			if value == nil {
				return fmt.Errorf("%w: unknown initial value %q", ErrMapping, id)
			}
			got, ok := actual.Values[id]
			if !ok {
				return fmt.Errorf("%w: root is missing value %q", ErrMapping, id)
			}
			rhs, err := c.initialRuleRHS(value)
			if err != nil {
				return err
			}
			if err := c.checkSuppliedValue(id, got, rhs); err != nil {
				return err
			}
			env[id] = got
			rules[id] = rhs
		}
	} else {
		if len(inherited) != len(inheritedIDs) {
			return fmt.Errorf("%w: inconsistent inherited value environment at block %q", ErrMapping, block.ID)
		}
		for id := range inherited {
			if _, ok := inheritedIDs[id]; !ok {
				return fmt.Errorf("%w: unexpected inherited value %q", ErrMapping, id)
			}
			got, ok := actual.Values[id]
			if !ok {
				return fmt.Errorf("%w: block %q is missing inherited value %q", ErrMapping, block.ID, id)
			}
			rhs, ok := inheritedRules[id]
			if !ok {
				return fmt.Errorf("%w: inherited value %q has no independent rule", ErrMapping, id)
			}
			// Check every copied occurrence against the rule independently
			// constructed at the value's original definition.
			if err := c.checkSuppliedValue(id, got, rhs); err != nil {
				return err
			}
			env[id] = got
			rules[id] = rhs
		}
	}

	seenNonPhi := false
	last := len(block.Instructions) - 1
	for i, instruction := range block.Instructions {
		if i == last {
			break
		}
		switch instruction.Op {
		case ir.OpPhi:
			if seenNonPhi {
				return fmt.Errorf("%w: block %q has a phi after a non-phi instruction", ErrMapping, block.ID)
			}
			if err := c.checkPhi(instruction, pred, actual.Values, env, expectedIDs, rules); err != nil {
				return err
			}
		case ir.OpAnd, ir.OpOr, ir.OpXor, ir.OpNot, ir.OpEq, ir.OpNe:
			seenNonPhi = true
			if err := c.checkPure(instruction, actual.Values, env, expectedIDs, rules); err != nil {
				return err
			}
		case ir.OpBranch, ir.OpJump, ir.OpReturn:
			return fmt.Errorf("%w: block %q has a terminator before its final instruction", ErrMapping, block.ID)
		default:
			return fmt.Errorf("%w: block %q has unknown operation %q", ErrUnsupported, block.ID, instruction.Op)
		}
	}
	if err := checkValueCoverage(actual.Values, expectedIDs); err != nil {
		return fmt.Errorf("%w: block %q value coverage: %v", ErrMapping, block.ID, err)
	}

	terminator := block.Instructions[last]
	if terminator.Result != nil {
		return fmt.Errorf("%w: terminator in block %q has a result", ErrMapping, block.ID)
	}
	var rhs tt.Term
	switch terminator.Op {
	case ir.OpBranch:
		if len(terminator.Operands) != 1 || len(block.Successors) != 2 {
			return fmt.Errorf("%w: malformed branch in block %q", ErrMapping, block.ID)
		}
		condition, err := c.operandTerm(env, terminator.Operands[0])
		if err != nil {
			return err
		}
		if actual.True == nil || actual.False == nil || actual.Next != nil {
			return fmt.Errorf("%w: branch block %q has missing or extra mapping paths", ErrMapping, block.ID)
		}
		if err := c.checkBlock(block.Successors[0], block, actual.True, env, expectedIDs, rules, false); err != nil {
			return err
		}
		if err := c.checkBlock(block.Successors[1], block, actual.False, env, expectedIDs, rules, false); err != nil {
			return err
		}
		// Construct the branch rule from the actual condition and the supplied
		// child mappings, not from a Translate-produced expected term.
		rhs = tt.If{Condition: condition, Then: actual.True.Term, Else: actual.False.Term}
	case ir.OpJump:
		if len(terminator.Operands) != 0 || len(block.Successors) != 1 {
			return fmt.Errorf("%w: malformed jump in block %q", ErrMapping, block.ID)
		}
		if actual.Next == nil || actual.True != nil || actual.False != nil {
			return fmt.Errorf("%w: jump block %q has missing or extra mapping paths", ErrMapping, block.ID)
		}
		if err := c.checkBlock(block.Successors[0], block, actual.Next, env, expectedIDs, rules, false); err != nil {
			return err
		}
		rhs = actual.Next.Term
	case ir.OpReturn:
		if len(block.Successors) != 0 || len(terminator.Operands) != 1 {
			return fmt.Errorf("%w: malformed return in block %q", ErrMapping, block.ID)
		}
		if actual.True != nil || actual.False != nil || actual.Next != nil {
			return fmt.Errorf("%w: return block %q has extra mapping paths", ErrMapping, block.ID)
		}
		term, err := c.operandTerm(env, terminator.Operands[0])
		if err != nil {
			return err
		}
		rhs = term
	default:
		switch terminator.Op {
		case ir.OpPhi, ir.OpAnd, ir.OpOr, ir.OpXor, ir.OpNot, ir.OpEq, ir.OpNe:
			return fmt.Errorf("%w: block %q has no terminator", ErrMapping, block.ID)
		default:
			return fmt.Errorf("%w: block %q has unknown operation %q", ErrUnsupported, block.ID, terminator.Op)
		}
	}
	if !isCanonicalRefl(actual.Proof) {
		return fmt.Errorf("%w: block %q terminator does not have canonical ProofRefl", ErrMapping, actual.Block)
	}
	if err := tt.CheckProof(c.ttEnv, actual.Term, rhs, actual.Proof); err != nil {
		return fmt.Errorf("%w: block %q terminator proof: %w", ErrMapping, actual.Block, err)
	}
	return nil
}

func (c *certificateChecker) initialRuleRHS(value *ir.Value) (tt.Term, error) {
	switch value.Kind {
	case ir.ValueParameter:
		binding, ok := c.parameters[value.ID]
		if !ok {
			return nil, fmt.Errorf("%w: parameter %q has no binding", ErrMapping, value.ID)
		}
		return tt.Var{Name: binding.Name}, nil
	case ir.ValueConstant:
		if value.Constant == nil || value.Constant.Type != ir.TypeBool {
			return nil, fmt.Errorf("%w: Boolean constant %q has malformed payload", ErrMapping, value.ID)
		}
		return tt.BoolConst{Value: value.Constant.Bool}, nil
	default:
		return nil, fmt.Errorf("%w: value %q is not a parameter or constant", ErrMapping, value.ID)
	}
}

func (c *certificateChecker) checkPure(instruction *ir.Instruction, supplied map[ir.ValueID]ValueMapping, env map[ir.ValueID]ValueMapping, expectedIDs map[ir.ValueID]struct{}, rules map[ir.ValueID]tt.Term) error {
	var left, right tt.Term
	var err error
	switch instruction.Op {
	case ir.OpNot:
		if len(instruction.Operands) != 1 {
			return fmt.Errorf("%w: not has %d operands, want 1", ErrMapping, len(instruction.Operands))
		}
		left, err = c.operandTerm(env, instruction.Operands[0])
	case ir.OpAnd, ir.OpOr, ir.OpXor, ir.OpEq, ir.OpNe:
		if len(instruction.Operands) != 2 {
			return fmt.Errorf("%w: %s has %d operands, want 2", ErrMapping, instruction.Op, len(instruction.Operands))
		}
		left, err = c.operandTerm(env, instruction.Operands[0])
		if err == nil {
			right, err = c.operandTerm(env, instruction.Operands[1])
		}
	default:
		return fmt.Errorf("%w: operation %q is not pure", ErrUnsupported, instruction.Op)
	}
	if err != nil {
		return err
	}

	// This is an independent encoding of the IR rules. Do not replace it with
	// a call into Translate's operation translation.
	var rhs tt.Term
	switch instruction.Op {
	case ir.OpAnd:
		rhs = tt.If{Condition: left, Then: right, Else: tt.BoolConst{Value: false}}
	case ir.OpOr:
		rhs = tt.If{Condition: left, Then: tt.BoolConst{Value: true}, Else: right}
	case ir.OpXor:
		rhs = tt.If{Condition: left, Then: tt.If{Condition: right, Then: tt.BoolConst{Value: false}, Else: tt.BoolConst{Value: true}}, Else: right}
	case ir.OpNot:
		rhs = tt.If{Condition: left, Then: tt.BoolConst{Value: false}, Else: tt.BoolConst{Value: true}}
	case ir.OpEq:
		rhs = tt.Eq{Left: left, Right: right}
	case ir.OpNe:
		rhs = tt.If{Condition: tt.Eq{Left: left, Right: right}, Then: tt.BoolConst{Value: false}, Else: tt.BoolConst{Value: true}}
	default:
		return fmt.Errorf("%w: operation %q", ErrUnsupported, instruction.Op)
	}
	return c.checkDefinedValue(instruction.Result, supplied, env, expectedIDs, rules, rhs)
}

func (c *certificateChecker) checkPhi(instruction *ir.Instruction, pred *ir.Block, supplied map[ir.ValueID]ValueMapping, env map[ir.ValueID]ValueMapping, expectedIDs map[ir.ValueID]struct{}, rules map[ir.ValueID]tt.Term) error {
	if len(instruction.Operands) != 0 {
		return fmt.Errorf("%w: phi has ordinary operands", ErrMapping)
	}
	if pred == nil {
		return fmt.Errorf("%w: entry phi has no path predecessor", ErrMapping)
	}
	var selected *ir.PhiInput
	for i := range instruction.Phi.Inputs {
		input := &instruction.Phi.Inputs[i]
		if input.Block != pred {
			continue
		}
		if selected != nil {
			return fmt.Errorf("%w: phi %q has duplicate inputs for predecessor %q", ErrMapping, instruction.Result.ID, pred.ID)
		}
		selected = input
	}
	if selected == nil {
		return fmt.Errorf("%w: phi %q has no input for predecessor %q", ErrMapping, instruction.Result.ID, pred.ID)
	}
	term, err := c.operandTerm(env, selected.Value)
	if err != nil {
		return fmt.Errorf("%w: phi %q selected input is unavailable: %v", ErrMapping, instruction.Result.ID, err)
	}
	// The phi RHS is exactly the unique incoming supplied value term.
	return c.checkDefinedValue(instruction.Result, supplied, env, expectedIDs, rules, term)
}

func (c *certificateChecker) checkDefinedValue(result *ir.Value, supplied map[ir.ValueID]ValueMapping, env map[ir.ValueID]ValueMapping, expectedIDs map[ir.ValueID]struct{}, rules map[ir.ValueID]tt.Term, rhs tt.Term) error {
	if result == nil {
		return fmt.Errorf("%w: value-producing instruction has no result", ErrMapping)
	}
	if _, exists := expectedIDs[result.ID]; exists {
		return fmt.Errorf("%w: value %q is defined more than once on this path", ErrMapping, result.ID)
	}
	got, ok := supplied[result.ID]
	if !ok {
		return fmt.Errorf("%w: missing supplied value %q", ErrMapping, result.ID)
	}
	if err := c.checkSuppliedValue(result.ID, got, rhs); err != nil {
		return err
	}
	env[result.ID] = got
	expectedIDs[result.ID] = struct{}{}
	rules[result.ID] = rhs
	return nil
}

func (c *certificateChecker) checkSuppliedValue(id ir.ValueID, got ValueMapping, rhs tt.Term) error {
	if !isCanonicalRefl(got.Proof) {
		return fmt.Errorf("%w: value %q does not have canonical ProofRefl", ErrMapping, id)
	}
	if err := tt.CheckProof(c.ttEnv, got.Term, rhs, got.Proof); err != nil {
		return fmt.Errorf("%w: value %q proof: %w", ErrMapping, id, err)
	}
	return nil
}

func (c *certificateChecker) operandTerm(env map[ir.ValueID]ValueMapping, value *ir.Value) (tt.Term, error) {
	if value == nil {
		return nil, fmt.Errorf("%w: nil operand", ErrMapping)
	}
	if c.values[value.ID] != value {
		return nil, fmt.Errorf("%w: operand %q is not the registered value", ErrMapping, value.ID)
	}
	mapping, ok := env[value.ID]
	if !ok || mapping.Term == nil {
		return nil, fmt.Errorf("%w: value %q is unavailable on this path", ErrMapping, value.ID)
	}
	return mapping.Term, nil
}

func cloneValueIDSet(in map[ir.ValueID]struct{}) map[ir.ValueID]struct{} {
	out := make(map[ir.ValueID]struct{}, len(in))
	for id := range in {
		out[id] = struct{}{}
	}
	return out
}

func cloneTermMap(in map[ir.ValueID]tt.Term) map[ir.ValueID]tt.Term {
	out := make(map[ir.ValueID]tt.Term, len(in))
	for id, term := range in {
		out[id] = term
	}
	return out
}

func checkValueCoverage(actual map[ir.ValueID]ValueMapping, expected map[ir.ValueID]struct{}) error {
	if len(actual) != len(expected) {
		return fmt.Errorf("got %d values, want %d", len(actual), len(expected))
	}
	for id := range expected {
		if _, ok := actual[id]; !ok {
			return fmt.Errorf("missing value %q", id)
		}
	}
	for id := range actual {
		if _, ok := expected[id]; !ok {
			return fmt.Errorf("extra value %q", id)
		}
	}
	return nil
}

func isCanonicalRefl(proof tt.Proof) bool {
	return proof.Kind == tt.ProofRefl && proof.Variable == "" && len(proof.Cases) == 0
}

func checkProperty(env tt.TypeEnv, actual tt.Term, property Property) error {
	if err := tt.CheckProof(env, actual, property.Expected, property.Proof); err != nil {
		return fmt.Errorf("%w: property proof: %w", ErrMapping, err)
	}
	return nil
}

// validateGenericSourceIdentity checks source-backed generic IR consistency
// before certificate checking. Source hashes are staleness/consistency metadata
// used for explicit production pinning, not authentication or correctness
// proofs. When allowSynthetic is true, it accepts only the fully metadata-free
// case for handcrafted IR. Any metadata requires complete identities that agree
// with the bytes currently at the referenced file.
func validateGenericSourceIdentity(fn *ir.Function, want Entrypoint, mappingEntry Entrypoint, allowSynthetic bool) error {
	type sourceIdentity struct {
		label    string
		source   ir.SourceFile
		position ir.SourcePos
		err      error
	}
	identities := []sourceIdentity{
		{label: "function", source: fn.Source, position: fn.Position, err: ErrIdentity},
		{label: "want entrypoint", source: want.Source, position: want.Position, err: ErrIdentity},
		{label: "mapping entrypoint", source: mappingEntry.Source, position: mappingEntry.Position, err: ErrMapping},
	}
	zeroSource := ir.SourceFile{}
	if !hasRefinementSourceMetadata(fn, want, mappingEntry) && allowSynthetic {
		return nil
	}

	for _, identity := range identities {
		if identity.source.Path == "" || identity.position.File == "" || identity.source.SHA256 == zeroSource.SHA256 ||
			identity.position.Line <= 0 || identity.position.Column <= 0 {
			return fmt.Errorf("%w: %s has incomplete source identity", identity.err, identity.label)
		}
	}

	sourcePath := identities[0].source.Path
	for _, identity := range identities {
		if !sameSourcePath(sourcePath, identity.source.Path) || !sameSourcePath(sourcePath, identity.position.File) {
			return fmt.Errorf("%w: %s source paths do not identify the same file", identity.err, identity.label)
		}
	}
	actualSource, err := ir.HashFile(sourcePath)
	if err != nil {
		return fmt.Errorf("%w: hash generic refinement source: %v", ErrIdentity, err)
	}
	for _, identity := range identities {
		if identity.source.SHA256 != actualSource.SHA256 {
			return fmt.Errorf("%w: %s source SHA-256 does not match the source file", identity.err, identity.label)
		}
	}
	return validateWholeInputSourceProvenance(fn, want)
}

// nestedProvenancePosition is comparable and deliberately omits the file:
// normalization has already established that a nonzero position identifies the
// retained source file. A zero position remains distinguishable from a
// one-based line/column pair.
type nestedProvenancePosition struct {
	line   int
	column int
}

func normalizeNestedProvenancePosition(position ir.SourcePos, sourcePath string) (nestedProvenancePosition, bool) {
	if position == (ir.SourcePos{}) {
		return nestedProvenancePosition{}, true
	}
	if position.File == "" || position.Line <= 0 || position.Column <= 0 || !sameSourcePath(position.File, sourcePath) {
		return nestedProvenancePosition{}, false
	}
	return nestedProvenancePosition{line: position.Line, column: position.Column}, true
}

// validateWholeInputSourceProvenance checks the nested provenance of a
// source-backed claim against a fresh extraction of the declaration selected
// by fn.Position. Correspondence is structural: the entry and ordered CFG
// edges establish block roles, signature-ordered parameter bindings establish
// parameter roles, and operation/operand roles establish instruction and value
// roles. Caller value/block IDs and non-semantic storage order are not provenance
// identities. Zero positions remain valid,
// but are compared per node rather than discarded into a multiset.
func validateWholeInputSourceProvenance(fn *ir.Function, want Entrypoint) error {
	expected, parameterNames, err := extractFunctionForNestedProvenance(fn)
	if err != nil {
		if errors.Is(err, ErrUnsupported) {
			return fmt.Errorf("fresh nested provenance extraction: %w", err)
		}
		return fmt.Errorf("%w: fresh nested provenance extraction: %v", ErrIdentity, err)
	}
	if err := checkNestedParameterProvenance(fn, expected, want, parameterNames); err != nil {
		return err
	}
	if err := checkNestedInstructionResultProvenance(fn, fn.Source.Path); err != nil {
		return err
	}
	if err := checkNestedInstructionResultProvenance(expected, fn.Source.Path); err != nil {
		return fmt.Errorf("%w: fresh extraction instruction/result provenance: %v", ErrIdentity, err)
	}

	search, err := newNestedProvenanceSearch(fn, expected, want)
	if err != nil {
		return fmt.Errorf("%w: nested provenance structure: %v", ErrIdentity, err)
	}
	if !search.mapBlocks(fn.Entry, expected.Entry) ||
		len(search.blocks) != len(fn.Blocks) || len(search.blockInverses) != len(expected.Blocks) {
		return fmt.Errorf("%w: nested value/instruction roles differ from fresh extraction", ErrIdentity)
	}
	if err := search.initializeRoles(); err != nil {
		return fmt.Errorf("%w: nested provenance roles: %v", ErrIdentity, err)
	}
	search.matchInstructions()
	if search.mismatch || !search.matched {
		return fmt.Errorf("%w: nested value/instruction source provenance differs from fresh extraction", ErrIdentity)
	}
	return nil
}

// checkNestedInstructionResultProvenance validates position syntax and the
// required agreement between an instruction and its result before structural
// correspondence is attempted.
func checkNestedInstructionResultProvenance(fn *ir.Function, sourcePath string) error {
	for _, block := range fn.Blocks {
		for _, instruction := range block.Instructions {
			source, ok := normalizeNestedProvenancePosition(instruction.Source, sourcePath)
			if !ok {
				return fmt.Errorf("%w: instruction %s/%s has incomplete or inconsistent source provenance", ErrIdentity, block.ID, instruction.Op)
			}
			if instruction.Result == nil {
				continue
			}
			resultSource, ok := normalizeNestedProvenancePosition(instruction.Result.Source, sourcePath)
			if !ok {
				return fmt.Errorf("%w: instruction result %q has incomplete or inconsistent source provenance", ErrIdentity, instruction.Result.ID)
			}
			if resultSource != source {
				return fmt.Errorf("%w: instruction %s/%s and result %q have inconsistent source provenance", ErrIdentity, block.ID, instruction.Op, instruction.Result.ID)
			}
		}
	}
	return nil
}

func extractFunctionForNestedProvenance(fn *ir.Function) (*ir.Function, []string, error) {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, fn.Source.Path, nil, 0)
	if err != nil {
		return nil, nil, fmt.Errorf("parse retained source: %v", err)
	}
	for _, node := range file.Decls {
		declaration, ok := node.(*ast.FuncDecl)
		if !ok || declaration.Recv != nil || declaration.Name == nil {
			continue
		}
		position := fset.PositionFor(declaration.Name.Pos(), false)
		if position.Line != fn.Position.Line || position.Column != fn.Position.Column ||
			!sameSourcePath(position.Filename, fn.Position.File) {
			continue
		}
		expected, err := LoadAndExtract("file="+fn.Source.Path, declaration.Name.Name)
		if err != nil {
			return nil, nil, fmt.Errorf("extract %s: %v", declaration.Name.Name, err)
		}
		// A retained position selects source syntax; it does not authorize
		// relabeling that declaration or changing its source-identified
		// function identity. Value and block IDs remain outside this check.
		if expected.Name != fn.Name {
			return nil, nil, fmt.Errorf("fresh declaration name %q does not match claimed function name %q", expected.Name, fn.Name)
		}
		if expected.PackagePath != fn.PackagePath {
			return nil, nil, fmt.Errorf("fresh declaration package %q does not match claimed package %q", expected.PackagePath, fn.PackagePath)
		}
		if expected.ID != fn.ID {
			return nil, nil, fmt.Errorf("fresh declaration ID %q does not match claimed function ID %q", expected.ID, fn.ID)
		}
		if !equalSignature(expected.Signature, fn.Signature) {
			return nil, nil, fmt.Errorf("fresh declaration signature %+v does not match claimed signature %+v", expected.Signature, fn.Signature)
		}
		if expected.Source.SHA256 != fn.Source.SHA256 {
			return nil, nil, fmt.Errorf("source changed during nested provenance extraction")
		}
		parameterNames, err := nestedProvenanceParameterNames(declaration, len(expected.Signature.Params))
		if err != nil {
			return nil, nil, err
		}
		return expected, parameterNames, nil
	}
	return nil, nil, fmt.Errorf("retained declaration position does not select a function in the source file")
}

// nestedProvenanceParameterNames recovers declaration names in signature
// order. Blank source parameter declarations are unsupported because they do
// not identify a source binding. An empty name denotes a legitimately unnamed
// source parameter; callers may still provide the nonempty core-language
// binding name required by Translate.
func nestedProvenanceParameterNames(declaration *ast.FuncDecl, count int) ([]string, error) {
	if declaration == nil || declaration.Type == nil {
		return nil, fmt.Errorf("fresh declaration has no parameter list")
	}
	names := make([]string, count)
	index := 0
	for _, field := range declaration.Type.Params.List {
		if field == nil {
			return nil, fmt.Errorf("fresh declaration has a nil parameter field")
		}
		if len(field.Names) == 0 {
			if index >= count {
				return nil, fmt.Errorf("fresh declaration parameter count exceeds signature")
			}
			index++
			continue
		}
		for _, name := range field.Names {
			if name == nil {
				return nil, fmt.Errorf("fresh declaration has a nil parameter name")
			}
			if name.Name == "_" {
				return nil, fmt.Errorf("%w: blank source parameter declaration at index %d", ErrUnsupported, index)
			}
			if index >= count {
				return nil, fmt.Errorf("fresh declaration parameter count exceeds signature")
			}
			names[index] = name.Name
			index++
		}
	}
	if index != count {
		return nil, fmt.Errorf("fresh declaration parameter count %d does not match signature count %d", index, count)
	}
	return names, nil
}

// checkNestedParameterProvenance preserves the signature-order binding
// contract: binding i denotes the actual value bound to declaration parameter
// i, independently of that value's caller-assigned ID.
func checkNestedParameterProvenance(fn, expected *ir.Function, want Entrypoint, parameterNames []string) error {
	actualParameters := functionParameters(fn)
	expectedParameters := functionParameters(expected)
	if len(want.Params) != len(expectedParameters) || len(actualParameters) != len(expectedParameters) || len(parameterNames) != len(expectedParameters) {
		return fmt.Errorf("%w: parameter count differs from fresh nested provenance extraction", ErrIdentity)
	}
	values := make(map[ir.ValueID]*ir.Value, len(fn.Values))
	for _, value := range fn.Values {
		values[value.ID] = value
	}
	for index, binding := range want.Params {
		value := values[binding.Value]
		expectedParameter := expectedParameters[index]
		if value == nil {
			return fmt.Errorf("%w: parameter binding %d is missing from the function", ErrIdentity, index)
		}
		if value.Kind != ir.ValueParameter || value.Type != expectedParameter.Type || actualParameters[index] != value {
			return fmt.Errorf("%w: parameter binding %d does not denote declaration parameter %d with type %s", ErrIdentity, index, index, expectedParameter.Type)
		}
		if parameterNames[index] != "" && binding.Name != parameterNames[index] {
			return fmt.Errorf("%w: parameter binding %d name %q does not match fresh declaration name %q", ErrIdentity, index, binding.Name, parameterNames[index])
		}
		actualSource, actualOK := normalizeNestedProvenancePosition(value.Source, fn.Source.Path)
		expectedSource, expectedOK := normalizeNestedProvenancePosition(expectedParameter.Source, fn.Source.Path)
		if !actualOK || !expectedOK || actualSource != expectedSource {
			return fmt.Errorf("%w: parameter %q source provenance differs from fresh extraction", ErrIdentity, binding.Name)
		}
	}
	return nil
}

// nestedParameterCorrespondence resolves the explicitly supplied bindings to
// fresh declaration parameters by signature position. It does not treat an ID
// or a non-semantic value-storage permutation as a provenance identity.
func nestedParameterCorrespondence(actual, expected *ir.Function, want Entrypoint) map[*ir.Value]*ir.Value {
	actualParameters := functionParameters(actual)
	expectedParameters := functionParameters(expected)
	pairs := make(map[*ir.Value]*ir.Value, len(actualParameters))
	if len(actualParameters) != len(expectedParameters) || len(want.Params) != len(expectedParameters) {
		return pairs
	}
	values := make(map[ir.ValueID]*ir.Value, len(actual.Values))
	for _, value := range actual.Values {
		values[value.ID] = value
	}
	used := make(map[*ir.Value]bool, len(actualParameters))
	for index, binding := range want.Params {
		value := values[binding.Value]
		if value == nil || value.Kind != ir.ValueParameter || used[value] {
			return make(map[*ir.Value]*ir.Value, len(actualParameters))
		}
		used[value] = true
		pairs[value] = expectedParameters[index]
	}
	if len(pairs) != len(actualParameters) {
		return make(map[*ir.Value]*ir.Value, len(actualParameters))
	}
	return pairs
}

// nestedCoarseBlockKey is used only to establish the rooted CFG correspondence.
// It deliberately ignores instruction storage order and operand identities;
// detailed operation/operand roles are checked afterwards.
func nestedCoarseBlockKey(block *ir.Block) string {
	if block == nil {
		return "nil"
	}
	keys := make([]string, 0, len(block.Instructions))
	for _, instruction := range block.Instructions {
		keys = append(keys, nestedCoarseInstructionKey(instruction))
	}
	sort.Strings(keys)
	return fmt.Sprintf("%q", keys)
}

func nestedCoarseInstructionKey(instruction *ir.Instruction) string {
	if instruction == nil {
		return "nil"
	}
	parts := []string{string(instruction.Op), fmt.Sprint(instruction.Result != nil)}
	if instruction.Result != nil {
		parts = append(parts, instruction.Result.Kind.String(), fmt.Sprint(instruction.Result.Type))
	}
	for _, operand := range instruction.Operands {
		if operand == nil {
			return "nil"
		}
		parts = append(parts, fmt.Sprint(operand.Type))
	}
	if instruction.Phi != nil {
		parts = append(parts, fmt.Sprint(len(instruction.Phi.Inputs)))
	}
	return fmt.Sprintf("%q", parts)
}

// nestedProvenanceRoleGraph assigns canonical labels using fresh-extraction
// block roles and declaration/constant/operation roles. Labels never use a
// caller's value or block ID, and instruction labels do not use storage index.
type nestedProvenanceRoleGraph struct {
	fn                   *ir.Function
	definitions          map[*ir.Value]valueDefinition
	instructionBlocks    map[*ir.Instruction]*ir.Block
	blockLabels          map[*ir.Block]string
	parameterLabels      map[*ir.Value]string
	valueLabels          map[*ir.Value]string
	instructionLabels    map[*ir.Instruction]string
	visitingValues       map[*ir.Value]bool
	visitingInstructions map[*ir.Instruction]bool
}

func newNestedProvenanceRoleGraph(fn *ir.Function, definitions map[*ir.Value]valueDefinition, blockLabels map[*ir.Block]string, parameterLabels map[*ir.Value]string) *nestedProvenanceRoleGraph {
	graph := &nestedProvenanceRoleGraph{
		fn: fn, definitions: definitions, blockLabels: blockLabels,
		parameterLabels: parameterLabels, valueLabels: make(map[*ir.Value]string),
		instructionLabels: make(map[*ir.Instruction]string),
		visitingValues:    make(map[*ir.Value]bool), visitingInstructions: make(map[*ir.Instruction]bool),
		instructionBlocks: make(map[*ir.Instruction]*ir.Block),
	}
	for _, block := range fn.Blocks {
		for _, instruction := range block.Instructions {
			graph.instructionBlocks[instruction] = block
		}
	}
	return graph
}

func nestedRoleKey(parts ...string) string {
	return fmt.Sprintf("%q", parts)
}

func (g *nestedProvenanceRoleGraph) valueLabel(value *ir.Value) (string, error) {
	if value == nil {
		return "", fmt.Errorf("nil value")
	}
	if label, ok := g.valueLabels[value]; ok {
		return label, nil
	}
	if g.visitingValues[value] {
		return "", fmt.Errorf("cyclic value role at %q", value.ID)
	}
	g.visitingValues[value] = true
	defer delete(g.visitingValues, value)

	var label string
	switch value.Kind {
	case ir.ValueParameter:
		parameterLabel, ok := g.parameterLabels[value]
		if !ok {
			return "", fmt.Errorf("parameter %q has no structural role", value.ID)
		}
		label = nestedRoleKey("parameter", parameterLabel, fmt.Sprint(value.Type))
	case ir.ValueConstant:
		if value.Constant == nil {
			return "", fmt.Errorf("constant %q has no payload", value.ID)
		}
		payload := ""
		switch value.Type {
		case ir.TypeBool:
			payload = fmt.Sprint(value.Constant.Bool)
		case ir.TypeInt:
			payload = fmt.Sprint(value.Constant.Int)
		}
		label = nestedRoleKey("constant", fmt.Sprint(value.Type), payload)
	case ir.ValueInstruction, ir.ValuePhi:
		definition, ok := g.definitions[value]
		if !ok || definition.instruction == nil {
			return "", fmt.Errorf("value %q has no definition", value.ID)
		}
		instructionLabel, err := g.instructionLabel(definition.instruction)
		if err != nil {
			return "", err
		}
		label = nestedRoleKey("defined", instructionLabel, value.Kind.String(), fmt.Sprint(value.Type))
	default:
		return "", fmt.Errorf("value %q has unknown kind", value.ID)
	}
	g.valueLabels[value] = label
	return label, nil
}

func (g *nestedProvenanceRoleGraph) instructionLabel(instruction *ir.Instruction) (string, error) {
	if instruction == nil {
		return "", fmt.Errorf("nil instruction")
	}
	if label, ok := g.instructionLabels[instruction]; ok {
		return label, nil
	}
	if g.visitingInstructions[instruction] {
		return "", fmt.Errorf("cyclic instruction role")
	}
	g.visitingInstructions[instruction] = true
	defer delete(g.visitingInstructions, instruction)

	block := g.instructionBlocks[instruction]
	blockLabel, ok := g.blockLabels[block]
	if !ok {
		return "", fmt.Errorf("instruction has no block role")
	}
	parts := []string{"instruction", blockLabel, string(instruction.Op), fmt.Sprint(instruction.Result != nil)}
	if instruction.Result != nil {
		parts = append(parts, instruction.Result.Kind.String(), fmt.Sprint(instruction.Result.Type))
	}
	for _, operand := range instruction.Operands {
		if operand == nil {
			return "", fmt.Errorf("instruction has a nil operand")
		}
		parts = append(parts, fmt.Sprint(operand.Type))
	}
	// Every operation, including branches and returns, contributes its ordered
	// operand value roles. Keep the type prefix above and append the roles in
	// operand order; phi predecessor/input roles are added separately below.
	for _, operand := range instruction.Operands {
		label, err := g.valueLabel(operand)
		if err != nil {
			return "", err
		}
		parts = append(parts, label)
	}

	switch instruction.Op {
	case ir.OpPhi:
		if instruction.Phi == nil {
			return "", fmt.Errorf("phi instruction has no payload")
		}
		inputs := make([]string, 0, len(instruction.Phi.Inputs))
		for _, input := range instruction.Phi.Inputs {
			predecessorLabel, ok := g.blockLabels[input.Block]
			if !ok || input.Value == nil {
				return "", fmt.Errorf("phi input has no structural role")
			}
			valueLabel, err := g.valueLabel(input.Value)
			if err != nil {
				return "", err
			}
			inputs = append(inputs, nestedRoleKey(predecessorLabel, valueLabel))
		}
		sort.Strings(inputs)
		parts = append(parts, inputs...)
	}
	label := nestedRoleKey(parts...)
	g.instructionLabels[instruction] = label
	return label, nil
}

type nestedProvenanceSearch struct {
	actual, expected                  *ir.Function
	actualDefinitions                 map[*ir.Value]valueDefinition
	expectedDefinitions               map[*ir.Value]valueDefinition
	parameterPairs                    map[*ir.Value]*ir.Value
	blocks, blockInverses             map[*ir.Block]*ir.Block
	instructions, instructionInverses map[*ir.Instruction]*ir.Instruction
	values, valueInverses             map[*ir.Value]*ir.Value
	actualInstructionBlocks           map[*ir.Instruction]*ir.Block
	actualRoles, expectedRoles        *nestedProvenanceRoleGraph
	matched, mismatch                 bool
}

func newNestedProvenanceSearch(actual, expected *ir.Function, want Entrypoint) (*nestedProvenanceSearch, error) {
	actualDefinitions, err := indexValueDefinitions(actual)
	if err != nil {
		return nil, err
	}
	expectedDefinitions, err := indexValueDefinitions(expected)
	if err != nil {
		return nil, err
	}
	search := &nestedProvenanceSearch{
		actual: actual, expected: expected, actualDefinitions: actualDefinitions, expectedDefinitions: expectedDefinitions,
		parameterPairs: nestedParameterCorrespondence(actual, expected, want),
		blocks:         make(map[*ir.Block]*ir.Block), blockInverses: make(map[*ir.Block]*ir.Block),
		instructions: make(map[*ir.Instruction]*ir.Instruction), instructionInverses: make(map[*ir.Instruction]*ir.Instruction),
		values: make(map[*ir.Value]*ir.Value), valueInverses: make(map[*ir.Value]*ir.Value),
		actualInstructionBlocks: make(map[*ir.Instruction]*ir.Block),
	}
	for _, block := range actual.Blocks {
		for _, instruction := range block.Instructions {
			search.actualInstructionBlocks[instruction] = block
		}
	}
	return search, nil
}

// mapBlocks follows ordered successor edges from the entry. This establishes
// a rooted structural correspondence without consulting caller IDs or block
// storage order. A repeated block must have the same image on every path.
func (s *nestedProvenanceSearch) mapBlocks(actual, expected *ir.Block) bool {
	if actual == nil || expected == nil {
		return false
	}
	if mapped, ok := s.blocks[actual]; ok {
		return mapped == expected
	}
	if _, ok := s.blockInverses[expected]; ok {
		return false
	}
	if len(actual.Successors) != len(expected.Successors) || nestedCoarseBlockKey(actual) != nestedCoarseBlockKey(expected) {
		return false
	}
	s.blocks[actual] = expected
	s.blockInverses[expected] = actual
	for index, successor := range actual.Successors {
		if !s.mapBlocks(successor, expected.Successors[index]) {
			return false
		}
	}
	return true
}

func (s *nestedProvenanceSearch) initializeRoles() error {
	actualBlockLabels := make(map[*ir.Block]string, len(s.blocks))
	for actual, expected := range s.blocks {
		actualBlockLabels[actual] = string(expected.ID)
	}
	expectedBlockLabels := make(map[*ir.Block]string, len(s.expected.Blocks))
	for _, block := range s.expected.Blocks {
		expectedBlockLabels[block] = string(block.ID)
	}

	actualParameters := functionParameters(s.actual)
	expectedParameters := functionParameters(s.expected)
	actualParameterLabels := make(map[*ir.Value]string, len(actualParameters))
	expectedParameterLabels := make(map[*ir.Value]string, len(expectedParameters))
	for index, expectedParameter := range expectedParameters {
		expectedParameterLabels[expectedParameter] = fmt.Sprint(index)
		for actualParameter, mapped := range s.parameterPairs {
			if mapped == expectedParameter {
				actualParameterLabels[actualParameter] = fmt.Sprint(index)
			}
		}
	}
	s.actualRoles = newNestedProvenanceRoleGraph(s.actual, s.actualDefinitions, actualBlockLabels, actualParameterLabels)
	s.expectedRoles = newNestedProvenanceRoleGraph(s.expected, s.expectedDefinitions, expectedBlockLabels, expectedParameterLabels)
	return nil
}

func (s *nestedProvenanceSearch) instructionCorresponds(actual, expected *ir.Instruction) bool {
	actualLabel, err := s.actualRoles.instructionLabel(actual)
	if err != nil {
		return false
	}
	expectedLabel, err := s.expectedRoles.instructionLabel(expected)
	if err != nil {
		return false
	}
	return actualLabel == expectedLabel
}

func (s *nestedProvenanceSearch) valueCorresponds(actual, expected *ir.Value) bool {
	if actual == nil || expected == nil || actual.Kind != expected.Kind || actual.Type != expected.Type {
		return false
	}
	actualLabel, err := s.actualRoles.valueLabel(actual)
	if err != nil {
		return false
	}
	expectedLabel, err := s.expectedRoles.valueLabel(expected)
	if err != nil {
		return false
	}
	if actualLabel != expectedLabel {
		return false
	}
	switch actual.Kind {
	case ir.ValueParameter:
		return s.parameterPairs[actual] == expected
	case ir.ValueInstruction, ir.ValuePhi:
		definition := s.actualDefinitions[actual]
		mapped := s.instructions[definition.instruction]
		return mapped != nil && mapped.Result == expected
	case ir.ValueConstant:
		return true
	default:
		return false
	}
}

// matchInstructions enumerates structural instruction bijections with source-
// compatible pairs. A complete mapping is accepted only when its values and
// instructions also agree on every source position and its operands agree
// under that same bijection. One valid bijection is required: none rejects,
// and more than one is ambiguous and rejects as well.
func (s *nestedProvenanceSearch) matchInstructions() {
	var actualInstructions []*ir.Instruction
	for _, block := range s.actual.Blocks {
		actualInstructions = append(actualInstructions, block.Instructions...)
	}
	var visit func(int)
	visit = func(index int) {
		if s.mismatch {
			return
		}
		if index == len(actualInstructions) {
			s.matchValues()
			return
		}
		actual := actualInstructions[index]
		expectedBlock := s.blocks[s.actualInstructionBlocks[actual]]
		if expectedBlock == nil {
			return
		}
		for _, expected := range expectedBlock.Instructions {
			if s.instructionInverses[expected] != nil || !s.instructionCorresponds(actual, expected) ||
				!nestedProvenancePositionsEqual(actual.Source, expected.Source, s.actual.Source.Path) {
				continue
			}
			s.instructions[actual] = expected
			s.instructionInverses[expected] = actual
			visit(index + 1)
			delete(s.instructions, actual)
			delete(s.instructionInverses, expected)
			if s.mismatch {
				return
			}
		}
	}
	visit(0)
}

func (s *nestedProvenanceSearch) matchValues() {
	if len(s.actual.Values) != len(s.expected.Values) {
		return
	}
	var visit func(int)
	visit = func(index int) {
		if s.mismatch {
			return
		}
		if index == len(s.actual.Values) {
			s.recordSources()
			return
		}
		actual := s.actual.Values[index]
		for _, expected := range s.expected.Values {
			if s.valueInverses[expected] != nil || !s.valueCorresponds(actual, expected) ||
				!nestedProvenancePositionsEqual(actual.Source, expected.Source, s.actual.Source.Path) {
				continue
			}
			s.values[actual] = expected
			s.valueInverses[expected] = actual
			visit(index + 1)
			delete(s.values, actual)
			delete(s.valueInverses, expected)
			if s.mismatch {
				return
			}
		}
	}
	visit(0)
}

func (s *nestedProvenanceSearch) recordSources() {
	expectedInstructions := 0
	for _, block := range s.expected.Blocks {
		expectedInstructions += len(block.Instructions)
	}
	if len(s.values) != len(s.actual.Values) || len(s.instructions) != len(s.actualInstructionBlocks) ||
		len(s.actualInstructionBlocks) != expectedInstructions || len(s.blocks) != len(s.actual.Blocks) || len(s.blocks) != len(s.expected.Blocks) {
		return
	}
	for actual, expected := range s.values {
		if !nestedProvenancePositionsEqual(actual.Source, expected.Source, s.actual.Source.Path) {
			return
		}
	}
	for actual, expected := range s.instructions {
		if !nestedProvenancePositionsEqual(actual.Source, expected.Source, s.actual.Source.Path) {
			return
		}
	}
	if !s.completeMappingCorresponds() {
		return
	}
	if s.matched {
		// A second complete source- and operand-consistent bijection is
		// ambiguous. Never choose one arbitrarily.
		s.mismatch = true
		return
	}
	s.matched = true
}

// completeMappingCorresponds checks the edges of the candidate bijection,
// rather than relying only on coarse role labels. Ordered instruction operands
// must map exactly, results must map to results, and phi inputs must map as an
// unordered predecessor/value multiset (phi input storage order is not
// semantic). This distinction is important for identical operations whose
// operands refer to one another.
func (s *nestedProvenanceSearch) completeMappingCorresponds() bool {
	for actual, expected := range s.instructions {
		if (actual.Result == nil) != (expected.Result == nil) {
			return false
		}
		if actual.Result != nil && s.values[actual.Result] != expected.Result {
			return false
		}
		if len(actual.Operands) != len(expected.Operands) {
			return false
		}
		for index, operand := range actual.Operands {
			if s.values[operand] != expected.Operands[index] {
				return false
			}
		}
		if actual.Op != ir.OpPhi {
			continue
		}
		if actual.Phi == nil || expected.Phi == nil || len(actual.Phi.Inputs) != len(expected.Phi.Inputs) {
			return false
		}
		type phiInput struct {
			value *ir.Value
			block *ir.Block
		}
		inputs := make(map[phiInput]int, len(expected.Phi.Inputs))
		for _, input := range expected.Phi.Inputs {
			inputs[phiInput{value: input.Value, block: input.Block}]++
		}
		for _, input := range actual.Phi.Inputs {
			key := phiInput{value: s.values[input.Value], block: s.blocks[input.Block]}
			if inputs[key] == 0 {
				return false
			}
			inputs[key]--
		}
	}
	return true
}

func nestedProvenancePositionsEqual(actual, expected ir.SourcePos, sourcePath string) bool {
	actualPosition, actualOK := normalizeNestedProvenancePosition(actual, sourcePath)
	expectedPosition, expectedOK := normalizeNestedProvenancePosition(expected, sourcePath)
	return actualOK && expectedOK && actualPosition == expectedPosition
}

func functionMatchesEntrypoint(fn *ir.Function, want Entrypoint) bool {
	return fn.PackagePath == want.PackagePath &&
		fn.Name == want.Name &&
		fn.ID == want.ID &&
		equalSignature(fn.Signature, want.Signature) &&
		fn.Source == want.Source &&
		fn.Position == want.Position
}

func equalEntrypoint(left, right Entrypoint) bool {
	return left.PackagePath == right.PackagePath &&
		left.Name == right.Name &&
		left.ID == right.ID &&
		equalSignature(left.Signature, right.Signature) &&
		left.Source == right.Source &&
		left.Position == right.Position &&
		equalParameterBindings(left.Params, right.Params)
}

func equalSignature(left, right ir.Signature) bool {
	return equalTypes(left.Params, right.Params) && equalTypes(left.Results, right.Results)
}

func equalTypes(left, right []ir.Type) bool {
	if len(left) != len(right) {
		return false
	}
	for i := range left {
		if left[i] != right[i] {
			return false
		}
	}
	return true
}

func equalParameterBindings(left, right []ParameterBinding) bool {
	if len(left) != len(right) {
		return false
	}
	for i := range left {
		if left[i] != right[i] {
			return false
		}
	}
	return true
}

func entrypointForFunction(fn *ir.Function, params []ParameterBinding) Entrypoint {
	return Entrypoint{
		PackagePath: fn.PackagePath,
		Name:        fn.Name,
		ID:          fn.ID,
		Signature: ir.Signature{
			Params:  cloneTypes(fn.Signature.Params),
			Results: cloneTypes(fn.Signature.Results),
		},
		Source:   fn.Source,
		Position: fn.Position,
		Params:   cloneParameterBindings(params),
	}
}

func cloneTypes(in []ir.Type) []ir.Type {
	if in == nil {
		return nil
	}
	out := make([]ir.Type, len(in))
	copy(out, in)
	return out
}

func cloneParameterBindings(in []ParameterBinding) []ParameterBinding {
	if in == nil {
		return nil
	}
	out := make([]ParameterBinding, len(in))
	copy(out, in)
	return out
}

func cloneValueMappings(in map[ir.ValueID]ValueMapping) map[ir.ValueID]ValueMapping {
	out := make(map[ir.ValueID]ValueMapping, len(in))
	for id, mapping := range in {
		out[id] = mapping
	}
	return out
}

func functionParameters(fn *ir.Function) []*ir.Value {
	var params []*ir.Value
	for _, value := range fn.Values {
		if value.Kind == ir.ValueParameter {
			params = append(params, value)
		}
	}
	return params
}

func parameterTypeEnv(params []ParameterBinding) tt.TypeEnv {
	env := make(tt.TypeEnv, len(params))
	for _, param := range params {
		env[param.Name] = tt.BoolType()
	}
	return env
}

// isGuardIdentity treats any retained production Guard identity component as a
// production claim. The pinned checker rejects incomplete or coordinated
// tampering rather than allowing a generic or synthetic path to bypass it.
func isGuardIdentity(packagePath, name, id string) bool {
	return packagePath == guardPackagePath || name == "Allow" || id == guardFunctionID
}

// isFSMIdentity treats any retained production FSM identity component as a
// production claim. The pinned checker will reject incomplete or coordinated
// tampering rather than allowing a generic path to select weaker semantics.
func isFSMIdentity(packagePath, name, id string) bool {
	return packagePath == fsmPackagePath || name == "Step" || id == fsmFunctionID
}

// shouldCheckFSMRefinement is the fail-closed dispatch guard shared by both
// public refinement APIs. Any retained production identity component or
// production source path selects the pinned checker, even if all source and
// position metadata was subsequently erased. For other IR, an FSM-shaped
// certificate with retained extraction metadata is also pinned rather than
// allowing a copied/source-backed FSM to select a generic self-property path.
// Production-shaped IR remains pinned even after all provenance is erased;
// only a genuinely different non-production shape may use the synthetic exception.
func shouldCheckFSMRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, allowSynthetic bool) (bool, error) {
	return shouldCheckFSMRefinementWithResolver(fn, want, mapping, allowSynthetic, resolveFSMSource)
}

func shouldCheckFSMRefinementWithResolver(fn *ir.Function, want Entrypoint, mapping *Mapping, allowSynthetic bool, resolve refinementSourceResolver) (bool, error) {
	return shouldCheckFSMRefinementWithResolverAndFallback(fn, want, mapping, allowSynthetic, resolve, false)
}

func shouldCheckFSMRefinementWithResolverAndFallback(fn *ir.Function, want Entrypoint, mapping *Mapping, allowSynthetic bool, resolve refinementSourceResolver, deferFallback bool) (bool, error) {
	if mapping == nil {
		return false, nil
	}
	if isFSMIdentity(fn.PackagePath, fn.Name, fn.ID) ||
		isFSMIdentity(want.PackagePath, want.Name, want.ID) ||
		isFSMIdentity(mapping.Entry.PackagePath, mapping.Entry.Name, mapping.Entry.ID) {
		return true, nil
	}

	pinnedShape := hasFSMPinnedShape(fn)
	metadata := inspectRefinementSourceMetadata(fn, want, mapping.Entry)
	if !metadata.present && allowSynthetic && !pinnedShape {
		// Only a genuinely different, completely metadata-free non-production
		// shape may use the synthetic exception. Production-shaped IR must still
		// resolve and enter the pinned checker, which rejects erased identity.
		if deferFallback {
			// The top-level dispatcher will make the final synthetic decision
			// after checking the other production shapes.
			return false, nil
		}
		if err := checkAcyclicReachableCFG(fn); err != nil {
			return false, err
		}
		return false, nil
	}

	fsmSource, err := resolve()
	if err != nil {
		return false, fmt.Errorf("%w: resolve production FSM source: %v", ErrIdentity, err)
	}
	for _, path := range metadata.paths {
		matches, err := matchProductionSourcePath(path, fsmSource)
		if err != nil {
			return false, err
		}
		if matches {
			return true, nil
		}
	}
	if !pinnedShape {
		return false, nil
	}
	// An FSM shape is a production-shaped claim even after coordinated
	// identity/source erasure. The pinned checker is the only certification path.
	return true, nil
}

// refinementSourceMetadata records whether any provenance survived and all
// source paths that can select pinned dispatch.
type refinementSourceMetadata struct {
	present bool
	paths   []string
}

// inspectRefinementSourceMetadata visits every provenance field in the IR.
// Value and instruction positions are included alongside all three
// entrypoint representations, and every retained path is returned for pinned
// dispatch. The IR has no source fields on blocks, phi inputs, or constants.
func inspectRefinementSourceMetadata(fn *ir.Function, want Entrypoint, mappingEntry Entrypoint) refinementSourceMetadata {
	var metadata refinementSourceMetadata
	add := func(source ir.SourceFile, position ir.SourcePos) {
		if source != (ir.SourceFile{}) || position != (ir.SourcePos{}) {
			metadata.present = true
		}
		if source.Path != "" {
			metadata.paths = append(metadata.paths, source.Path)
		}
		if position.File != "" {
			metadata.paths = append(metadata.paths, position.File)
		}
	}
	if fn != nil {
		add(fn.Source, fn.Position)
		for _, value := range fn.Values {
			if value != nil {
				add(ir.SourceFile{}, value.Source)
			}
		}
		for _, block := range fn.Blocks {
			if block == nil {
				continue
			}
			for _, instruction := range block.Instructions {
				if instruction != nil {
					add(ir.SourceFile{}, instruction.Source)
				}
			}
		}
	}
	add(want.Source, want.Position)
	add(mappingEntry.Source, mappingEntry.Position)
	return metadata
}

// hasRefinementSourceMetadata distinguishes retained extraction metadata from
// the completely metadata-free handcrafted synthetic case. Value and
// instruction positions are included so erasing only entrypoint metadata does
// not reclassify an extracted FSM as unrestricted synthetic IR.
func hasRefinementSourceMetadata(fn *ir.Function, want Entrypoint, mappingEntry Entrypoint) bool {
	return inspectRefinementSourceMetadata(fn, want, mappingEntry).present
}

// preflightRefinementFunction rejects nil graph nodes before any refinement
// dispatch or traversal. ValidateFunction then checks the remaining structural
// invariants, including registration and CFG/phi consistency.
func preflightRefinementFunction(fn *ir.Function) error {
	if fn == nil {
		return fmt.Errorf("%w: nil function", ErrMapping)
	}
	if fn.Entry == nil {
		return fmt.Errorf("%w: function %q has no entry block", ErrMapping, fn.ID)
	}
	for i, value := range fn.Values {
		if value == nil {
			return fmt.Errorf("%w: function %q value %d is nil", ErrMapping, fn.ID, i)
		}
	}
	for i, block := range fn.Blocks {
		if block == nil {
			return fmt.Errorf("%w: function %q block %d is nil", ErrMapping, fn.ID, i)
		}
		for j, successor := range block.Successors {
			if successor == nil {
				return fmt.Errorf("%w: block %q successor %d is nil", ErrMapping, block.ID, j)
			}
		}
		for j, instruction := range block.Instructions {
			if instruction == nil {
				return fmt.Errorf("%w: block %q instruction %d is nil", ErrMapping, block.ID, j)
			}
			if instruction.Op == ir.OpPhi && instruction.Phi == nil {
				return fmt.Errorf("%w: block %q instruction %d has no phi payload", ErrMapping, block.ID, j)
			}
			if instruction.Phi == nil {
				continue
			}
			if instruction.Phi.Result == nil {
				return fmt.Errorf("%w: block %q instruction %d phi has no result", ErrMapping, block.ID, j)
			}
			for k, input := range instruction.Phi.Inputs {
				if input.Value == nil {
					return fmt.Errorf("%w: block %q instruction %d phi input %d has a nil value", ErrMapping, block.ID, j, k)
				}
				if input.Block == nil {
					return fmt.Errorf("%w: block %q instruction %d phi input %d has a nil block", ErrMapping, block.ID, j, k)
				}
			}
		}
	}
	if err := ir.ValidateFunction(fn); err != nil {
		return fmt.Errorf("%w: invalid IR: %v", ErrMapping, err)
	}
	return nil
}

// shouldCheckGuardRefinement uses source paths as well as identities so a
// coordinated mutation of package/name/ID cannot turn the pinned Allow into a
// generic certificate check. A digest alone does not select production
// checking; retained identity components and source paths do.
func shouldCheckGuardRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, allowSynthetic bool) (bool, error) {
	return shouldCheckGuardRefinementWithResolver(fn, want, mapping, allowSynthetic, resolveGuardSource)
}

func shouldCheckGuardRefinementWithResolver(fn *ir.Function, want Entrypoint, mapping *Mapping, allowSynthetic bool, resolve refinementSourceResolver) (bool, error) {
	return shouldCheckGuardRefinementWithResolverAndFallback(fn, want, mapping, allowSynthetic, resolve, false)
}

func shouldCheckGuardRefinementWithResolverAndFallback(fn *ir.Function, want Entrypoint, mapping *Mapping, allowSynthetic bool, resolve refinementSourceResolver, deferFallback bool) (bool, error) {
	if mapping == nil {
		return false, nil
	}
	if isGuardIdentity(fn.PackagePath, fn.Name, fn.ID) {
		return true, nil
	}
	if isGuardIdentity(want.PackagePath, want.Name, want.ID) ||
		isGuardIdentity(mapping.Entry.PackagePath, mapping.Entry.Name, mapping.Entry.ID) {
		return true, nil
	}

	pinnedShape := hasGuardPinnedShape(fn)
	metadata := inspectRefinementSourceMetadata(fn, want, mapping.Entry)
	if !metadata.present && allowSynthetic && !pinnedShape {
		// Only a genuinely different, completely metadata-free non-production
		// shape may use the synthetic exception. An Allow-shaped graph must
		// resolve and enter the pinned checker even after erasure.
		if deferFallback {
			return false, nil
		}
		if err := checkAcyclicReachableCFG(fn); err != nil {
			return false, err
		}
		return false, nil
	}
	guardSource, err := resolve()
	if err != nil {
		return false, fmt.Errorf("%w: resolve production guard source: %v", ErrIdentity, err)
	}
	for _, path := range metadata.paths {
		matches, err := matchProductionSourcePath(path, guardSource)
		if err != nil {
			return false, err
		}
		if matches {
			return true, nil
		}
	}
	if !pinnedShape {
		return false, nil
	}
	// An Allow shape is a production-shaped claim even after coordinated
	// identity/source erasure. The pinned checker is the only certification path.
	return true, nil
}

type guardParameterSource struct {
	name     string
	position ir.SourcePos
}

func checkGuardRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error {
	return checkGuardRefinementWithResolver(fn, want, mapping, property, resolveGuardSource)
}

func checkGuardRefinementWithResolver(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property, resolve refinementSourceResolver) error {
	if err := preflightRefinementFunction(fn); err != nil {
		return err
	}
	if mapping == nil {
		return fmt.Errorf("%w: nil mapping", ErrMapping)
	}
	sourcePath, err := resolve()
	if err != nil {
		return fmt.Errorf("%w: %v", ErrIdentity, err)
	}
	actualSource, err := ir.HashFile(sourcePath)
	if err != nil {
		return fmt.Errorf("%w: hash production guard: %v", ErrIdentity, err)
	}
	if hex.EncodeToString(actualSource.SHA256[:]) != guardSourceSHA256 {
		return fmt.Errorf("%w: production guard SHA-256 is %x, want %s", ErrIdentity, actualSource.SHA256, guardSourceSHA256)
	}

	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, sourcePath, nil, 0)
	if err != nil {
		return fmt.Errorf("%w: parse production guard: %v", ErrIdentity, err)
	}
	declaration, parameterSources, err := parseGuardDeclaration(file, fset)
	if err != nil {
		return fmt.Errorf("%w: %v", ErrIdentity, err)
	}
	declarationPosition := fset.PositionFor(declaration.Name.Pos(), false)
	expected := Entrypoint{
		PackagePath: guardPackagePath,
		Name:        "Allow",
		ID:          guardFunctionID,
		Signature: ir.Signature{
			Params:  []ir.Type{ir.TypeBool, ir.TypeBool},
			Results: []ir.Type{ir.TypeBool},
		},
		Source: actualSource,
		Position: ir.SourcePos{
			File:   declarationPosition.Filename,
			Line:   declarationPosition.Line,
			Column: declarationPosition.Column,
		},
	}
	fnEntry := Entrypoint{
		PackagePath: fn.PackagePath,
		Name:        fn.Name,
		ID:          fn.ID,
		Signature:   fn.Signature,
		Source:      fn.Source,
		Position:    fn.Position,
	}
	if !guardEntryMatches(fnEntry, expected) {
		return fmt.Errorf("%w: extracted Allow identity or declaration differs from production source", ErrIdentity)
	}

	bindings, err := guardParameterBindings(fn, parameterSources, sourcePath)
	if err != nil {
		return err
	}
	expected.Params = bindings
	if !guardEntryMatches(want, expected) {
		return fmt.Errorf("%w: want entrypoint differs from pinned Allow", ErrIdentity)
	}
	if !guardEntryMatches(mapping.Entry, expected) {
		return fmt.Errorf("%w: mapping entrypoint differs from pinned Allow", ErrMapping)
	}
	if mapping.Root == nil {
		return fmt.Errorf("%w: nil root", ErrMapping)
	}
	if err := checkGuardCFG(fn, bindings); err != nil {
		return err
	}
	if err := validateWholeInputSourceProvenance(fn, want); err != nil {
		return err
	}

	checker, err := newCertificateChecker(fn, bindings)
	if err != nil {
		return err
	}
	if err := checker.checkRoot(mapping.Root); err != nil {
		return err
	}
	env := tt.TypeEnv{"active": tt.BoolType(), "pending": tt.BoolType()}
	if !isGuardRootTerm(mapping.Root.Term, bindings[0].Name, bindings[1].Name) {
		return fmt.Errorf("%w: root is not structurally If(pending, false, active)", ErrMapping)
	}
	// A production Allow certificate always proves the pinned model property.
	// Require the caller to supply that exact property as well, so a weaker
	// caller-selected term or proof cannot replace the pinned claim.
	pinnedProperty := Property{Expected: guardproof.ExpectedTerm(), Proof: guardproof.AllowCertificate()}
	if !reflect.DeepEqual(property, pinnedProperty) {
		return fmt.Errorf("%w: property differs from the pinned Allow property", ErrMapping)
	}
	return checkProperty(env, mapping.Root.Term, pinnedProperty)
}

func checkFSMRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error {
	return checkFSMRefinementWithResolver(fn, want, mapping, property, resolveFSMSource)
}

func checkFSMRefinementWithResolver(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property, resolve refinementSourceResolver) error {
	if err := preflightRefinementFunction(fn); err != nil {
		return err
	}
	if mapping == nil {
		return fmt.Errorf("%w: nil mapping", ErrMapping)
	}
	sourcePath, err := resolve()
	if err != nil {
		return fmt.Errorf("%w: %v", ErrIdentity, err)
	}
	actualSource, err := ir.HashFile(sourcePath)
	if err != nil {
		return fmt.Errorf("%w: hash production FSM: %v", ErrIdentity, err)
	}
	if hex.EncodeToString(actualSource.SHA256[:]) != fsmSourceSHA256 {
		return fmt.Errorf("%w: production FSM SHA-256 is %x, want %s", ErrIdentity, actualSource.SHA256, fsmSourceSHA256)
	}

	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, sourcePath, nil, 0)
	if err != nil {
		return fmt.Errorf("%w: parse production FSM: %v", ErrIdentity, err)
	}
	declaration, parameterSources, err := parseFSMDeclaration(file, fset)
	if err != nil {
		return fmt.Errorf("%w: %v", ErrIdentity, err)
	}
	declarationPosition := fset.PositionFor(declaration.Name.Pos(), false)
	expected := Entrypoint{
		PackagePath: fsmPackagePath,
		Name:        "Step",
		ID:          fsmFunctionID,
		Signature: ir.Signature{
			Params:  []ir.Type{ir.TypeBool, ir.TypeBool},
			Results: []ir.Type{ir.TypeBool},
		},
		Source: actualSource,
		Position: ir.SourcePos{
			File:   declarationPosition.Filename,
			Line:   declarationPosition.Line,
			Column: declarationPosition.Column,
		},
	}
	fnEntry := Entrypoint{
		PackagePath: fn.PackagePath,
		Name:        fn.Name,
		ID:          fn.ID,
		Signature:   fn.Signature,
		Source:      fn.Source,
		Position:    fn.Position,
	}
	if !guardEntryMatches(fnEntry, expected) {
		return fmt.Errorf("%w: extracted Step identity or declaration differs from production source", ErrIdentity)
	}

	bindings, err := fsmParameterBindings(fn, parameterSources, sourcePath)
	if err != nil {
		return err
	}
	expected.Params = bindings
	if !guardEntryMatches(want, expected) {
		return fmt.Errorf("%w: want entrypoint differs from pinned Step", ErrIdentity)
	}
	if !guardEntryMatches(mapping.Entry, expected) {
		return fmt.Errorf("%w: mapping entrypoint differs from pinned Step", ErrMapping)
	}
	if mapping.Root == nil {
		return fmt.Errorf("%w: nil root", ErrMapping)
	}
	if err := checkFSMCFG(fn, bindings); err != nil {
		return err
	}
	if err := validateWholeInputSourceProvenance(fn, want); err != nil {
		return err
	}

	checker, err := newCertificateChecker(fn, bindings)
	if err != nil {
		return err
	}
	if err := checker.checkRoot(mapping.Root); err != nil {
		return err
	}
	env := tt.TypeEnv{"state": tt.BoolType(), "event": tt.BoolType()}
	if !isFSMRootTerm(mapping.Root.Term, bindings[0].Name, bindings[1].Name) {
		return fmt.Errorf("%w: root is not structurally If(state, event, false)", ErrMapping)
	}
	// The production FSM claim is fixed independently of the supplied mapping.
	// Require the exact caller property before using the independent TT proof
	// checker; a root-term/reflexivity property is not an acceptable substitute.
	pinnedProperty := Property{Expected: fsmproof.StepTerm(), Proof: fsmproof.TransitionProof()}
	if !reflect.DeepEqual(property, pinnedProperty) {
		return fmt.Errorf("%w: property differs from the pinned FSM property", ErrMapping)
	}
	return checkProperty(env, mapping.Root.Term, pinnedProperty)
}

func resolveFSMSource() (string, error) {
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok || thisFile == "" {
		return "", errors.New("could not locate refine.go")
	}
	root := filepath.Clean(filepath.Join(filepath.Dir(thisFile), "..", ".."))
	sourcePath, err := filepath.Abs(filepath.Join(root, "examples", "fsm", "fsm.go"))
	if err != nil {
		return "", fmt.Errorf("resolve production FSM source: %w", err)
	}
	if _, err := os.Stat(sourcePath); err != nil {
		return "", fmt.Errorf("stat production FSM source: %w", err)
	}
	return filepath.Clean(sourcePath), nil
}

func parseFSMDeclaration(file *ast.File, fset *token.FileSet) (*ast.FuncDecl, []guardParameterSource, error) {
	if file == nil || file.Name == nil || file.Name.Name != "fsm" {
		return nil, nil, errors.New("production FSM has the wrong package")
	}
	var declaration *ast.FuncDecl
	for _, decl := range file.Decls {
		candidate, ok := decl.(*ast.FuncDecl)
		if !ok || candidate.Recv != nil || candidate.Name.Name != "Step" {
			continue
		}
		if declaration != nil {
			return nil, nil, errors.New("production FSM has duplicate Step declarations")
		}
		declaration = candidate
	}
	if declaration == nil || declaration.Type == nil || declaration.Type.Params == nil {
		return nil, nil, errors.New("production FSM has no package-level Step declaration")
	}

	var sources []guardParameterSource
	for _, field := range declaration.Type.Params.List {
		if !isBoolSyntax(field.Type) || len(field.Names) == 0 {
			return nil, nil, errors.New("Step parameters must be named Bool parameters")
		}
		for _, name := range field.Names {
			position := fset.PositionFor(name.Pos(), false)
			sources = append(sources, guardParameterSource{
				name: name.Name,
				position: ir.SourcePos{
					File:   position.Filename,
					Line:   position.Line,
					Column: position.Column,
				},
			})
		}
	}
	if len(sources) != 2 || sources[0].name != "state" || sources[1].name != "event" {
		return nil, nil, errors.New("Step declaration must bind state then event")
	}
	if declaration.Type.Results == nil || len(declaration.Type.Results.List) != 1 {
		return nil, nil, errors.New("Step must have one result")
	}
	result := declaration.Type.Results.List[0]
	if len(result.Names) != 0 || !isBoolSyntax(result.Type) {
		return nil, nil, errors.New("Step result must be an unnamed Bool")
	}
	return declaration, sources, nil
}

func fsmParameterBindings(fn *ir.Function, sources []guardParameterSource, sourcePath string) ([]ParameterBinding, error) {
	ordered := functionParameters(fn)
	if len(ordered) != len(sources) {
		return nil, fmt.Errorf("%w: Step has %d IR parameters, want %d", ErrMapping, len(ordered), len(sources))
	}
	bindings := make([]ParameterBinding, len(sources))
	for i, source := range sources {
		var matches []*ir.Value
		for _, value := range fn.Values {
			if value.Kind == ir.ValueParameter && sourcePositionMatches(value.Source, source.position, sourcePath) {
				matches = append(matches, value)
			}
		}
		if len(matches) != 1 {
			return nil, fmt.Errorf("%w: parameter %s has %d source-position matches, want 1", ErrMapping, source.name, len(matches))
		}
		if matches[0] != ordered[i] {
			return nil, fmt.Errorf("%w: parameter %s is not in signature order", ErrMapping, source.name)
		}
		bindings[i] = ParameterBinding{Value: matches[0].ID, Name: source.name}
	}
	return bindings, nil
}

func resolveGuardSource() (string, error) {
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok || thisFile == "" {
		return "", errors.New("could not locate refine.go")
	}
	root := filepath.Clean(filepath.Join(filepath.Dir(thisFile), "..", ".."))
	sourcePath, err := filepath.Abs(filepath.Join(root, "examples", "guard", "guard.go"))
	if err != nil {
		return "", fmt.Errorf("resolve production guard source: %w", err)
	}
	if _, err := os.Stat(sourcePath); err != nil {
		return "", fmt.Errorf("stat production guard source: %w", err)
	}
	return filepath.Clean(sourcePath), nil
}

func parseGuardDeclaration(file *ast.File, fset *token.FileSet) (*ast.FuncDecl, []guardParameterSource, error) {
	if file == nil || file.Name == nil || file.Name.Name != "guard" {
		return nil, nil, errors.New("production guard has the wrong package")
	}
	var declaration *ast.FuncDecl
	for _, decl := range file.Decls {
		candidate, ok := decl.(*ast.FuncDecl)
		if !ok || candidate.Recv != nil || candidate.Name.Name != "Allow" {
			continue
		}
		if declaration != nil {
			return nil, nil, errors.New("production guard has duplicate Allow declarations")
		}
		declaration = candidate
	}
	if declaration == nil || declaration.Type == nil || declaration.Type.Params == nil {
		return nil, nil, errors.New("production guard has no package-level Allow declaration")
	}

	var sources []guardParameterSource
	for _, field := range declaration.Type.Params.List {
		if !isBoolSyntax(field.Type) || len(field.Names) == 0 {
			return nil, nil, errors.New("Allow parameters must be named Bool parameters")
		}
		for _, name := range field.Names {
			position := fset.PositionFor(name.Pos(), false)
			sources = append(sources, guardParameterSource{
				name: name.Name,
				position: ir.SourcePos{
					File:   position.Filename,
					Line:   position.Line,
					Column: position.Column,
				},
			})
		}
	}
	if len(sources) != 2 || sources[0].name != "active" || sources[1].name != "pending" {
		return nil, nil, errors.New("Allow declaration must bind active then pending")
	}
	if declaration.Type.Results == nil || len(declaration.Type.Results.List) != 1 {
		return nil, nil, errors.New("Allow must have one result")
	}
	result := declaration.Type.Results.List[0]
	if len(result.Names) != 0 || !isBoolSyntax(result.Type) {
		return nil, nil, errors.New("Allow result must be unnamed Bool")
	}
	return declaration, sources, nil
}

func isBoolSyntax(expression ast.Expr) bool {
	identifier, ok := expression.(*ast.Ident)
	return ok && identifier.Name == "bool"
}

func guardParameterBindings(fn *ir.Function, sources []guardParameterSource, sourcePath string) ([]ParameterBinding, error) {
	ordered := functionParameters(fn)
	if len(ordered) != len(sources) {
		return nil, fmt.Errorf("%w: Allow has %d IR parameters, want %d", ErrMapping, len(ordered), len(sources))
	}
	bindings := make([]ParameterBinding, len(sources))
	for i, source := range sources {
		var matches []*ir.Value
		for _, value := range fn.Values {
			if value.Kind == ir.ValueParameter && sourcePositionMatches(value.Source, source.position, sourcePath) {
				matches = append(matches, value)
			}
		}
		if len(matches) != 1 {
			return nil, fmt.Errorf("%w: parameter %s has %d source-position matches, want 1", ErrMapping, source.name, len(matches))
		}
		if matches[0] != ordered[i] {
			return nil, fmt.Errorf("%w: parameter %s is not in signature order", ErrMapping, source.name)
		}
		bindings[i] = ParameterBinding{Value: matches[0].ID, Name: source.name}
	}
	return bindings, nil
}

func guardEntryMatches(got, want Entrypoint) bool {
	return got.PackagePath == want.PackagePath &&
		got.Name == want.Name &&
		got.ID == want.ID &&
		equalSignature(got.Signature, want.Signature) &&
		got.Source.SHA256 == want.Source.SHA256 &&
		sameSourcePath(got.Source.Path, want.Source.Path) &&
		got.Position.Line == want.Position.Line &&
		got.Position.Column == want.Position.Column &&
		sameSourcePath(got.Position.File, want.Position.File) &&
		equalParameterBindings(got.Params, want.Params)
}

func sourcePositionMatches(got, want ir.SourcePos, sourcePath string) bool {
	return got.Line == want.Line && got.Column == want.Column && sameSourcePath(got.File, sourcePath) && sameSourcePath(want.File, sourcePath)
}

func sameSourcePath(got, want string) bool {
	if got == "" || want == "" {
		return false
	}
	if filepath.Clean(got) == filepath.Clean(want) {
		return true
	}
	gotInfo, gotErr := os.Stat(got)
	wantInfo, wantErr := os.Stat(want)
	return gotErr == nil && wantErr == nil && os.SameFile(gotInfo, wantInfo)
}

// matchProductionSourcePath also resolves relative claims against the current
// directory when a file cannot be statted. If that resolution itself fails
// (for example, the working directory was deleted), dispatch must fail closed
// rather than letting generic identity validation ignore a nested path claim.
func matchProductionSourcePath(claimed, production string) (bool, error) {
	if claimed == "" || production == "" {
		return false, nil
	}
	if sameSourcePath(claimed, production) {
		return true, nil
	}
	claimedAbs, err := filepath.Abs(claimed)
	if err != nil {
		return false, fmt.Errorf("%w: resolve claimed source path %q: %v", ErrIdentity, claimed, err)
	}
	productionAbs, err := filepath.Abs(production)
	if err != nil {
		return false, fmt.Errorf("%w: resolve production source path %q: %v", ErrIdentity, production, err)
	}
	return filepath.Clean(claimedAbs) == filepath.Clean(productionAbs), nil
}

// checkPinnedExtractedValues pins both the extractor-assigned value IDs and
// the stored value order. The expected pointers preserve source-bound parameter
// roles while rejecting semantic reordering or consistent renaming.
func checkPinnedExtractedValues(fn *ir.Function, name string, want ...*ir.Value) error {
	if len(fn.Values) != len(want) {
		return fmt.Errorf("%w: %s has %d values, want extracted sequence of %d", ErrMapping, name, len(fn.Values), len(want))
	}
	for i, expected := range want {
		got := fn.Values[i]
		wantID := ir.ValueID(fmt.Sprintf("v%d", i))
		if got != expected || got.ID != wantID {
			return fmt.Errorf("%w: %s fn.Values sequence differs from fresh extraction at index %d: got value %q, want extracted ID %q in pinned order", ErrMapping, name, i, got.ID, wantID)
		}
	}
	return nil
}

func checkFSMCFG(fn *ir.Function, bindings []ParameterBinding) error {
	if len(bindings) != 2 {
		return fmt.Errorf("%w: Step needs state and event bindings", ErrMapping)
	}
	ordered := functionParameters(fn)
	if len(ordered) != 2 || ordered[0].ID != bindings[0].Value || ordered[1].ID != bindings[1].Value {
		return fmt.Errorf("%w: Step parameters are not in state,event signature order", ErrMapping)
	}
	state, event := ordered[0], ordered[1]
	if len(fn.Blocks) != 3 || fn.Entry == nil || fn.Entry.ID != "b0" || fn.Blocks[0] != fn.Entry {
		return fmt.Errorf("%w: Step must have exactly three extracted blocks with b0 as the first entry", ErrMapping)
	}
	entry := fn.Entry
	if len(entry.Instructions) != 1 || entry.Instructions[0].Op != ir.OpBranch || entry.Instructions[0].Result != nil {
		return fmt.Errorf("%w: Step entry must contain only a branch", ErrMapping)
	}
	branch := entry.Instructions[0]
	if len(branch.Operands) != 1 || branch.Operands[0] != state {
		return fmt.Errorf("%w: Step entry branch must use source-bound state", ErrMapping)
	}
	if len(entry.Successors) != 2 || entry.Successors[0] == nil || entry.Successors[1] == nil || entry.Successors[0] == entry.Successors[1] {
		return fmt.Errorf("%w: Step branch must have distinct true and false successors", ErrMapping)
	}
	trueBlock, merge := entry.Successors[0], entry.Successors[1]
	if trueBlock == entry || merge == entry || trueBlock == merge {
		return fmt.Errorf("%w: Step branch destinations do not form the pinned three-block CFG", ErrMapping)
	}
	if trueBlock.ID != "b1" || merge.ID != "b2" || fn.Blocks[1] != trueBlock || fn.Blocks[2] != merge {
		return fmt.Errorf("%w: Step blocks do not match extracted b0/b1/b2 order", ErrMapping)
	}
	if len(trueBlock.Instructions) != 1 || len(trueBlock.Successors) != 1 || trueBlock.Successors[0] != merge {
		return fmt.Errorf("%w: Step true block must be one jump to the merge", ErrMapping)
	}
	jump := trueBlock.Instructions[0]
	if jump.Op != ir.OpJump || jump.Result != nil || len(jump.Operands) != 0 {
		return fmt.Errorf("%w: Step true-block instruction must be a jump", ErrMapping)
	}
	if len(merge.Instructions) != 2 || len(merge.Successors) != 0 {
		return fmt.Errorf("%w: Step merge must contain phi/return and no successors", ErrMapping)
	}
	phiInstruction, returnInstruction := merge.Instructions[0], merge.Instructions[1]
	if phiInstruction.Op != ir.OpPhi || phiInstruction.Result == nil || phiInstruction.Phi == nil ||
		phiInstruction.Result.Kind != ir.ValuePhi || phiInstruction.Result.Type != ir.TypeBool ||
		phiInstruction.Phi.Result != phiInstruction.Result || len(phiInstruction.Operands) != 0 || len(phiInstruction.Phi.Inputs) != 2 {
		return fmt.Errorf("%w: Step merge first instruction must be a two-input Boolean phi", ErrMapping)
	}

	var falseValue *ir.Value
	for _, value := range fn.Values {
		if value.Kind == ir.ValueConstant && value.Type == ir.TypeBool && value.Constant != nil &&
			value.Constant.Type == ir.TypeBool && !value.Constant.Bool {
			if falseValue != nil {
				return fmt.Errorf("%w: Step has more than one false Boolean constant", ErrMapping)
			}
			falseValue = value
		}
	}
	if falseValue == nil {
		return fmt.Errorf("%w: Step has no false Boolean constant", ErrMapping)
	}
	inputs := phiInstruction.Phi.Inputs
	if inputs[0].Block != entry || inputs[0].Value != falseValue ||
		inputs[1].Block != trueBlock || inputs[1].Value != event {
		return fmt.Errorf("%w: Step phi input order differs from fresh extraction: want [(entry,%s),(true block,%s)]", ErrMapping, falseValue.ID, event.ID)
	}
	if returnInstruction.Op != ir.OpReturn || returnInstruction.Result != nil ||
		len(returnInstruction.Operands) != 1 || returnInstruction.Operands[0] != phiInstruction.Result {
		return fmt.Errorf("%w: Step merge second instruction must return the phi result", ErrMapping)
	}

	return checkPinnedExtractedValues(fn, "Step", state, event, phiInstruction.Result, falseValue)
}

func isFSMRootTerm(term tt.Term, stateName, eventName string) bool {
	conditional, ok := guardIf(term)
	return ok && isGuardVar(conditional.Condition, stateName) &&
		isGuardVar(conditional.Then, eventName) && isGuardBool(conditional.Else, false)
}

func checkGuardCFG(fn *ir.Function, bindings []ParameterBinding) error {
	if len(bindings) != 2 {
		return fmt.Errorf("%w: Allow needs active and pending bindings", ErrMapping)
	}
	ordered := functionParameters(fn)
	if len(ordered) != 2 || ordered[0].ID != bindings[0].Value || ordered[1].ID != bindings[1].Value {
		return fmt.Errorf("%w: Allow parameters are not in active,pending signature order", ErrMapping)
	}
	if len(fn.Blocks) != 3 || fn.Entry == nil || fn.Entry.ID != "b0" {
		return fmt.Errorf("%w: Allow must have exactly three blocks and entry b0", ErrMapping)
	}
	for i, block := range fn.Blocks {
		wantID := ir.BlockID(fmt.Sprintf("b%d", i))
		if block.ID != wantID || (i == 0 && block != fn.Entry) {
			return fmt.Errorf("%w: Allow stored block sequence differs from fresh extraction at index %d: got ID %q, want %q", ErrMapping, i, block.ID, wantID)
		}
	}
	registered := make(map[*ir.Block]struct{}, len(fn.Blocks))
	for _, block := range fn.Blocks {
		registered[block] = struct{}{}
	}
	reachable := make(map[*ir.Block]struct{}, len(fn.Blocks))
	worklist := []*ir.Block{fn.Entry}
	for len(worklist) != 0 {
		block := worklist[0]
		worklist = worklist[1:]
		if block == nil {
			return fmt.Errorf("%w: Allow has a nil reachable block", ErrMapping)
		}
		if _, seen := reachable[block]; seen {
			continue
		}
		if _, ok := registered[block]; !ok {
			return fmt.Errorf("%w: Allow successor is outside the function", ErrMapping)
		}
		reachable[block] = struct{}{}
		worklist = append(worklist, block.Successors...)
	}
	if len(reachable) != 3 {
		return fmt.Errorf("%w: Allow must have exactly three entry-reachable blocks", ErrMapping)
	}

	entry := fn.Entry
	if len(entry.Instructions) != 1 || entry.Instructions[0].Op != ir.OpBranch || entry.Instructions[0].Result != nil {
		return fmt.Errorf("%w: Allow entry must contain only a branch", ErrMapping)
	}
	branch := entry.Instructions[0]
	if len(branch.Operands) != 1 || branch.Operands[0] != ordered[1] {
		return fmt.Errorf("%w: Allow entry branch must use source-bound pending", ErrMapping)
	}
	if len(entry.Successors) != 2 || entry.Successors[0] == nil || entry.Successors[1] == nil || entry.Successors[0] == entry.Successors[1] {
		return fmt.Errorf("%w: Allow branch must have distinct true and false successors", ErrMapping)
	}
	trueBlock, falseBlock := entry.Successors[0], entry.Successors[1]
	if trueBlock != fn.Blocks[1] || falseBlock != fn.Blocks[2] {
		return fmt.Errorf("%w: Allow stored block sequence and ordered successors differ from fresh extraction: want b0->[b1,b2]", ErrMapping)
	}
	if err := checkGuardReturn(trueBlock, bindings, true); err != nil {
		return err
	}
	if err := checkGuardReturn(falseBlock, bindings, false); err != nil {
		return err
	}

	falseConstant := trueBlock.Instructions[0].Operands[0]
	return checkPinnedExtractedValues(fn, "Allow", ordered[0], ordered[1], falseConstant)
}

func checkGuardReturn(block *ir.Block, bindings []ParameterBinding, wantFalse bool) error {
	if block == nil || len(block.Instructions) != 1 || len(block.Successors) != 0 {
		return fmt.Errorf("%w: Allow return block has extra instructions or successors", ErrMapping)
	}
	instruction := block.Instructions[0]
	if instruction.Op != ir.OpReturn || instruction.Result != nil || len(instruction.Operands) != 1 || instruction.Operands[0] == nil {
		return fmt.Errorf("%w: Allow return block must contain only a one-result return", ErrMapping)
	}
	operand := instruction.Operands[0]
	if wantFalse {
		if operand.Kind != ir.ValueConstant || operand.Type != ir.TypeBool || operand.Constant == nil || operand.Constant.Type != ir.TypeBool || operand.Constant.Bool {
			return fmt.Errorf("%w: Allow true successor must return constant false", ErrMapping)
		}
		return nil
	}
	if operand.ID != bindings[0].Value {
		return fmt.Errorf("%w: Allow false successor must return active", ErrMapping)
	}
	return nil
}

func isGuardRootTerm(term tt.Term, activeName, pendingName string) bool {
	conditional, ok := guardIf(term)
	if !ok || !isGuardVar(conditional.Condition, pendingName) || !isGuardBool(conditional.Then, false) || !isGuardVar(conditional.Else, activeName) {
		return false
	}
	return true
}

func guardIf(term tt.Term) (tt.If, bool) {
	switch value := term.(type) {
	case tt.If:
		return value, true
	case *tt.If:
		if value != nil {
			return *value, true
		}
	}
	return tt.If{}, false
}

func isGuardVar(term tt.Term, name string) bool {
	switch value := term.(type) {
	case tt.Var:
		return value.Name == name
	case *tt.Var:
		return value != nil && value.Name == name
	default:
		return false
	}
}

func isGuardBool(term tt.Term, want bool) bool {
	switch value := term.(type) {
	case tt.BoolConst:
		return value.Value == want
	case *tt.BoolConst:
		return value != nil && value.Value == want
	default:
		return false
	}
}
