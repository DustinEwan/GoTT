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

	"github.com/DustinEwan/GoTT/internal/ir"
	todoproof "github.com/DustinEwan/GoTT/internal/proofs/todo"
	"github.com/DustinEwan/GoTT/internal/tt"
)

const (
	todoPackagePath = "github.com/DustinEwan/GoTT/examples/todo"
	todoNextID      = todoPackagePath + ".Next"
	todoResetID     = todoPackagePath + ".Reset"
	// todoSourceSHA256 pins the complete production core.go, including both
	// declarations and bodies. It is staleness metadata, not a proof rule.
	todoSourceSHA256 = "f5d56a97162f6ea98aa26f2b2ef0401f6e5fc1d0bd43072bec553968a3291aa7"
)

type todoTarget uint8

const (
	todoTargetUnknown todoTarget = iota
	todoTargetNext
	todoTargetReset
)

type todoParameterSpec struct {
	name   string
	line   int
	column int
}

type todoTargetSpec struct {
	name              string
	id                string
	declarationLine   int
	declarationColumn int
	parameters        []todoParameterSpec
	model             func() tt.Term
	expected          func() tt.Term
	certificate       func() tt.Proof
}

var todoNextSpec = todoTargetSpec{
	name:              "Next",
	id:                todoNextID,
	declarationLine:   3,
	declarationColumn: 6,
	parameters: []todoParameterSpec{
		{name: "done", line: 3, column: 11},
		{name: "toggle", line: 3, column: 17},
	},
	model:       todoproof.NextTerm,
	expected:    todoproof.ExpectedNextTerm,
	certificate: todoproof.NextCertificate,
}

var todoResetSpec = todoTargetSpec{
	name:              "Reset",
	id:                todoResetID,
	declarationLine:   10,
	declarationColumn: 6,
	parameters: []todoParameterSpec{
		{name: "done", line: 10, column: 12},
		{name: "reset", line: 10, column: 18},
	},
	model:       todoproof.ResetTerm,
	expected:    todoproof.ExpectedResetTerm,
	certificate: todoproof.ResetCertificate,
}

func todoSpec(target todoTarget) (todoTargetSpec, bool) {
	switch target {
	case todoTargetNext:
		return todoNextSpec, true
	case todoTargetReset:
		return todoResetSpec, true
	default:
		return todoTargetSpec{}, false
	}
}

// CheckTodoNextRefinement checks a certificate only against the pinned
// production Next function. It always performs source, identity, declaration,
// parameter, exact-CFG, mapping, provenance, and independent-property checks;
// it has no generic or synthetic fallback.
func CheckTodoNextRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error {
	return checkTodoNextRefinementWithResolver(fn, want, mapping, property, resolveTodoSource)
}

// CheckTodoResetRefinement checks a certificate only against the pinned
// production Reset function. Reset is deliberately separate from Allow even
// though their reachable role graphs collide.
func CheckTodoResetRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error {
	return checkTodoResetRefinementWithResolver(fn, want, mapping, property, resolveTodoSource)
}

func checkTodoNextRefinementWithResolver(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property, resolve refinementSourceResolver) error {
	return checkPinnedTodoRefinementWithResolver(fn, want, mapping, property, todoTargetNext, resolve)
}

func checkTodoResetRefinementWithResolver(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property, resolve refinementSourceResolver) error {
	return checkPinnedTodoRefinementWithResolver(fn, want, mapping, property, todoTargetReset, resolve)
}

// checkTodoRefinementWithResolver is the common dispatch target. It resolves
// the pinned source once, determines whether the retained information selects
// Next or Reset, and then runs the same unconditional pinned checker as the
// corresponding exported API.
func checkTodoRefinementWithResolver(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property, resolve refinementSourceResolver) error {
	if err := preflightRefinementFunction(fn); err != nil {
		return err
	}
	if mapping == nil {
		return fmt.Errorf("%w: nil mapping", ErrMapping)
	}
	sourcePath, actualSource, err := loadTodoProductionSource(resolve)
	if err != nil {
		return err
	}
	target, err := inferTodoTarget(fn, want, mapping, sourcePath)
	if err != nil {
		return err
	}
	return checkPinnedTodoRefinementWithSource(fn, want, mapping, property, target, sourcePath, actualSource)
}

func checkPinnedTodoRefinementWithResolver(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property, target todoTarget, resolve refinementSourceResolver) error {
	if err := preflightRefinementFunction(fn); err != nil {
		return err
	}
	if mapping == nil {
		return fmt.Errorf("%w: nil mapping", ErrMapping)
	}
	sourcePath, actualSource, err := loadTodoProductionSource(resolve)
	if err != nil {
		return err
	}
	return checkPinnedTodoRefinementWithSource(fn, want, mapping, property, target, sourcePath, actualSource)
}

func loadTodoProductionSource(resolve refinementSourceResolver) (string, ir.SourceFile, error) {
	if resolve == nil {
		return "", ir.SourceFile{}, fmt.Errorf("%w: nil production todo source resolver", ErrIdentity)
	}
	sourcePath, err := resolve()
	if err != nil {
		return "", ir.SourceFile{}, fmt.Errorf("%w: resolve production todo source: %w", ErrIdentity, err)
	}
	actualSource, err := ir.HashFile(sourcePath)
	if err != nil {
		return "", ir.SourceFile{}, fmt.Errorf("%w: hash production todo source: %w", ErrIdentity, err)
	}
	if hex.EncodeToString(actualSource.SHA256[:]) != todoSourceSHA256 {
		return "", ir.SourceFile{}, fmt.Errorf("%w: production todo SHA-256 is %x, want %s", ErrIdentity, actualSource.SHA256, todoSourceSHA256)
	}
	return sourcePath, actualSource, nil
}

func checkPinnedTodoRefinementWithSource(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property, target todoTarget, sourcePath string, actualSource ir.SourceFile) error {
	spec, ok := todoSpec(target)
	if !ok {
		return fmt.Errorf("%w: unknown pinned todo target", ErrIdentity)
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, sourcePath, nil, 0)
	if err != nil {
		return fmt.Errorf("%w: parse production todo source: %v", ErrIdentity, err)
	}
	declaration, parameterSources, err := parseTodoDeclaration(file, fset, spec)
	if err != nil {
		return fmt.Errorf("%w: %v", ErrIdentity, err)
	}
	declarationPosition := fset.PositionFor(declaration.Name.Pos(), false)
	expected := Entrypoint{
		PackagePath: todoPackagePath,
		Name:        spec.name,
		ID:          spec.id,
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
		return fmt.Errorf("%w: extracted %s identity or declaration differs from production source", ErrIdentity, spec.name)
	}

	bindings, err := todoParameterBindings(fn, parameterSources, sourcePath, spec.name)
	if err != nil {
		return err
	}
	expected.Params = bindings
	if !guardEntryMatches(want, expected) {
		return fmt.Errorf("%w: want entrypoint differs from pinned %s", ErrIdentity, spec.name)
	}
	if !guardEntryMatches(mapping.Entry, expected) {
		return fmt.Errorf("%w: mapping entrypoint differs from pinned %s", ErrIdentity, spec.name)
	}
	if mapping.Root == nil {
		return fmt.Errorf("%w: nil root", ErrMapping)
	}

	switch target {
	case todoTargetNext:
		if err := checkTodoNextCFG(fn, bindings); err != nil {
			return err
		}
	case todoTargetReset:
		if err := checkTodoResetCFG(fn, bindings); err != nil {
			return err
		}
	}
	if err := validateWholeInputSourceProvenance(fn, want); err != nil {
		return err
	}

	// The certificate checker independently derives every local rule and
	// checks complete path-specific value coverage. No Translate-produced term
	// or reflexivity property is used as the production property.
	checker, err := newCertificateChecker(fn, bindings)
	if err != nil {
		return err
	}
	if err := checker.checkRoot(mapping.Root); err != nil {
		return err
	}
	if !reflect.DeepEqual(mapping.Root.Term, spec.model()) {
		return fmt.Errorf("%w: root is not structurally pinned %s model", ErrMapping, spec.name)
	}
	pinnedProperty := Property{Expected: spec.expected(), Proof: spec.certificate()}
	if !reflect.DeepEqual(property, pinnedProperty) {
		return fmt.Errorf("%w: property differs from the pinned %s property", ErrMapping, spec.name)
	}
	return checkProperty(checker.ttEnv, mapping.Root.Term, pinnedProperty)
}

type todoParameterSource struct {
	name     string
	position ir.SourcePos
}

func parseTodoDeclaration(file *ast.File, fset *token.FileSet, spec todoTargetSpec) (*ast.FuncDecl, []todoParameterSource, error) {
	if file == nil || file.Name == nil || file.Name.Name != "todo" {
		return nil, nil, errors.New("production todo has the wrong package")
	}
	var declaration *ast.FuncDecl
	for _, decl := range file.Decls {
		candidate, ok := decl.(*ast.FuncDecl)
		if !ok || candidate.Recv != nil || candidate.Name == nil || candidate.Name.Name != spec.name {
			continue
		}
		if declaration != nil {
			return nil, nil, fmt.Errorf("production todo has duplicate %s declarations", spec.name)
		}
		declaration = candidate
	}
	if declaration == nil || declaration.Type == nil || declaration.Type.Params == nil {
		return nil, nil, fmt.Errorf("production todo has no package-level %s declaration", spec.name)
	}
	if declaration.Type.TypeParams != nil {
		return nil, nil, fmt.Errorf("production %s must not be generic", spec.name)
	}
	declarationPosition := fset.PositionFor(declaration.Name.Pos(), false)
	if declarationPosition.Line != spec.declarationLine || declarationPosition.Column != spec.declarationColumn {
		return nil, nil, fmt.Errorf("%s declaration position is %d:%d, want %d:%d", spec.name, declarationPosition.Line, declarationPosition.Column, spec.declarationLine, spec.declarationColumn)
	}

	var sources []todoParameterSource
	for _, field := range declaration.Type.Params.List {
		if field == nil || !isBoolSyntax(field.Type) || len(field.Names) == 0 {
			return nil, nil, fmt.Errorf("%s parameters must be named Bool parameters", spec.name)
		}
		for _, name := range field.Names {
			if name == nil {
				return nil, nil, fmt.Errorf("%s has a nil parameter identifier", spec.name)
			}
			position := fset.PositionFor(name.Pos(), false)
			sources = append(sources, todoParameterSource{
				name: name.Name,
				position: ir.SourcePos{
					File:   position.Filename,
					Line:   position.Line,
					Column: position.Column,
				},
			})
		}
	}
	if len(sources) != len(spec.parameters) {
		return nil, nil, fmt.Errorf("%s has %d parameters, want %d", spec.name, len(sources), len(spec.parameters))
	}
	for i, want := range spec.parameters {
		got := sources[i]
		if got.name != want.name || got.position.Line != want.line || got.position.Column != want.column {
			return nil, nil, fmt.Errorf("%s parameter %d is %s at %d:%d, want %s at %d:%d", spec.name, i, got.name, got.position.Line, got.position.Column, want.name, want.line, want.column)
		}
	}
	if declaration.Type.Results == nil || len(declaration.Type.Results.List) != 1 {
		return nil, nil, fmt.Errorf("%s must have one result", spec.name)
	}
	result := declaration.Type.Results.List[0]
	if result == nil || len(result.Names) != 0 || !isBoolSyntax(result.Type) {
		return nil, nil, fmt.Errorf("%s result must be an unnamed Bool", spec.name)
	}
	return declaration, sources, nil
}

func todoParameterBindings(fn *ir.Function, sources []todoParameterSource, sourcePath, name string) ([]ParameterBinding, error) {
	ordered := functionParameters(fn)
	if len(ordered) != len(sources) {
		return nil, fmt.Errorf("%w: %s has %d IR parameters, want %d", ErrMapping, name, len(ordered), len(sources))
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

func checkTodoNextCFG(fn *ir.Function, bindings []ParameterBinding) error {
	if len(bindings) != 2 {
		return fmt.Errorf("%w: Next needs done and toggle bindings", ErrMapping)
	}
	ordered := functionParameters(fn)
	if len(ordered) != 2 || ordered[0].ID != bindings[0].Value || ordered[1].ID != bindings[1].Value {
		return fmt.Errorf("%w: Next parameters are not in done,toggle signature order", ErrMapping)
	}
	done, toggle := ordered[0], ordered[1]
	if len(fn.Blocks) != 3 || fn.Entry == nil || fn.Entry.ID != "b0" || fn.Blocks[0] != fn.Entry {
		return fmt.Errorf("%w: Next must have exactly three extracted blocks with b0 as the first entry", ErrMapping)
	}
	for i, block := range fn.Blocks {
		wantID := ir.BlockID(fmt.Sprintf("b%d", i))
		if block.ID != wantID {
			return fmt.Errorf("%w: Next stored block sequence differs at index %d", ErrMapping, i)
		}
	}
	entry := fn.Entry
	if len(entry.Instructions) != 1 || entry.Instructions[0].Op != ir.OpBranch || entry.Instructions[0].Result != nil {
		return fmt.Errorf("%w: Next entry must contain only a branch", ErrMapping)
	}
	branch := entry.Instructions[0]
	if len(branch.Operands) != 1 || branch.Operands[0] != toggle {
		return fmt.Errorf("%w: Next entry branch must use source-bound toggle", ErrMapping)
	}
	if len(entry.Successors) != 2 || entry.Successors[0] == nil || entry.Successors[1] == nil || entry.Successors[0] == entry.Successors[1] {
		return fmt.Errorf("%w: Next branch must have distinct true and false successors", ErrMapping)
	}
	trueBlock, falseBlock := entry.Successors[0], entry.Successors[1]
	if trueBlock != fn.Blocks[1] || falseBlock != fn.Blocks[2] || trueBlock.ID != "b1" || falseBlock.ID != "b2" {
		return fmt.Errorf("%w: Next ordered CFG must be b0->[b1,b2]", ErrMapping)
	}
	if len(trueBlock.Instructions) != 2 || len(trueBlock.Successors) != 0 {
		return fmt.Errorf("%w: Next true arm must contain Not/return and no successors", ErrMapping)
	}
	notInstruction, trueReturn := trueBlock.Instructions[0], trueBlock.Instructions[1]
	if notInstruction.Op != ir.OpNot || notInstruction.Result == nil || notInstruction.Result.Kind != ir.ValueInstruction ||
		notInstruction.Result.Type != ir.TypeBool || len(notInstruction.Operands) != 1 || notInstruction.Operands[0] != done {
		return fmt.Errorf("%w: Next true arm must negate source-bound done", ErrMapping)
	}
	notValue := notInstruction.Result
	if trueReturn.Op != ir.OpReturn || trueReturn.Result != nil || len(trueReturn.Operands) != 1 || trueReturn.Operands[0] != notValue {
		return fmt.Errorf("%w: Next true arm must return the negation result", ErrMapping)
	}
	if len(falseBlock.Instructions) != 1 || len(falseBlock.Successors) != 0 {
		return fmt.Errorf("%w: Next false arm must contain only return and no successors", ErrMapping)
	}
	falseReturn := falseBlock.Instructions[0]
	if falseReturn.Op != ir.OpReturn || falseReturn.Result != nil || len(falseReturn.Operands) != 1 || falseReturn.Operands[0] != done {
		return fmt.Errorf("%w: Next false arm must return source-bound done", ErrMapping)
	}
	if err := checkPinnedExtractedValues(fn, "Next", done, toggle, notValue); err != nil {
		return err
	}
	return checkAcyclicReachableCFG(fn)
}

func checkTodoResetCFG(fn *ir.Function, bindings []ParameterBinding) error {
	if len(bindings) != 2 {
		return fmt.Errorf("%w: Reset needs done and reset bindings", ErrMapping)
	}
	ordered := functionParameters(fn)
	if len(ordered) != 2 || ordered[0].ID != bindings[0].Value || ordered[1].ID != bindings[1].Value {
		return fmt.Errorf("%w: Reset parameters are not in done,reset signature order", ErrMapping)
	}
	done, reset := ordered[0], ordered[1]
	if len(fn.Blocks) != 3 || fn.Entry == nil || fn.Entry.ID != "b0" || fn.Blocks[0] != fn.Entry {
		return fmt.Errorf("%w: Reset must have exactly three extracted blocks with b0 as the first entry", ErrMapping)
	}
	for i, block := range fn.Blocks {
		wantID := ir.BlockID(fmt.Sprintf("b%d", i))
		if block.ID != wantID {
			return fmt.Errorf("%w: Reset stored block sequence differs at index %d", ErrMapping, i)
		}
	}
	entry := fn.Entry
	if len(entry.Instructions) != 1 || entry.Instructions[0].Op != ir.OpBranch || entry.Instructions[0].Result != nil {
		return fmt.Errorf("%w: Reset entry must contain only a branch", ErrMapping)
	}
	branch := entry.Instructions[0]
	if len(branch.Operands) != 1 || branch.Operands[0] != reset {
		return fmt.Errorf("%w: Reset entry branch must use source-bound reset", ErrMapping)
	}
	if len(entry.Successors) != 2 || entry.Successors[0] == nil || entry.Successors[1] == nil || entry.Successors[0] == entry.Successors[1] {
		return fmt.Errorf("%w: Reset branch must have distinct true and false successors", ErrMapping)
	}
	trueBlock, falseBlock := entry.Successors[0], entry.Successors[1]
	if trueBlock != fn.Blocks[1] || falseBlock != fn.Blocks[2] || trueBlock.ID != "b1" || falseBlock.ID != "b2" {
		return fmt.Errorf("%w: Reset ordered CFG must be b0->[b1,b2]", ErrMapping)
	}
	if len(trueBlock.Instructions) != 1 || len(trueBlock.Successors) != 0 {
		return fmt.Errorf("%w: Reset true arm must contain only return and no successors", ErrMapping)
	}
	trueReturn := trueBlock.Instructions[0]
	if trueReturn.Op != ir.OpReturn || trueReturn.Result != nil || len(trueReturn.Operands) != 1 {
		return fmt.Errorf("%w: Reset true arm must be a one-result return", ErrMapping)
	}
	falseConstant := trueReturn.Operands[0]
	if falseConstant.Kind != ir.ValueConstant || falseConstant.Type != ir.TypeBool || falseConstant.Constant == nil ||
		falseConstant.Constant.Type != ir.TypeBool || falseConstant.Constant.Bool {
		return fmt.Errorf("%w: Reset true arm must return constant false", ErrMapping)
	}
	if len(falseBlock.Instructions) != 1 || len(falseBlock.Successors) != 0 {
		return fmt.Errorf("%w: Reset false arm must contain only return and no successors", ErrMapping)
	}
	falseReturn := falseBlock.Instructions[0]
	if falseReturn.Op != ir.OpReturn || falseReturn.Result != nil || len(falseReturn.Operands) != 1 || falseReturn.Operands[0] != done {
		return fmt.Errorf("%w: Reset false arm must return source-bound done", ErrMapping)
	}
	if err := checkPinnedExtractedValues(fn, "Reset", done, reset, falseConstant); err != nil {
		return err
	}
	return checkAcyclicReachableCFG(fn)
}

// hasTodoNextPinnedShape is intentionally only a Next sentinel. It recognizes
// the Not/return arm and the other return arm by graph roles, ignoring SSA IDs,
// stored block/value order, successor order, and instruction order. Reset has
// no Not arm and therefore must never be selected from the Allow shape alone.
func hasTodoNextPinnedShape(fn *ir.Function) bool {
	if !pinnedShapePreflight(fn) {
		return false
	}
	entry, _, condition, ok := pinnedShapeEntryBranch(fn)
	if !ok || condition == nil || condition.Kind != ir.ValueParameter {
		return false
	}
	var notOperands, directOperands []*ir.Value
	for _, block := range entry.Successors {
		if block == nil || len(block.Successors) != 0 {
			continue
		}
		var notInstruction, returnInstruction *ir.Instruction
		notCount, returnCount := 0, 0
		for _, instruction := range block.Instructions {
			if instruction == nil {
				continue
			}
			switch instruction.Op {
			case ir.OpNot:
				notCount++
				notInstruction = instruction
			case ir.OpReturn:
				returnCount++
				returnInstruction = instruction
			}
		}
		if notCount == 1 && returnCount == 1 && notInstruction != nil && returnInstruction != nil && len(block.Instructions) == 2 &&
			len(notInstruction.Operands) == 1 && notInstruction.Result != nil && notInstruction.Result.Kind == ir.ValueInstruction &&
			notInstruction.Result.Type == ir.TypeBool && len(returnInstruction.Operands) == 1 && returnInstruction.Operands[0] == notInstruction.Result {
			operand := notInstruction.Operands[0]
			if operand != nil && operand.Kind == ir.ValueParameter && operand != condition && operand.Type == ir.TypeBool {
				notOperands = append(notOperands, operand)
				continue
			}
		}
		if len(block.Instructions) == 1 && returnInstruction != nil && returnInstruction.Op == ir.OpReturn &&
			returnInstruction.Result == nil && len(returnInstruction.Operands) == 1 {
			directOperands = append(directOperands, returnInstruction.Operands[0])
		}
	}
	// The direct arm must return the same parameter that the Not arm negates.
	// This is what distinguishes Next from the non-production `if flag { return
	// !value }; return false` shape used by existing provenance tests.
	for _, active := range notOperands {
		for _, direct := range directOperands {
			if active == direct {
				return true
			}
		}
	}
	return false
}

// isTodoIdentity treats any retained Todo identity component as a production
// claim. The common checker subsequently rejects incomplete or conflicting
// target information instead of allowing a generic or synthetic fallback.
func isTodoIdentity(packagePath, name, id string) bool {
	return packagePath == todoPackagePath || name == "Next" || name == "Reset" || id == todoNextID || id == todoResetID
}

func shouldCheckTodoRefinementWithResolver(fn *ir.Function, want Entrypoint, mapping *Mapping, allowSynthetic bool, resolve refinementSourceResolver) (bool, error) {
	return shouldCheckTodoRefinementWithResolverAndFallback(fn, want, mapping, allowSynthetic, resolve, false)
}

func shouldCheckTodoRefinementWithResolverAndFallback(fn *ir.Function, want Entrypoint, mapping *Mapping, allowSynthetic bool, resolve refinementSourceResolver, deferFallback bool) (bool, error) {
	if mapping == nil {
		return false, nil
	}
	if isTodoIdentity(fn.PackagePath, fn.Name, fn.ID) ||
		isTodoIdentity(want.PackagePath, want.Name, want.ID) ||
		isTodoIdentity(mapping.Entry.PackagePath, mapping.Entry.Name, mapping.Entry.ID) {
		return true, nil
	}

	nextShape := hasTodoNextPinnedShape(fn)
	metadata := inspectRefinementSourceMetadata(fn, want, mapping.Entry)
	if !metadata.present && allowSynthetic && !nextShape {
		// In particular, an Allow/Reset-shaped graph is not a Todo Next
		// sentinel. It remains available to Guard dispatch and fails closed
		// there when its production provenance was erased.
		if deferFallback {
			return false, nil
		}
		if err := checkAcyclicReachableCFG(fn); err != nil {
			return false, err
		}
		return false, nil
	}
	if resolve == nil {
		return false, fmt.Errorf("%w: nil production todo source resolver", ErrIdentity)
	}
	todoSource, err := resolve()
	if err != nil {
		return false, fmt.Errorf("%w: resolve production todo source: %w", ErrIdentity, err)
	}
	for _, path := range metadata.paths {
		matches, err := matchProductionSourcePath(path, todoSource)
		if err != nil {
			return false, err
		}
		if matches {
			return true, nil
		}
	}
	if nextShape {
		// Next is the sole shape-only sentinel. Reset/Allow deliberately does
		// not have an equivalent shape-only route.
		return true, nil
	}
	return false, nil
}

// inferTodoTarget combines identity claims from all three representations.
// A shape can supply a target only for Next's dedicated sentinel, or for Reset
// when Todo identity/core.go provenance is also present. Missing, conflicting,
// or ambiguous target information is always an identity error.
func inferTodoTarget(fn *ir.Function, want Entrypoint, mapping *Mapping, sourcePath string) (todoTarget, error) {
	target := todoTargetUnknown
	seenTodoIdentity := false
	for _, entry := range []Entrypoint{
		{PackagePath: fn.PackagePath, Name: fn.Name, ID: fn.ID},
		want,
		mapping.Entry,
	} {
		if isTodoIdentity(entry.PackagePath, entry.Name, entry.ID) {
			seenTodoIdentity = true
		}
		claim, conflict := todoIdentityTarget(entry)
		if conflict {
			return todoTargetUnknown, fmt.Errorf("%w: conflicting or foreign Todo target identity", ErrIdentity)
		}
		if claim != todoTargetUnknown {
			if target != todoTargetUnknown && target != claim {
				return todoTargetUnknown, fmt.Errorf("%w: Next/Reset target claims conflict", ErrIdentity)
			}
			target = claim
		}
	}
	if target != todoTargetUnknown {
		return target, nil
	}

	nextShape := hasTodoNextPinnedShape(fn)
	resetShape := hasGuardPinnedShape(fn)
	if nextShape && !resetShape {
		return todoTargetNext, nil
	}
	if resetShape && !nextShape && seenTodoIdentity {
		return todoTargetReset, nil
	}
	if resetShape && !nextShape {
		// The common dispatcher has already established that core.go
		// provenance selected Todo. Recheck it here so this internal helper
		// cannot accidentally turn an Allow shape into a Reset claim by itself.
		for _, path := range inspectRefinementSourceMetadata(fn, want, mapping.Entry).paths {
			matches, err := matchProductionSourcePath(path, sourcePath)
			if err != nil {
				return todoTargetUnknown, err
			}
			if matches {
				return todoTargetReset, nil
			}
		}
	}
	return todoTargetUnknown, fmt.Errorf("%w: insufficient or ambiguous Todo target information", ErrIdentity)
}

func todoIdentityTarget(entry Entrypoint) (todoTarget, bool) {
	target := todoTargetUnknown
	claim := func(candidate todoTarget) bool {
		if target != todoTargetUnknown && target != candidate {
			return false
		}
		target = candidate
		return true
	}
	if entry.PackagePath != "" && entry.PackagePath != todoPackagePath {
		return todoTargetUnknown, true
	}
	if entry.Name != "" {
		switch entry.Name {
		case "Next":
			if !claim(todoTargetNext) {
				return todoTargetUnknown, true
			}
		case "Reset":
			if !claim(todoTargetReset) {
				return todoTargetUnknown, true
			}
		default:
			return todoTargetUnknown, true
		}
	}
	if entry.ID != "" {
		switch entry.ID {
		case todoNextID:
			if !claim(todoTargetNext) {
				return todoTargetUnknown, true
			}
		case todoResetID:
			if !claim(todoTargetReset) {
				return todoTargetUnknown, true
			}
		default:
			return todoTargetUnknown, true
		}
	}
	return target, false
}

func resolveTodoSource() (string, error) {
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok || thisFile == "" {
		return "", errors.New("could not locate todo.go")
	}
	root := filepath.Clean(filepath.Join(filepath.Dir(thisFile), "..", ".."))
	sourcePath, err := filepath.Abs(filepath.Join(root, "examples", "todo", "core.go"))
	if err != nil {
		return "", fmt.Errorf("resolve production todo source: %w", err)
	}
	if _, err := os.Stat(sourcePath); err != nil {
		return "", fmt.Errorf("stat production todo source: %w", err)
	}
	return filepath.Clean(sourcePath), nil
}
