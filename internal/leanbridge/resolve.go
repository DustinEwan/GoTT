package leanbridge

import (
	"errors"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"strings"
	"unsafe"

	"github.com/DustinEwan/GoTT/internal/ir"
	"github.com/DustinEwan/GoTT/internal/ssaextract"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// ErrFunctionResolution reports that a Go function value could not be bound to
// one supported, source-identified implementation. Callers must treat every
// error from ResolveFunction as Unsupported; there is no fallback binding.
var ErrFunctionResolution = errors.New("leanbridge: function resolution failed")

// ResolvedFunction is the source and SSA identity of one implementation
// entrypoint. Package and Function come from one go/packages/SSA load, while IR
// is the result of the existing GoTT extractor for that same declaration.
// The fields are evidence for later binding stages, not a proof of correctness.
type ResolvedFunction struct {
	Package  *packages.Package
	Function *ssa.Function
	IR       *ir.Function
}

// ResolveFunction resolves a Go function value to exactly one package-level,
// non-synthetic source function and extracts its supported GoTT IR.
//
// Resolution starts with the runtime code pointer and symbol, then loads the
// package containing the runtime source file. The complete runtime symbol is
// compared with types.Func.FullName; runtime names are never split on dots.
// Nil and non-function values, closures, method values and wrappers, generic
// or instantiated functions, init functions, ambiguous identities, non-entry
// PCs, missing source metadata, unsupported signatures, and unsupported or
// cyclic control flow are rejected. A successful result does not by itself
// establish a Lean proof or a source-fidelity claim.
//
// Runtime metadata and source hashes do not authenticate machine code. Callers
// must use trusted test binaries and source trees; hostile or overlaid binaries,
// filesystem races, and build configurations that cannot be reproduced by
// go/packages remain outside this resolver's trust boundary.
func ResolveFunction(value any) (resolved *ResolvedFunction, err error) {
	// SSA construction has panics for some malformed or inconsistent package
	// inputs. Never let one escape as a partially resolved implementation.
	defer func() {
		if recovered := recover(); recovered != nil {
			resolved = nil
			err = resolutionErrorf("SSA construction or resolution panicked: %v", recovered)
		}
	}()

	identity, err := identifyFunction(value)
	if err != nil {
		return nil, err
	}
	loaded, err := loadRuntimePackages(identity)
	if err != nil {
		return nil, err
	}
	candidates, err := buildFunctionCandidates(loaded)
	if err != nil {
		return nil, err
	}
	candidate, err := selectFunctionCandidate(candidates, identity)
	if err != nil {
		return nil, err
	}
	if err := validateFunctionCandidate(&candidate, identity); err != nil {
		return nil, err
	}

	extracted, err := ssaextract.ExtractFunction(candidate.pkg, candidate.object.Name())
	if err != nil {
		return nil, resolutionErrorf("extract implementation %q: %v", identity.name, err)
	}
	if extracted == nil {
		return nil, resolutionErrorf("extract implementation %q returned nil IR", identity.name)
	}
	if extracted.PackagePath == "" || extracted.Name != candidate.object.Name() ||
		extracted.PackagePath != candidate.pkg.PkgPath && extracted.PackagePath != candidate.pkg.Types.Path() {
		return nil, resolutionErrorf("extracted implementation identity does not match runtime symbol %q", identity.name)
	}
	if extracted.Position.Line != candidate.declarationPosition.Line ||
		extracted.Position.Column != candidate.declarationPosition.Column ||
		!sameSourceFile(extracted.Position.File, candidate.declarationPosition.Filename) {
		return nil, resolutionErrorf("extracted declaration position does not match runtime source for %q", identity.name)
	}
	if !sameSourceFile(extracted.Source.Path, identity.file) || extracted.Source.SHA256 != identity.source.SHA256 {
		return nil, resolutionErrorf("source changed or does not match runtime metadata for %q", identity.name)
	}
	if err := checkAcyclicExtractedFunction(extracted); err != nil {
		return nil, resolutionErrorf("implementation %q: %v", identity.name, err)
	}
	return &ResolvedFunction{Package: candidate.pkg, Function: candidate.function, IR: extracted}, nil
}

func resolutionErrorf(format string, args ...any) error {
	return fmt.Errorf("%w: %s", ErrFunctionResolution, fmt.Sprintf(format, args...))
}

type functionIdentity struct {
	pc        uintptr
	name      string
	file      string
	line      int
	valueType reflect.Type
	source    ir.SourceFile
}

func identifyFunction(value any) (functionIdentity, error) {
	if value == nil {
		return functionIdentity{}, resolutionErrorf("nil implementation value")
	}
	reflected := reflect.ValueOf(value)
	if reflected.Kind() != reflect.Func {
		return functionIdentity{}, resolutionErrorf("implementation has type %T, want a function", value)
	}
	if reflected.IsNil() {
		return functionIdentity{}, resolutionErrorf("implementation is a nil function")
	}
	return identifyFunctionPC(reflected.Pointer(), reflected.Type())
}

func identifyFunctionPC(pc uintptr, valueType reflect.Type) (functionIdentity, error) {
	if pc == 0 {
		return functionIdentity{}, resolutionErrorf("function value has a zero code pointer")
	}
	runtimeFunction := runtime.FuncForPC(pc)
	if runtimeFunction == nil {
		return functionIdentity{}, resolutionErrorf("runtime has no function for code pointer %#x", pc)
	}
	if runtimeFunction.Entry() == 0 || pc != runtimeFunction.Entry() {
		return functionIdentity{}, resolutionErrorf("code pointer %#x is not the runtime function entry (inlining or PC anomaly)", pc)
	}
	name := runtimeFunction.Name()
	if name == "" {
		return functionIdentity{}, resolutionErrorf("runtime function has no symbol name")
	}
	// A bound method value is a compiler-generated wrapper. Its runtime file
	// is commonly <autogenerated>, but reject the wrapper explicitly as well.
	if strings.HasSuffix(name, "-fm") {
		return functionIdentity{}, resolutionErrorf("bound method/wrapper %q is not a package-level implementation", name)
	}
	file, line := runtimeFunction.FileLine(pc)
	if file == "" || file == "<autogenerated>" || line <= 0 {
		return functionIdentity{}, resolutionErrorf("runtime symbol %q has missing source metadata", name)
	}
	absoluteFile, err := filepath.Abs(file)
	if err != nil {
		return functionIdentity{}, resolutionErrorf("resolve runtime source file %q: %v", file, err)
	}
	absoluteFile = filepath.Clean(absoluteFile)
	info, err := os.Stat(absoluteFile)
	if err != nil {
		return functionIdentity{}, resolutionErrorf("runtime source file %q is unavailable: %v", absoluteFile, err)
	}
	if !info.Mode().IsRegular() {
		return functionIdentity{}, resolutionErrorf("runtime source file %q is not a regular file", absoluteFile)
	}
	source, err := ir.HashFile(absoluteFile)
	if err != nil {
		return functionIdentity{}, resolutionErrorf("hash runtime source %q: %v", absoluteFile, err)
	}
	if valueType == nil || valueType.Kind() != reflect.Func {
		return functionIdentity{}, resolutionErrorf("runtime function %q has no function value type", name)
	}
	return functionIdentity{
		pc:        pc,
		name:      name,
		file:      absoluteFile,
		line:      line,
		valueType: valueType,
		source:    source,
	}, nil
}

func loadRuntimePackages(identity functionIdentity) ([]*packages.Package, error) {
	// A test file is only present in a test variant. Production files are
	// loaded without test variants so the normal and test copies of a package
	// are not mistaken for two implementations.
	tests := strings.HasSuffix(identity.file, "_test.go")
	loaded, err := packages.Load(&packages.Config{
		// Module metadata is part of the binding trust boundary. In particular,
		// LoadSyntax alone does not populate Package.Module, which would make
		// consumer-module layout validation silently impossible.
		Mode:  packages.LoadSyntax | packages.NeedModule,
		Dir:   filepath.Dir(identity.file),
		Tests: tests,
	}, "file="+identity.file)
	if err != nil {
		return nil, resolutionErrorf("load package for runtime source %q: %v", identity.file, err)
	}
	if len(loaded) == 0 {
		return nil, resolutionErrorf("package loader returned no package for runtime source %q", identity.file)
	}
	matching := make([]*packages.Package, 0, len(loaded))
	for _, pkg := range loaded {
		if pkg == nil {
			return nil, resolutionErrorf("package loader returned a nil package")
		}
		if pkg.Module == nil {
			return nil, resolutionErrorf("package %q has no module metadata; module-backed resolution is required", pkg.PkgPath)
		}
		if packageContainsSource(pkg, identity.file) {
			matching = append(matching, pkg)
		}
	}
	if len(matching) == 0 {
		return nil, resolutionErrorf("no loaded package contains runtime source %q", identity.file)
	}
	for _, pkg := range matching {
		if err := checkLoadedPackageGraph(pkg, make(map[*packages.Package]bool), true); err != nil {
			return nil, resolutionErrorf("load implementation package: %v", err)
		}
	}
	return matching, nil
}

func packageContainsSource(pkg *packages.Package, source string) bool {
	for _, file := range pkg.GoFiles {
		if sameSourceFile(file, source) {
			return true
		}
	}
	for _, file := range pkg.CompiledGoFiles {
		if sameSourceFile(file, source) {
			return true
		}
	}
	if pkg.Fset != nil {
		for _, file := range pkg.Syntax {
			if file == nil {
				continue
			}
			position := pkg.Fset.PositionFor(file.Pos(), false)
			if sameSourceFile(position.Filename, source) {
				return true
			}
		}
	}
	return false
}

func sameSourceFile(left, right string) bool {
	if left == "" || right == "" {
		return false
	}
	if left == right {
		return true
	}
	leftAbsolute, leftErr := filepath.Abs(left)
	rightAbsolute, rightErr := filepath.Abs(right)
	return leftErr == nil && rightErr == nil && filepath.Clean(leftAbsolute) == filepath.Clean(rightAbsolute)
}

func checkLoadedPackageGraph(pkg *packages.Package, seen map[*packages.Package]bool, root bool) error {
	if pkg == nil {
		return errors.New("nil package in import graph")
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
	if pkg.Types == nil || root && (pkg.Fset == nil || pkg.TypesInfo == nil || len(pkg.Syntax) == 0) {
		return fmt.Errorf("package %q lacks required type or syntax information", pkg.PkgPath)
	}
	for _, imported := range pkg.Imports {
		if err := checkLoadedPackageGraph(imported, seen, false); err != nil {
			return err
		}
	}
	return nil
}

type functionCandidate struct {
	pkg                 *packages.Package
	ssaPackage          *ssa.Package
	function            *ssa.Function
	object              *types.Func
	declarationPosition token.Position
}

// buildFunctionCandidates constructs SSA for the loaded roots and returns all
// package-level function members. Filtering by the complete runtime symbol is
// deliberately a separate step so duplicate package loads remain ambiguous.
func buildFunctionCandidates(loaded []*packages.Package) ([]functionCandidate, error) {
	if len(loaded) == 0 {
		return nil, resolutionErrorf("no packages supplied for SSA construction")
	}
	program, ssaPackages := ssautil.Packages(loaded, ssa.SanityCheckFunctions|ssa.BuildSerially)
	if program == nil || len(ssaPackages) != len(loaded) {
		return nil, resolutionErrorf("could not construct one SSA package per loaded package")
	}
	program.Build()
	var candidates []functionCandidate
	for index, ssaPackage := range ssaPackages {
		pkg := loaded[index]
		if pkg == nil || ssaPackage == nil || ssaPackage.Pkg == nil {
			return nil, resolutionErrorf("SSA construction returned an incomplete package at index %d", index)
		}
		seen := make(map[*ssa.Function]bool)
		for _, member := range ssaPackage.Members {
			function, ok := member.(*ssa.Function)
			if !ok || function == nil || function.Parent() != nil || function.Pkg != ssaPackage || seen[function] {
				continue
			}
			seen[function] = true
			object, _ := function.Object().(*types.Func)
			candidates = append(candidates, functionCandidate{
				pkg: pkg, ssaPackage: ssaPackage, function: function, object: object,
			})
		}
	}
	return candidates, nil
}

func selectFunctionCandidate(candidates []functionCandidate, identity functionIdentity) (functionCandidate, error) {
	var matches []functionCandidate
	for _, candidate := range candidates {
		if candidate.function == nil || candidate.object == nil || candidate.function.Parent() != nil {
			continue
		}
		// Do not parse or split the runtime symbol. In particular, package
		// paths commonly contain dots and method/closure suffixes are not a
		// safe substitute for object identity.
		if candidate.object.FullName() == identity.name {
			matches = append(matches, candidate)
		}
	}
	if len(matches) == 0 {
		return functionCandidate{}, resolutionErrorf("runtime symbol %q has no package-level source function candidate", identity.name)
	}
	if len(matches) != 1 {
		return functionCandidate{}, resolutionErrorf("runtime symbol %q has %d ambiguous SSA candidates", identity.name, len(matches))
	}
	match := matches[0]
	for _, other := range candidates {
		if other.function == nil || other.function == match.function || other.function.Synthetic == "" {
			continue
		}
		// A wrapper can lack a types.Func object. Do not let it disappear
		// from the candidate set when a real declaration has the same name or
		// source position.
		if other.function.Name() == match.function.Name() || other.function.Pos() == match.function.Pos() {
			return functionCandidate{}, resolutionErrorf("runtime symbol %q has a synthetic wrapper candidate", identity.name)
		}
	}
	return match, nil
}

func validateFunctionCandidate(candidate *functionCandidate, identity functionIdentity) error {
	if candidate == nil {
		return resolutionErrorf("nil SSA candidate for %q", identity.name)
	}
	function := candidate.function
	object := candidate.object
	pkg := candidate.pkg
	if function == nil || object == nil || pkg == nil || candidate.ssaPackage == nil {
		return resolutionErrorf("incomplete SSA candidate for %q", identity.name)
	}
	if function.Synthetic != "" || function.Object() == nil {
		return resolutionErrorf("runtime symbol %q resolves to a synthetic function or wrapper", identity.name)
	}
	if function.Parent() != nil || function.Pkg != candidate.ssaPackage || candidate.ssaPackage.Pkg != pkg.Types || function.Signature == nil || function.Signature.Recv() != nil || object.Signature().Recv() != nil {
		return resolutionErrorf("runtime symbol %q is not a package-level non-method function", identity.name)
	}
	if object.Name() == "init" || function.Name() == "init" || strings.HasPrefix(function.Name(), "init#") {
		return resolutionErrorf("init function %q is not a supported implementation entrypoint", identity.name)
	}
	if object.Pkg() == nil || object.Pkg() != pkg.Types || pkg.Types.Scope().Lookup(object.Name()) != object {
		return resolutionErrorf("SSA object %q does not match the package declaration", identity.name)
	}
	if function.Name() != object.Name() || !types.Identical(function.Signature, object.Signature()) {
		return resolutionErrorf("SSA name or signature differs from Go object %q", identity.name)
	}
	signature := object.Signature()
	if signature.Variadic() || signature.TypeParams() != nil && signature.TypeParams().Len() != 0 ||
		function.TypeParams() != nil && function.TypeParams().Len() != 0 || len(function.TypeArgs()) != 0 {
		return resolutionErrorf("generic or variadic function %q is unsupported", identity.name)
	}
	if len(function.FreeVars) != 0 {
		return resolutionErrorf("closure %q has free variables", identity.name)
	}
	if !reflectSignatureMatches(identity.valueType, signature) {
		return resolutionErrorf("runtime function value type %s does not match source signature %s", identity.valueType, signature)
	}
	if function.Blocks == nil || len(function.Blocks) == 0 || function.Blocks[0] == nil {
		return resolutionErrorf("function %q has no SSA body", identity.name)
	}
	if function.Recover != nil {
		return resolutionErrorf("function %q uses unsupported recover control flow", identity.name)
	}
	if pkg.Fset == nil || candidate.ssaPackage.Prog == nil || candidate.ssaPackage.Prog.Fset != pkg.Fset {
		return resolutionErrorf("function %q has inconsistent source file sets", identity.name)
	}
	objectPosition := pkg.Fset.PositionFor(object.Pos(), false)
	functionPosition := pkg.Fset.PositionFor(function.Pos(), false)
	if objectPosition.Filename == "" || objectPosition.Line == 0 || objectPosition.Column == 0 ||
		objectPosition != functionPosition || !sameSourceFile(identity.file, objectPosition.Filename) {
		return resolutionErrorf("function %q has missing or inconsistent source metadata", identity.name)
	}
	declaration, declarationPosition, err := findFunctionDeclaration(pkg, objectPosition)
	if err != nil {
		return resolutionErrorf("function %q: %v", identity.name, err)
	}
	if declaration.Recv != nil || declaration.Body == nil || declaration.Type == nil || declaration.Type.TypeParams != nil || declaration.Name.Name != object.Name() {
		return resolutionErrorf("function %q is not a concrete package-level source declaration", identity.name)
	}
	start := pkg.Fset.PositionFor(declaration.Pos(), false)
	end := pkg.Fset.PositionFor(declaration.End(), false)
	if identity.line < start.Line || identity.line > end.Line {
		return resolutionErrorf("runtime PC source line %d is outside declaration of %q", identity.line, identity.name)
	}
	candidate.declarationPosition = declarationPosition
	return nil
}

func findFunctionDeclaration(pkg *packages.Package, want token.Position) (*ast.FuncDecl, token.Position, error) {
	var declaration *ast.FuncDecl
	var declarationPosition token.Position
	for _, file := range pkg.Syntax {
		if file == nil {
			continue
		}
		for _, decl := range file.Decls {
			function, ok := decl.(*ast.FuncDecl)
			if !ok || function.Name == nil {
				continue
			}
			position := pkg.Fset.PositionFor(function.Name.Pos(), false)
			if position != want {
				continue
			}
			if declaration != nil {
				return nil, token.Position{}, errors.New("multiple declarations have the same source position")
			}
			declaration = function
			declarationPosition = position
		}
	}
	if declaration == nil {
		return nil, token.Position{}, errors.New("no Go FuncDecl matches the SSA object position")
	}
	return declaration, declarationPosition, nil
}

// checkAcyclicExtractedFunction enforces the bridge's pure/acyclic subset even
// though the low-level extractor can represent some looping SSAs. Unreachable
// blocks are rejected too: silently ignoring part of the extracted body would
// hide unsupported control flow.
func checkAcyclicExtractedFunction(function *ir.Function) error {
	if function == nil || function.Entry == nil {
		return errors.New("extracted function has no entry block")
	}
	registered := make(map[*ir.Block]bool, len(function.Blocks))
	for _, block := range function.Blocks {
		if block == nil || registered[block] {
			return errors.New("extracted function has nil or duplicate blocks")
		}
		registered[block] = true
	}
	state := make(map[*ir.Block]uint8, len(function.Blocks))
	var visit func(*ir.Block) error
	visit = func(block *ir.Block) error {
		if block == nil || !registered[block] {
			return errors.New("extracted CFG contains an unregistered block")
		}
		switch state[block] {
		case 1:
			return fmt.Errorf("reachable cycle at block %q", block.ID)
		case 2:
			return nil
		}
		state[block] = 1
		for _, successor := range block.Successors {
			if err := visit(successor); err != nil {
				return err
			}
		}
		state[block] = 2
		return nil
	}
	if err := visit(function.Entry); err != nil {
		return err
	}
	for _, block := range function.Blocks {
		if state[block] == 0 {
			return fmt.Errorf("unreachable block %q", block.ID)
		}
	}
	return nil
}

// reflectTypePair identifies one runtime/go-types comparison currently on the
// call stack. A repeated pair means the type graph is recursive; comparing it
// again would not make progress and could exhaust the goroutine stack.
type reflectTypePair struct {
	reflected reflect.Type
	goType    types.Type
}

type reflectTypeMatcher struct {
	active map[reflectTypePair]bool
}

// reflectTypeHasDefinedIdentity distinguishes package-defined reflect types
// from unnamed types. unsafe.Pointer is the exception: go/types represents it
// as a basic type even though reflect gives it a package-qualified identity.
func reflectTypeHasDefinedIdentity(reflected reflect.Type) bool {
	return reflected.PkgPath() != "" && reflected != reflect.TypeOf((*unsafe.Pointer)(nil)).Elem()
}

func newReflectTypeMatcher() *reflectTypeMatcher {
	return &reflectTypeMatcher{active: make(map[reflectTypePair]bool)}
}

func reflectSignatureMatches(reflected reflect.Type, signature *types.Signature) bool {
	return newReflectTypeMatcher().signatureMatches(reflected, signature)
}

func (matcher *reflectTypeMatcher) signatureMatches(reflected reflect.Type, signature *types.Signature) bool {
	if reflected == nil || signature == nil || reflected.Kind() != reflect.Func ||
		reflected.IsVariadic() != signature.Variadic() ||
		reflected.NumIn() != signature.Params().Len() || reflected.NumOut() != signature.Results().Len() {
		return false
	}
	pair := reflectTypePair{reflected: reflected, goType: signature}
	if matcher.active[pair] {
		return false
	}
	matcher.active[pair] = true
	defer delete(matcher.active, pair)
	for index := 0; index < signature.Params().Len(); index++ {
		if !matcher.typeMatches(reflected.In(index), signature.Params().At(index).Type()) {
			return false
		}
	}
	for index := 0; index < signature.Results().Len(); index++ {
		if !matcher.typeMatches(reflected.Out(index), signature.Results().At(index).Type()) {
			return false
		}
	}
	return true
}

// reflectTypeMatches compares the runtime value's static type with the loaded
// go/types signature. It handles the type forms needed by the extractor and
// common composite types; unsupported forms conservatively fail closed.
func reflectTypeMatches(reflected reflect.Type, goType types.Type) bool {
	return newReflectTypeMatcher().typeMatches(reflected, goType)
}

func (matcher *reflectTypeMatcher) typeMatches(reflected reflect.Type, goType types.Type) bool {
	if reflected == nil || goType == nil {
		return false
	}
	// Signature comparison registers its own active pair. Delegate before
	// registering here so underlyingTypeMatches does not immediately reject
	// the same signature pair as recursive.
	if typed, ok := goType.(*types.Signature); ok {
		// An unnamed signature cannot denote a defined function type. Defined
		// function types reach signatureMatches through their validated named
		// type and its underlying signature instead.
		if reflectTypeHasDefinedIdentity(reflected) {
			return false
		}
		return matcher.signatureMatches(reflected, typed)
	}
	pair := reflectTypePair{reflected: reflected, goType: goType}
	if matcher.active[pair] {
		// Recursive named types are outside the supported resolver subset.
		// Fail closed rather than recursively comparing the same pair forever.
		return false
	}
	matcher.active[pair] = true
	defer delete(matcher.active, pair)
	switch typed := goType.(type) {
	case *types.Alias:
		return matcher.typeMatches(reflected, types.Unalias(typed))
	case *types.Named:
		object := typed.Obj()
		if object == nil || object.Pkg() == nil || reflected.Name() != object.Name() || reflected.PkgPath() != object.Pkg().Path() {
			return false
		}
		return matcher.namedUnderlyingTypeMatches(reflected, typed.Underlying())
	default:
		return matcher.underlyingTypeMatches(reflected, goType)
	}
}

func reflectUnderlyingTypeMatches(reflected reflect.Type, goType types.Type) bool {
	return newReflectTypeMatcher().underlyingTypeMatches(reflected, goType)
}

func (matcher *reflectTypeMatcher) underlyingTypeMatches(reflected reflect.Type, goType types.Type) bool {
	return matcher.underlyingTypeMatchesImpl(reflected, goType, false)
}

// namedUnderlyingTypeMatches is called only after typeMatches has validated
// the identity of a *types.Named. It permits that defined reflect type to be
// compared with its underlying type without making an unnamed go/types type
// acceptable as a substitute for the named type itself.
func (matcher *reflectTypeMatcher) namedUnderlyingTypeMatches(reflected reflect.Type, goType types.Type) bool {
	return matcher.underlyingTypeMatchesImpl(reflected, goType, true)
}

func (matcher *reflectTypeMatcher) underlyingTypeMatchesImpl(reflected reflect.Type, goType types.Type, namedUnderlying bool) bool {
	if reflected == nil || goType == nil {
		return false
	}
	if !namedUnderlying && reflectTypeHasDefinedIdentity(reflected) {
		// Aliases and named go/types values must go through typeMatches so
		// their named identity is checked. Every other non-named type is
		// distinct from a defined reflect type, even if their shapes match.
		switch goType.(type) {
		case *types.Alias, *types.Named:
		default:
			return false
		}
	}
	switch typed := goType.(type) {
	case *types.Alias:
		return matcher.typeMatches(reflected, types.Unalias(typed))
	case *types.Basic:
		// A defined scalar reaches this arm after its name and package path
		// have been validated. Direct unnamed comparisons are rejected by the
		// guard above, so the underlying basic kind can be compared normally.
		return reflectBasicKindMatches(reflected.Kind(), typed.Kind())
	case *types.Pointer:
		return reflected.Kind() == reflect.Pointer && matcher.typeMatches(reflected.Elem(), typed.Elem())
	case *types.Slice:
		return reflected.Kind() == reflect.Slice && matcher.typeMatches(reflected.Elem(), typed.Elem())
	case *types.Array:
		return reflected.Kind() == reflect.Array && int64(reflected.Len()) == typed.Len() && matcher.typeMatches(reflected.Elem(), typed.Elem())
	case *types.Map:
		return reflected.Kind() == reflect.Map && matcher.typeMatches(reflected.Key(), typed.Key()) && matcher.typeMatches(reflected.Elem(), typed.Elem())
	case *types.Chan:
		if reflected.Kind() != reflect.Chan || !matcher.typeMatches(reflected.Elem(), typed.Elem()) {
			return false
		}
		switch typed.Dir() {
		case types.SendRecv:
			return reflected.ChanDir() == reflect.BothDir
		case types.SendOnly:
			return reflected.ChanDir() == reflect.SendDir
		case types.RecvOnly:
			return reflected.ChanDir() == reflect.RecvDir
		default:
			return false
		}
	case *types.Struct:
		if reflected.Kind() != reflect.Struct || reflected.NumField() != typed.NumFields() {
			return false
		}
		for index := 0; index < typed.NumFields(); index++ {
			field := typed.Field(index)
			if field == nil {
				return false
			}
			runtimeField := reflected.Field(index)
			fieldPackage := ""
			// reflect.StructField.PkgPath is empty for exported fields, while
			// go/types records the declaring package for every field.
			if !field.Exported() && field.Pkg() != nil {
				fieldPackage = field.Pkg().Path()
			}
			if field.Name() != runtimeField.Name || field.Embedded() != runtimeField.Anonymous ||
				field.Exported() != runtimeField.IsExported() || fieldPackage != runtimeField.PkgPath ||
				typed.Tag(index) != string(runtimeField.Tag) || !matcher.typeMatches(runtimeField.Type, field.Type()) {
				return false
			}
		}
		return true
	case *types.Signature:
		return reflected.Kind() == reflect.Func && matcher.signatureMatches(reflected, typed)
	case *types.Named:
		return matcher.typeMatches(reflected, typed)
	default:
		return false
	}
}

func reflectBasicKindMatches(reflected reflect.Kind, basic types.BasicKind) bool {
	switch basic {
	case types.Bool:
		return reflected == reflect.Bool
	case types.Int:
		return reflected == reflect.Int
	case types.Int8:
		return reflected == reflect.Int8
	case types.Int16:
		return reflected == reflect.Int16
	case types.Int32:
		return reflected == reflect.Int32
	case types.Int64:
		return reflected == reflect.Int64
	case types.Uint:
		return reflected == reflect.Uint
	case types.Uint8:
		return reflected == reflect.Uint8
	case types.Uint16:
		return reflected == reflect.Uint16
	case types.Uint32:
		return reflected == reflect.Uint32
	case types.Uint64:
		return reflected == reflect.Uint64
	case types.Uintptr:
		return reflected == reflect.Uintptr
	case types.Float32:
		return reflected == reflect.Float32
	case types.Float64:
		return reflected == reflect.Float64
	case types.Complex64:
		return reflected == reflect.Complex64
	case types.Complex128:
		return reflected == reflect.Complex128
	case types.String:
		return reflected == reflect.String
	case types.UnsafePointer:
		return reflected == reflect.UnsafePointer
	default:
		return false
	}
}
