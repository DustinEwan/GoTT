package integration_test

import (
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"go/ast"
	"go/constant"
	"go/format"
	"go/parser"
	"go/token"
	"go/types"
	"math"
	randv1 "math/rand"
	randv2 "math/rand/v2"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"sort"
	"strconv"
	"strings"
	"sync/atomic"
	"testing"
	"unsafe"

	"github.com/DustinEwan/GoTT/internal/ir"
	callproof "github.com/DustinEwan/GoTT/internal/proofs/calls"
	"github.com/DustinEwan/GoTT/internal/ssaextract"
	"golang.org/x/tools/go/callgraph/static"
	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// These values are intentionally independent of the proof package's constants.
// In particular, the integration test must not inherit a stale source pin by
// reading the same constant that it is checking.
const (
	t15CallPackagePath        = "github.com/DustinEwan/GoTT/examples/calls"
	t15CallSourcePath         = "examples/calls/calls.go"
	t15CallSourceSHA256       = "e195e770a662d77ac1cd222bae03b7a8b5dfda961dea697f3c0715e3e35f0ff5"
	t15CallProofID            = "GoTT-CALLCHAIN-DOUBLENOT-001"
	t15CallClassification     = "model-only"
	t15CallRoot               = "Outer"
	t15CallCallee             = "Inner"
	t15CallParameter          = "value"
	t15CallExpectedSiteSuffix = ":5:43"
)

type t15CallSourceShape struct {
	returnStmt *ast.ReturnStmt
	not        *ast.UnaryExpr
	call       *ast.CallExpr
}

// t15CallSourceShapeSnapshot contains only immutable token positions. The
// positions are translated into the loaded FileSet so the existing position
// checks can compare them without ever using a mutable AST node as authority.
type t15CallSourceShapeSnapshot struct {
	returnStmtPos token.Pos
	notPos        token.Pos
	callLparen    token.Pos
}

// t15CallFreshSourceAuthority is an independent parse and type-check of the
// pinned source bytes. Its AST and FileSet share no nodes or position tables
// with the loaded package that tests mutate.
type t15CallFreshSourceAuthority struct {
	fset         *token.FileSet
	file         *ast.File
	files        []*ast.File
	declarations map[string]*ast.FuncDecl
	formatted    map[string]string
	typesPkg     *types.Package
	typesInfo    *types.Info
	innerShape   t15CallSourceShape
	outerShape   t15CallSourceShape
	innerSource  t15CallSourceShapeSnapshot
	outerSource  t15CallSourceShapeSnapshot
}

// t15CallASTObjectAuthority preserves both the deprecated syntactic object
// identity and its mutable metadata. The AST object graph is separate from
// go/types objects: parser object resolution and type checking are independent
// authorities and neither one may be replaced by the other.
type t15CallASTObjectAuthority struct {
	object *ast.Object
	kind   ast.ObjKind
	name   string
	decl   any
	data   any
	typ    any
}

type t15CallASScopeAuthority struct {
	scope          *ast.Scope
	outer          *ast.Scope
	outerAuthority *t15CallASScopeAuthority
	objects        map[string]*t15CallASTObjectAuthority
	dataScopes     map[string]*t15CallASScopeAuthority
	declScopes     map[string]*t15CallASScopeAuthority
}

// t15CallSyntaxFileAuthority is a whole-file snapshot. nodes includes the
// ast.Inspect sequence plus any free-floating comments, imports, or unresolved
// identifiers which ast.Walk deliberately does not visit through File.Comments.
// freshNodes is the corresponding sequence from the independent parse.
type t15CallSyntaxFileAuthority struct {
	file         *ast.File
	nodes        []ast.Node
	fresh        *ast.File
	freshNodes   []ast.Node
	formatted    string
	decls        []ast.Decl
	imports      []*ast.ImportSpec
	unresolved   []*ast.Ident
	comments     []*ast.CommentGroup
	goVersion    string
	scope        *ast.Scope
	scopes       []*t15CallASScopeAuthority
	identObjects map[*ast.Ident]*t15CallASTObjectAuthority
}

// The following metadata types contain values rather than pointers to mutable
// go/types state. They can therefore be compared both with the original loaded
// snapshot and with an independently type-checked fresh object graph.
type t15CallBasicMetadata struct {
	kind types.BasicKind
	info types.BasicInfo
	name string
}

type t15CallTypeMetadata struct {
	kind       string
	text       string
	underlying string
	basic      t15CallBasicMetadata
	hasBasic   bool
}

type t15CallTypeParamMetadata struct {
	object     t15CallObjectMetadata
	constraint t15CallTypeMetadata
	index      int
}

type t15CallSignatureMetadata struct {
	recv           *t15CallObjectMetadata
	params         []t15CallObjectMetadata
	results        []t15CallObjectMetadata
	variadic       bool
	typeParams     []t15CallTypeParamMetadata
	recvTypeParams []t15CallTypeParamMetadata
}

type t15CallObjectMetadata struct {
	kind      string
	name      string
	pkgPath   string
	pkgName   string
	position  token.Position
	typ       t15CallTypeMetadata
	constant  *t15CallConstantMetadata
	signature *t15CallSignatureMetadata
}

type t15CallSignatureAuthority struct {
	signature      *types.Signature
	scope          *types.Scope
	recv           *types.Var
	params         *types.Tuple
	results        *types.Tuple
	typeParams     *types.TypeParamList
	recvTypeParams *types.TypeParamList
	metadata       t15CallSignatureMetadata
}

type t15CallObjectAuthority struct {
	object    types.Object
	pkg       *types.Package
	parent    *types.Scope
	pos       token.Pos
	typ       types.Type
	signature *t15CallSignatureAuthority
	metadata  t15CallObjectMetadata
}

type t15CallConstantMetadata struct {
	kind string
	text string
}

type t15CallTypeAndValueAuthority struct {
	value    types.TypeAndValue
	typ      types.Type
	metadata t15CallTypeMetadata
	constant t15CallConstantMetadata
	mode     int64
}

type t15CallSelectionMetadata struct {
	kind     types.SelectionKind
	recv     t15CallTypeMetadata
	object   t15CallObjectMetadata
	typ      t15CallTypeMetadata
	index    []int
	indirect bool
}

type t15CallSelectionAuthority struct {
	selection *types.Selection
	recv      types.Type
	object    types.Object
	typ       types.Type
	metadata  t15CallSelectionMetadata
}

type t15CallInstanceMetadata struct {
	typeArgs []t15CallTypeMetadata
	typ      t15CallTypeMetadata
}

type t15CallInstanceAuthority struct {
	instance types.Instance
	typeArgs *types.TypeList
	typ      types.Type
	metadata t15CallInstanceMetadata
}

type t15CallScopeMetadata struct {
	position token.Position
	end      token.Position
	names    []string
	objects  map[string]t15CallObjectMetadata
	parent   *t15CallScopeMetadata
}

type t15CallScopeAuthority struct {
	scope    *types.Scope
	parent   *types.Scope
	children []*types.Scope
	objects  map[string]types.Object
	metadata t15CallScopeMetadata
}

type t15CallInitializerAuthority struct {
	initializer *types.Initializer
	lhs         []*types.Var
	rhs         ast.Expr
	metadata    string
}

type t15CallFixture struct {
	root        string
	pkg         *packages.Package
	program     *ssa.Program
	ssaPkg      *ssa.Package
	outer       *ssa.Function
	inner       *ssa.Function
	decls       map[string]*ast.FuncDecl
	innerShape  t15CallSourceShape
	outerShape  t15CallSourceShape
	innerIR     *ir.Function
	sourcePath  string
	callSite    token.Position
	rawEdges    []callproof.CallEdge
	staticEdges []callproof.CallEdge
	authority   *t15CallFixtureAuthority
}

type t15CallFunctionAuthority struct {
	function     *ssa.Function
	ssaParameter *ssa.Parameter
	object       *types.Func
	signature    *types.Signature
	parameter    *types.Var
	result       *types.Var
	declaration  *ast.FuncDecl
}

// t15CallFixtureAuthority is a snapshot of the identities established by the
// initial packages.Load and SSA build. Clones share this snapshot; validation
// never re-derives authority from a possibly replaced current graph.
type t15CallFixtureAuthority struct {
	pkg          *packages.Package
	program      *ssa.Program
	ssaPkg       *ssa.Package
	typesPkg     *types.Package
	typesInfo    *types.Info
	scope        *types.Scope
	packageScope *t15CallScopeAuthority
	fset         *token.FileSet
	functions    map[string]*t15CallFunctionAuthority
	scopeObjects map[string]types.Object
	members      map[string]ssa.Member
	syntax       []*ast.File
	syntaxFiles  []t15CallSyntaxFileAuthority
	freshKeys    map[ast.Node]ast.Node
	defs         map[*ast.Ident]types.Object
	uses         map[*ast.Ident]types.Object
	objects      map[types.Object]*t15CallObjectAuthority
	typeValues   map[ast.Expr]t15CallTypeAndValueAuthority
	implicits    map[ast.Node]types.Object
	selections   map[*ast.SelectorExpr]*t15CallSelectionAuthority
	scopes       map[ast.Node]*t15CallScopeAuthority
	instances    map[*ast.Ident]*t15CallInstanceAuthority
	fileVersions map[*ast.File]string
	initOrder    []*t15CallInitializerAuthority
	typesPkgName string
	typesPkgPath string
	typesState   string
	packageState string
	ssaState     string
	innerShape   t15CallSourceShape
	outerShape   t15CallSourceShape
	source       *t15CallFreshSourceAuthority
	innerIR      *ir.Function
}

func t15CallRepoRoot(t *testing.T) string {
	t.Helper()
	_, file, _, ok := runtime.Caller(0)
	if !ok {
		t.Fatal("could not locate integration test source")
	}
	return filepath.Clean(filepath.Join(filepath.Dir(file), "..", ".."))
}

func t15CallCanonicalFile(root, path string) (string, error) {
	if path == "" {
		return "", errors.New("empty source path")
	}
	if !filepath.IsAbs(path) {
		path = filepath.Join(root, path)
	}
	absolute, err := filepath.Abs(path)
	if err != nil {
		return "", err
	}
	resolved, err := filepath.EvalSymlinks(absolute)
	if err != nil {
		return "", err
	}
	if _, err := os.Stat(resolved); err != nil {
		return "", err
	}
	return filepath.Clean(resolved), nil
}

func t15CallSameCanonicalFile(root, left, right string) (bool, error) {
	leftCanonical, err := t15CallCanonicalFile(root, left)
	if err != nil {
		return false, err
	}
	rightCanonical, err := t15CallCanonicalFile(root, right)
	if err != nil {
		return false, err
	}
	if leftCanonical != rightCanonical {
		return false, nil
	}
	leftInfo, err := os.Stat(leftCanonical)
	if err != nil {
		return false, err
	}
	rightInfo, err := os.Stat(rightCanonical)
	if err != nil {
		return false, err
	}
	return os.SameFile(leftInfo, rightInfo), nil
}

func t15CallPositionMatches(root string, fset *token.FileSet, got token.Position, want token.Pos) error {
	if got.Line == 0 || got.Column == 0 || got.Filename == "" {
		return fmt.Errorf("incomplete source position %+v", got)
	}
	wantPosition := fset.PositionFor(want, false)
	if wantPosition.Line == 0 || wantPosition.Column == 0 {
		return fmt.Errorf("unknown expected source position %v", want)
	}
	if got.Line != wantPosition.Line || got.Column != wantPosition.Column {
		return fmt.Errorf("source position = %s, want %s", got, wantPosition)
	}
	same, err := t15CallSameCanonicalFile(root, got.Filename, wantPosition.Filename)
	if err != nil {
		return err
	}
	if !same {
		return fmt.Errorf("source file = %q, want %q", got.Filename, wantPosition.Filename)
	}
	return nil
}

type t15CallSourceSignature struct {
	name          *ast.Ident
	parameterName *ast.Ident
	parameterType *ast.Ident
	resultType    *ast.Ident
}

func t15CallSourceSignatureIdents(declaration *ast.FuncDecl) (t15CallSourceSignature, error) {
	var signature t15CallSourceSignature
	if declaration == nil || declaration.Name == nil || declaration.Type == nil ||
		declaration.Type.Params == nil || len(declaration.Type.Params.List) != 1 ||
		declaration.Type.Params.List[0] == nil || len(declaration.Type.Params.List[0].Names) != 1 ||
		declaration.Type.Params.List[0].Names[0] == nil ||
		declaration.Type.Results == nil || len(declaration.Type.Results.List) != 1 ||
		declaration.Type.Results.List[0] == nil || len(declaration.Type.Results.List[0].Names) != 0 {
		return signature, errors.New("expected one named parameter and one unnamed result")
	}
	parameterType, ok := declaration.Type.Params.List[0].Type.(*ast.Ident)
	if !ok || parameterType == nil {
		return signature, errors.New("parameter type is not an identifier")
	}
	resultType, ok := declaration.Type.Results.List[0].Type.(*ast.Ident)
	if !ok || resultType == nil {
		return signature, errors.New("result type is not an identifier")
	}
	signature.name = declaration.Name
	signature.parameterName = declaration.Type.Params.List[0].Names[0]
	signature.parameterType = parameterType
	signature.resultType = resultType
	return signature, nil
}

// t15CallFreshSourceSignature reparses the exact pinned bytes in a new FileSet.
// Its AST and positions are therefore independent of the loaded syntax and SSA
// metadata that this validator is checking.
func t15CallParsePinnedSource(fixture *t15CallFixture) (*ast.File, *token.FileSet, error) {
	sourcePath := filepath.Join(fixture.root, t15CallSourcePath)
	contents, err := os.ReadFile(sourcePath)
	if err != nil {
		return nil, nil, err
	}
	digest := sha256.Sum256(contents)
	if hex.EncodeToString(digest[:]) != t15CallSourceSHA256 {
		return nil, nil, fmt.Errorf("fresh source SHA-256 = %s, want %s", hex.EncodeToString(digest[:]), t15CallSourceSHA256)
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, sourcePath, contents, parser.ParseComments)
	if err != nil {
		return nil, nil, fmt.Errorf("parse pinned source: %w", err)
	}
	if file == nil {
		return nil, nil, errors.New("parse pinned source returned a nil file")
	}
	return file, fset, nil
}

func t15CallFreshSourceSignature(fixture *t15CallFixture, name string) (t15CallSourceSignature, *token.FileSet, error) {
	var signature t15CallSourceSignature
	file, fset, err := t15CallParsePinnedSource(fixture)
	if err != nil {
		return signature, nil, err
	}
	var declaration *ast.FuncDecl
	for _, item := range file.Decls {
		candidate, ok := item.(*ast.FuncDecl)
		if !ok || candidate.Name == nil || candidate.Name.Name != name {
			continue
		}
		if declaration != nil {
			return signature, nil, fmt.Errorf("duplicate fresh declaration %q", name)
		}
		declaration = candidate
	}
	if declaration == nil {
		return signature, nil, fmt.Errorf("fresh declaration %q not found", name)
	}
	signature, err = t15CallSourceSignatureIdents(declaration)
	if err != nil {
		return signature, nil, fmt.Errorf("fresh %s signature: %w", name, err)
	}
	return signature, fset, nil
}

func t15CallCheckIndependentPosition(fixture *t15CallFixture, gotFset *token.FileSet, got token.Pos, wantFset *token.FileSet, want token.Pos, label string) error {
	if got == token.NoPos || want == token.NoPos {
		return fmt.Errorf("%s has NoPos", label)
	}
	if gotFset == nil || wantFset == nil {
		return fmt.Errorf("%s has a nil FileSet", label)
	}
	gotPosition := gotFset.PositionFor(got, false)
	wantPosition := wantFset.PositionFor(want, false)
	if gotPosition.Filename == "" || gotPosition.Line == 0 || gotPosition.Column == 0 ||
		wantPosition.Filename == "" || wantPosition.Line == 0 || wantPosition.Column == 0 {
		return fmt.Errorf("%s has an incomplete physical position: got %+v, want %+v", label, gotPosition, wantPosition)
	}
	if gotPosition.Line != wantPosition.Line || gotPosition.Column != wantPosition.Column || gotPosition.Offset != wantPosition.Offset {
		return fmt.Errorf("%s physical position = %+v, want %+v", label, gotPosition, wantPosition)
	}
	same, err := t15CallSameCanonicalFile(fixture.root, gotPosition.Filename, wantPosition.Filename)
	if err != nil {
		return fmt.Errorf("%s: %w", label, err)
	}
	if !same {
		return fmt.Errorf("%s source file = %q, want %q", label, gotPosition.Filename, wantPosition.Filename)
	}
	return nil
}

func t15CallIRPositionMatches(root string, got ir.SourcePos, fset *token.FileSet, want token.Pos) error {
	return t15CallPositionMatches(root, fset, token.Position{
		Filename: got.File,
		Line:     got.Line,
		Column:   got.Column,
	}, want)
}

func t15CallSourceDigest(fixture *t15CallFixture) ([sha256.Size]byte, error) {
	contents, err := os.ReadFile(fixture.sourcePath)
	if err != nil {
		return [sha256.Size]byte{}, err
	}
	digest := sha256.Sum256(contents)
	if hex.EncodeToString(digest[:]) != t15CallSourceSHA256 {
		return [sha256.Size]byte{}, fmt.Errorf("source SHA-256 = %s, want %s", hex.EncodeToString(digest[:]), t15CallSourceSHA256)
	}
	return digest, nil
}

func t15CallCheckMetadata(fixture *t15CallFixture, metadata callproof.ProofMetadata) error {
	if metadata.ID != t15CallProofID || metadata.PackagePath != t15CallPackagePath ||
		metadata.Root != t15CallRoot || metadata.Callee != t15CallCallee {
		return fmt.Errorf("proof metadata identity = %+v", metadata)
	}
	if metadata.Source != t15CallSourcePath || metadata.SourceSHA256 != t15CallSourceSHA256 {
		return fmt.Errorf("proof metadata source pin = %+v", metadata)
	}
	if metadata.Classification != t15CallClassification {
		return fmt.Errorf("proof classification = %q", metadata.Classification)
	}
	if !reflect.DeepEqual(callproof.DeclaredFunctions(), []string{t15CallRoot, t15CallCallee}) {
		return fmt.Errorf("declared functions = %v", callproof.DeclaredFunctions())
	}
	if _, err := t15CallSourceDigest(fixture); err != nil {
		return fmt.Errorf("production source digest: %w", err)
	}
	return nil
}

func t15CallParseSourceShape(declaration *ast.FuncDecl, name string) (t15CallSourceShape, error) {
	var shape t15CallSourceShape
	if declaration == nil || declaration.Recv != nil || declaration.Body == nil || len(declaration.Body.List) != 1 {
		return shape, fmt.Errorf("%s is not a single-statement package function", name)
	}
	returnStmt, ok := declaration.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(returnStmt.Results) != 1 {
		return shape, fmt.Errorf("%s does not have exactly one return result", name)
	}
	shape.returnStmt = returnStmt
	if name == t15CallCallee {
		not, ok := returnStmt.Results[0].(*ast.UnaryExpr)
		if !ok || not.Op != token.NOT {
			return shape, fmt.Errorf("Inner return is not a single Boolean NOT")
		}
		identifier, ok := not.X.(*ast.Ident)
		if !ok || identifier.Name != t15CallParameter {
			return shape, fmt.Errorf("Inner NOT operand is not value")
		}
		shape.not = not
		return shape, nil
	}
	call, ok := returnStmt.Results[0].(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return shape, fmt.Errorf("Outer return is not one direct call")
	}
	callee, ok := call.Fun.(*ast.Ident)
	if !ok || callee.Name != t15CallCallee {
		return shape, fmt.Errorf("Outer call target is not Inner")
	}
	not, ok := call.Args[0].(*ast.UnaryExpr)
	if !ok || not.Op != token.NOT {
		return shape, fmt.Errorf("Outer call argument is not one NOT")
	}
	identifier, ok := not.X.(*ast.Ident)
	if !ok || identifier.Name != t15CallParameter {
		return shape, fmt.Errorf("Outer NOT operand is not value")
	}
	shape.call = call
	shape.not = not
	return shape, nil
}

func t15CallFormatDeclaration(fset *token.FileSet, declaration *ast.FuncDecl) (string, error) {
	if fset == nil || declaration == nil {
		return "", errors.New("cannot format a nil declaration or FileSet")
	}
	var output strings.Builder
	if err := format.Node(&output, fset, declaration); err != nil {
		return "", err
	}
	return output.String(), nil
}

func t15CallTranslateSourcePosition(fixture *t15CallFixture, freshFset *token.FileSet, freshPos token.Pos, label string) (token.Pos, error) {
	if freshPos == token.NoPos || freshFset == nil {
		return token.NoPos, fmt.Errorf("%s has an invalid fresh position", label)
	}
	freshPosition := freshFset.PositionFor(freshPos, false)
	if freshPosition.Filename == "" || freshPosition.Line == 0 || freshPosition.Column == 0 {
		return token.NoPos, fmt.Errorf("%s has an incomplete fresh position: %+v", label, freshPosition)
	}
	declaration := fixture.decls[t15CallRoot]
	if declaration == nil || fixture.pkg == nil || fixture.pkg.Fset == nil {
		return token.NoPos, errors.New("loaded source file is unavailable")
	}
	loadedFile := fixture.pkg.Fset.File(declaration.Pos())
	if loadedFile == nil {
		return token.NoPos, errors.New("loaded source file is not in the loaded FileSet")
	}
	if freshPosition.Offset < 0 || freshPosition.Offset > loadedFile.Size() {
		return token.NoPos, fmt.Errorf("%s fresh offset %d is outside the loaded file", label, freshPosition.Offset)
	}
	loadedPos := loadedFile.Pos(freshPosition.Offset)
	if err := t15CallCheckIndependentPosition(fixture, fixture.pkg.Fset, loadedPos, freshFset, freshPos, label); err != nil {
		return token.NoPos, err
	}
	return loadedPos, nil
}

func t15CallSnapshotFreshSourceShape(fixture *t15CallFixture, name string, shape t15CallSourceShape, freshFset *token.FileSet) (t15CallSourceShapeSnapshot, error) {
	var snapshot t15CallSourceShapeSnapshot
	if shape.returnStmt == nil || shape.not == nil || (name == t15CallRoot && shape.call == nil) {
		return snapshot, fmt.Errorf("%s fresh source shape is incomplete", name)
	}
	positions := []struct {
		label  string
		fresh  token.Pos
		loaded *token.Pos
	}{
		{"fresh return statement", shape.returnStmt.Pos(), &snapshot.returnStmtPos},
		{"fresh NOT", shape.not.Pos(), &snapshot.notPos},
	}
	if shape.call != nil {
		positions = append(positions, struct {
			label  string
			fresh  token.Pos
			loaded *token.Pos
		}{"fresh call-site", shape.call.Lparen, &snapshot.callLparen})
	}
	for _, position := range positions {
		loaded, err := t15CallTranslateSourcePosition(fixture, freshFset, position.fresh, position.label)
		if err != nil {
			return snapshot, err
		}
		*position.loaded = loaded
	}
	return snapshot, nil
}

func t15CallCaptureFreshSourceAuthority(fixture *t15CallFixture) (*t15CallFreshSourceAuthority, error) {
	file, fset, err := t15CallParsePinnedSource(fixture)
	if err != nil {
		return nil, err
	}
	info := t15CallFreshTypesInfo()
	config := types.Config{GoVersion: fixture.pkg.Types.GoVersion()}
	typesPkg, err := config.Check(t15CallPackagePath, fset, []*ast.File{file}, info)
	if err != nil {
		return nil, fmt.Errorf("type-check independent pinned source: %w", err)
	}
	declarations := make(map[string]*ast.FuncDecl, 2)
	for _, item := range file.Decls {
		declaration, ok := item.(*ast.FuncDecl)
		if !ok || declaration.Name == nil {
			return nil, fmt.Errorf("independent pinned source contains an unexpected declaration %T", item)
		}
		name := declaration.Name.Name
		if name != t15CallRoot && name != t15CallCallee {
			return nil, fmt.Errorf("independent pinned source contains out-of-scope function %q", name)
		}
		if _, exists := declarations[name]; exists {
			return nil, fmt.Errorf("independent pinned source contains duplicate function %q", name)
		}
		declarations[name] = declaration
	}
	if len(declarations) != 2 {
		return nil, fmt.Errorf("independent pinned source declarations = %v", declarations)
	}
	innerShape, err := t15CallParseSourceShape(declarations[t15CallCallee], t15CallCallee)
	if err != nil {
		return nil, fmt.Errorf("independent Inner shape: %w", err)
	}
	outerShape, err := t15CallParseSourceShape(declarations[t15CallRoot], t15CallRoot)
	if err != nil {
		return nil, fmt.Errorf("independent Outer shape: %w", err)
	}
	formatted := make(map[string]string, len(declarations))
	for name, declaration := range declarations {
		formatted[name], err = t15CallFormatDeclaration(fset, declaration)
		if err != nil {
			return nil, fmt.Errorf("format independent %s declaration: %w", name, err)
		}
	}
	innerSource, err := t15CallSnapshotFreshSourceShape(fixture, t15CallCallee, innerShape, fset)
	if err != nil {
		return nil, err
	}
	outerSource, err := t15CallSnapshotFreshSourceShape(fixture, t15CallRoot, outerShape, fset)
	if err != nil {
		return nil, err
	}
	result := &t15CallFreshSourceAuthority{
		fset: fset, file: file, files: []*ast.File{file}, declarations: declarations, formatted: formatted,
		typesPkg: typesPkg, typesInfo: info, innerShape: innerShape, outerShape: outerShape,
		innerSource: innerSource, outerSource: outerSource,
	}
	if err := t15CallCaptureFreshPackageFiles(fixture, result); err != nil {
		return nil, err
	}
	return result, nil
}

func t15CallFreshTypesInfo() *types.Info {
	return &types.Info{
		Types: make(map[ast.Expr]types.TypeAndValue), Instances: make(map[*ast.Ident]types.Instance),
		Defs: make(map[*ast.Ident]types.Object), Uses: make(map[*ast.Ident]types.Object),
		Implicits: make(map[ast.Node]types.Object), Selections: make(map[*ast.SelectorExpr]*types.Selection),
		Scopes: make(map[ast.Node]*types.Scope), FileVersions: make(map[*ast.File]string),
	}
}

// t15CallCaptureFreshPackageFiles extends the independent parse to every loaded
// syntax file. The pinned calls.go digest and shape checks remain anchored to
// result.file; additional files are fresh disk parses in the same FileSet and
// are type-checked together with it.
func t15CallCaptureFreshPackageFiles(fixture *t15CallFixture, authority *t15CallFreshSourceAuthority) error {
	if len(fixture.pkg.Syntax) == 0 {
		return errors.New("loaded package has no syntax files")
	}
	if len(fixture.pkg.Syntax) == 1 {
		return nil
	}
	pinned := -1
	for index, loaded := range fixture.pkg.Syntax {
		if loaded == nil {
			return fmt.Errorf("loaded syntax file %d is nil", index)
		}
		if err := t15CallCheckIndependentPosition(fixture, fixture.pkg.Fset, loaded.Pos(), authority.fset, authority.file.Pos(), "pinned loaded/fresh file"); err == nil {
			if pinned >= 0 {
				return errors.New("multiple loaded files match the pinned fresh file")
			}
			pinned = index
		}
	}
	if pinned < 0 {
		return errors.New("pinned loaded file does not match independent fresh file")
	}
	files := make([]*ast.File, len(fixture.pkg.Syntax))
	files[pinned] = authority.file
	for index, loaded := range fixture.pkg.Syntax {
		if index == pinned {
			continue
		}
		loadedTokenFile := fixture.pkg.Fset.File(loaded.Pos())
		if loadedTokenFile == nil {
			return fmt.Errorf("loaded syntax file %d is outside its FileSet", index)
		}
		filename := loadedTokenFile.Name()
		contents, err := os.ReadFile(filename)
		if err != nil {
			return fmt.Errorf("read independent syntax file %s: %w", filename, err)
		}
		fresh, err := parser.ParseFile(authority.fset, filename, contents, parser.ParseComments)
		if err != nil {
			return fmt.Errorf("parse independent syntax file %s: %w", filename, err)
		}
		files[index] = fresh
	}
	info := t15CallFreshTypesInfo()
	config := types.Config{GoVersion: fixture.pkg.Types.GoVersion()}
	typesPkg, err := config.Check(t15CallPackagePath, authority.fset, files, info)
	if err != nil {
		return fmt.Errorf("type-check independent package syntax files: %w", err)
	}
	declarations := make(map[string]*ast.FuncDecl, 2)
	formatted := make(map[string]string, 2)
	for _, file := range files {
		for _, item := range file.Decls {
			declaration, ok := item.(*ast.FuncDecl)
			if !ok || declaration.Name == nil {
				return fmt.Errorf("independent package contains an unexpected declaration %T", item)
			}
			name := declaration.Name.Name
			if name != t15CallRoot && name != t15CallCallee {
				return fmt.Errorf("independent package contains out-of-scope function %q", name)
			}
			if _, exists := declarations[name]; exists {
				return fmt.Errorf("independent package contains duplicate function %q", name)
			}
			declarations[name] = declaration
			formatted[name], err = t15CallFormatDeclaration(authority.fset, declaration)
			if err != nil {
				return fmt.Errorf("format independent %s declaration: %w", name, err)
			}
		}
	}
	if len(declarations) != 2 {
		return fmt.Errorf("independent package declarations = %v", declarations)
	}
	authority.files = files
	authority.typesPkg = typesPkg
	authority.typesInfo = info
	authority.declarations = declarations
	authority.formatted = formatted
	return nil
}

func t15CallLoadPackage(t *testing.T, dir, pattern string) (*packages.Package, *ssa.Program, *ssa.Package) {
	t.Helper()
	loaded, err := packages.Load(&packages.Config{Mode: packages.LoadSyntax, Dir: dir}, pattern)
	if err != nil {
		t.Fatalf("packages.Load(%q): %v", pattern, err)
	}
	if len(loaded) != 1 || loaded[0] == nil {
		t.Fatalf("packages.Load(%q) returned %d packages", pattern, len(loaded))
	}
	pkg := loaded[0]
	if len(pkg.Errors) != 0 {
		t.Fatalf("packages.Load(%q) errors: %v", pattern, pkg.Errors)
	}
	program, ssaPackages := ssautil.Packages([]*packages.Package{pkg}, ssa.SanityCheckFunctions|ssa.BuildSerially)
	if program == nil || len(ssaPackages) != 1 || ssaPackages[0] == nil {
		t.Fatalf("could not build SSA for %q", pattern)
	}
	program.Build()
	return pkg, program, ssaPackages[0]
}

func newT15CallFixture(t *testing.T) *t15CallFixture {
	t.Helper()
	root := t15CallRepoRoot(t)
	pkg, program, ssaPkg := t15CallLoadPackage(t, root, t15CallPackagePath)
	if pkg.PkgPath != t15CallPackagePath || ssaPkg.Pkg == nil || ssaPkg.Pkg.Path() != t15CallPackagePath {
		t.Fatalf("loaded package identity = %q / %q", pkg.PkgPath, ssaPkg.Pkg.Path())
	}
	outer, inner := ssaPkg.Func(t15CallRoot), ssaPkg.Func(t15CallCallee)
	if outer == nil || inner == nil {
		t.Fatalf("Outer/Inner SSA selection = %p/%p", outer, inner)
	}
	innerIR, err := ssaextract.ExtractFunction(pkg, t15CallCallee)
	if err != nil {
		t.Fatalf("ssaextract.ExtractFunction(Inner): %v", err)
	}

	declarations := make(map[string]*ast.FuncDecl, 2)
	for _, file := range pkg.Syntax {
		if file == nil || file.Name.Name != "calls" {
			t.Fatalf("unexpected package syntax %T", file)
		}
		for _, declaration := range file.Decls {
			function, ok := declaration.(*ast.FuncDecl)
			if !ok {
				continue
			}
			if function.Recv != nil {
				t.Fatalf("unexpected method declaration %s", function.Name.Name)
			}
			name := function.Name.Name
			if name != t15CallRoot && name != t15CallCallee {
				t.Fatalf("out-of-scope package function %q was present", name)
			}
			if _, exists := declarations[name]; exists {
				t.Fatalf("duplicate declaration %q", name)
			}
			declarations[name] = function
		}
	}
	if len(declarations) != 2 {
		t.Fatalf("declared functions = %v, want Outer and Inner", declarations)
	}
	innerShape, err := t15CallParseSourceShape(declarations[t15CallCallee], t15CallCallee)
	if err != nil {
		t.Fatal(err)
	}
	outerShape, err := t15CallParseSourceShape(declarations[t15CallRoot], t15CallRoot)
	if err != nil {
		t.Fatal(err)
	}
	sourcePosition := pkg.Fset.PositionFor(declarations[t15CallRoot].Name.Pos(), false)
	fixture := &t15CallFixture{
		root: root, pkg: pkg, program: program, ssaPkg: ssaPkg,
		outer: outer, inner: inner, decls: declarations,
		innerShape: innerShape, outerShape: outerShape, innerIR: innerIR,
		sourcePath: sourcePosition.Filename,
		callSite:   pkg.Fset.PositionFor(outerShape.call.Lparen, false),
	}
	authority, err := t15CallCaptureFixtureAuthority(fixture)
	if err != nil {
		t.Fatalf("capture immutable call fixture authority: %v", err)
	}
	fixture.authority = authority
	if err := t15CallValidate(fixture); err != nil {
		t.Fatalf("call integration validation: %v", err)
	}
	return fixture
}

func t15CallCheckSourcePath(fixture *t15CallFixture, path string) error {
	same, err := t15CallSameCanonicalFile(fixture.root, path, filepath.Join(fixture.root, t15CallSourcePath))
	if err != nil {
		return err
	}
	if !same {
		return fmt.Errorf("source file = %q, want %q", path, t15CallSourcePath)
	}
	return nil
}

func t15CallCheckSSAFunction(fixture *t15CallFixture, name string, function *ssa.Function) error {
	declaration := fixture.decls[name]
	if declaration == nil || function == nil {
		return fmt.Errorf("%s declaration/SSA function is missing", name)
	}
	if function.Name() != name || function.Pkg != fixture.ssaPkg || function.Pkg.Pkg == nil || function.Pkg.Pkg.Path() != t15CallPackagePath {
		return fmt.Errorf("%s has inconsistent package/SSA identity", name)
	}
	if function.Parent() != nil || function.Synthetic != "" || len(function.FreeVars) != 0 {
		return fmt.Errorf("%s is not a package-level source function", name)
	}
	object := function.Object()
	declared := fixture.pkg.Types.Scope().Lookup(name)
	declaredFunction, ok := declared.(*types.Func)
	if !ok || object == nil || object != declared || fixture.pkg.TypesInfo.Defs[declaration.Name] != declared {
		return fmt.Errorf("%s does not match its Go declaration object", name)
	}
	if function.Pos() != declaration.Name.Pos() || object.Pos() != declaration.Name.Pos() {
		return fmt.Errorf("%s declaration position/identity mismatch", name)
	}
	if declaration.Name.Name != name || declaration.Recv != nil || declaration.Body == nil {
		return fmt.Errorf("%s is not the pinned package declaration", name)
	}

	signature := function.Signature
	if signature == nil || !types.Identical(signature, declaredFunction.Type()) {
		return fmt.Errorf("%s SSA/Go signature mismatch", name)
	}
	if signature.Recv() != nil || signature.Variadic() || signature.TypeParams() != nil ||
		function.TypeParams() != nil || function.TypeArgs() != nil {
		return fmt.Errorf("%s has an unsupported signature", name)
	}
	if signature.Params().Len() != 1 || signature.Results().Len() != 1 {
		return fmt.Errorf("%s signature arity = %d/%d", name, signature.Params().Len(), signature.Results().Len())
	}
	declaredSignature, ok := declaredFunction.Type().(*types.Signature)
	if !ok || declaredSignature == nil || declaredSignature.Params().Len() != 1 || declaredSignature.Results().Len() != 1 {
		return fmt.Errorf("%s declared signature arity/type mismatch", name)
	}
	declaredParameter := declaredSignature.Params().At(0)
	declaredResult := declaredSignature.Results().At(0)
	parameter := signature.Params().At(0)
	result := signature.Results().At(0)
	if parameter.Name() != t15CallParameter || !types.Identical(parameter.Type(), types.Typ[types.Bool]) ||
		result.Name() != "" || !types.Identical(result.Type(), types.Typ[types.Bool]) {
		return fmt.Errorf("%s signature = %s, want func(value bool) bool", name, signature)
	}
	if len(function.Params) != 1 || function.Params[0] == nil || function.Params[0].Name() != t15CallParameter ||
		!types.Identical(function.Params[0].Type(), types.Typ[types.Bool]) ||
		function.Params[0].Object() != parameter {
		return fmt.Errorf("%s SSA parameter order/identity mismatch", name)
	}

	if len(declaration.Type.Params.List) != 1 || len(declaration.Type.Params.List[0].Names) != 1 ||
		declaration.Type.Params.List[0].Names[0].Name != t15CallParameter {
		return fmt.Errorf("%s source parameter order/name mismatch", name)
	}
	parameterType, ok := declaration.Type.Params.List[0].Type.(*ast.Ident)
	if !ok || parameterType.Name != "bool" || len(declaration.Type.Results.List) != 1 ||
		len(declaration.Type.Results.List[0].Names) != 0 {
		return fmt.Errorf("%s source signature mismatch", name)
	}
	resultType, ok := declaration.Type.Results.List[0].Type.(*ast.Ident)
	if !ok || resultType.Name != "bool" {
		return fmt.Errorf("%s source result type mismatch", name)
	}
	parameterName := declaration.Type.Params.List[0].Names[0]
	if function.Params[0].Pos() != parameterName.Pos() || parameter.Pos() != parameterName.Pos() {
		return fmt.Errorf("%s parameter position mismatch", name)
	}
	if function.Syntax() != declaration {
		return fmt.Errorf("%s declaration position/identity mismatch", name)
	}
	for _, position := range []token.Pos{function.Pos(), function.Params[0].Pos()} {
		physical := fixture.pkg.Fset.PositionFor(position, false)
		if err := t15CallPositionMatches(fixture.root, fixture.pkg.Fset, physical, position); err != nil {
			return fmt.Errorf("%s position: %w", name, err)
		}
	}

	actualSourceSignature, err := t15CallSourceSignatureIdents(declaration)
	if err != nil {
		return fmt.Errorf("%s source signature identifiers: %w", name, err)
	}
	freshSourceSignature, freshFset, err := t15CallFreshSourceSignature(fixture, name)
	if err != nil {
		return fmt.Errorf("%s independent source binding: %w", name, err)
	}
	if actualSourceSignature.name.Name != freshSourceSignature.name.Name ||
		actualSourceSignature.parameterName.Name != freshSourceSignature.parameterName.Name ||
		actualSourceSignature.parameterType.Name != freshSourceSignature.parameterType.Name ||
		actualSourceSignature.resultType.Name != freshSourceSignature.resultType.Name {
		return fmt.Errorf("%s source signature differs from the fresh pinned source", name)
	}
	bindings := []struct {
		label string
		got   token.Pos
		want  token.Pos
	}{
		{"declaration name (SSA function)", function.Pos(), freshSourceSignature.name.Pos()},
		{"declaration name (Go object)", object.Pos(), freshSourceSignature.name.Pos()},
		{"declaration name (AST)", actualSourceSignature.name.Pos(), freshSourceSignature.name.Pos()},
		{"parameter name (SSA signature)", parameter.Pos(), freshSourceSignature.parameterName.Pos()},
		{"parameter name (SSA parameter)", function.Params[0].Pos(), freshSourceSignature.parameterName.Pos()},
		{"parameter name (AST)", actualSourceSignature.parameterName.Pos(), freshSourceSignature.parameterName.Pos()},
		{"parameter type identifier (AST)", actualSourceSignature.parameterType.Pos(), freshSourceSignature.parameterType.Pos()},
		{"result type identifier (AST)", actualSourceSignature.resultType.Pos(), freshSourceSignature.resultType.Pos()},
		{"unnamed result (SSA signature)", result.Pos(), freshSourceSignature.resultType.Pos()},
	}
	for _, binding := range bindings {
		if err := t15CallCheckIndependentPosition(fixture, fixture.pkg.Fset, binding.got, freshFset, binding.want, binding.label); err != nil {
			return fmt.Errorf("%s %s: %w", name, binding.label, err)
		}
	}

	universeBool, ok := types.Universe.Lookup("bool").(*types.TypeName)
	if !ok || universeBool == nil {
		return fmt.Errorf("%s universe bool TypeName is unavailable", name)
	}
	if fixture.pkg.TypesInfo.Defs[parameterName] != declaredParameter {
		return fmt.Errorf("%s parameter Defs identity mismatch", name)
	}
	if fixture.pkg.TypesInfo.Uses[parameterType] != universeBool ||
		fixture.pkg.TypesInfo.Uses[resultType] != universeBool {
		return fmt.Errorf("%s parameter/result type Uses identity mismatch", name)
	}
	if parameter != declaredParameter || parameter.Pkg() != declaredParameter.Pkg() ||
		result != declaredResult || result.Pkg() != declaredResult.Pkg() {
		return fmt.Errorf("%s SSA result/parameter variable identity/package mismatch", name)
	}
	return t15CallCheckSourcePath(fixture, fixture.pkg.Fset.PositionFor(declaration.Name.Pos(), false).Filename)
}

func t15CallCheckSSA(fixture *t15CallFixture) error {
	if err := t15CallCheckSSAFunction(fixture, t15CallRoot, fixture.outer); err != nil {
		return err
	}
	return t15CallCheckSSAFunction(fixture, t15CallCallee, fixture.inner)
}

func t15CallCheckInnerIR(fixture *t15CallFixture) error {
	function := fixture.innerIR
	if function == nil {
		return errors.New("missing extracted Inner IR")
	}
	if err := ir.ValidateFunction(function); err != nil {
		return err
	}
	if function.ID != t15CallPackagePath+".Inner" || function.PackagePath != t15CallPackagePath || function.Name != t15CallCallee {
		return fmt.Errorf("extracted Inner identity = %+v", function)
	}
	wantSignature := ir.Signature{Params: []ir.Type{ir.TypeBool}, Results: []ir.Type{ir.TypeBool}}
	if !reflect.DeepEqual(function.Signature, wantSignature) {
		return fmt.Errorf("extracted Inner signature = %+v, want %+v", function.Signature, wantSignature)
	}
	if err := t15CallCheckSourcePath(fixture, function.Source.Path); err != nil {
		return fmt.Errorf("extracted Inner source path: %w", err)
	}
	if err := t15CallCheckSourcePath(fixture, function.Position.File); err != nil {
		return fmt.Errorf("extracted Inner declaration path: %w", err)
	}
	digest, err := t15CallSourceDigest(fixture)
	if err != nil {
		return err
	}
	if function.Source.SHA256 != digest {
		return fmt.Errorf("extracted Inner source SHA-256 = %x, want %x", function.Source.SHA256, digest)
	}
	declaration := fixture.decls[t15CallCallee]
	if err := t15CallIRPositionMatches(fixture.root, function.Position, fixture.pkg.Fset, declaration.Name.Pos()); err != nil {
		return fmt.Errorf("extracted Inner declaration position: %w", err)
	}

	var parameters []*ir.Value
	for _, value := range function.Values {
		if value != nil && value.Kind == ir.ValueParameter {
			parameters = append(parameters, value)
		}
	}
	if len(parameters) != 1 || parameters[0].Type != ir.TypeBool {
		return fmt.Errorf("extracted Inner parameters = %+v", parameters)
	}
	parameterName := declaration.Type.Params.List[0].Names[0]
	if err := t15CallIRPositionMatches(fixture.root, parameters[0].Source, fixture.pkg.Fset, parameterName.Pos()); err != nil {
		return fmt.Errorf("extracted Inner parameter position: %w", err)
	}
	if len(function.Blocks) != 1 || function.Entry == nil || function.Entry != function.Blocks[0] ||
		len(function.Entry.Successors) != 0 || len(function.Entry.Instructions) != 2 {
		return fmt.Errorf("extracted Inner is not one straight-line block with two instructions")
	}
	notInstruction := function.Entry.Instructions[0]
	returnInstruction := function.Entry.Instructions[1]
	if notInstruction == nil || notInstruction.Op != ir.OpNot || notInstruction.Result == nil ||
		notInstruction.Result.Type != ir.TypeBool || len(notInstruction.Operands) != 1 || notInstruction.Operands[0] != parameters[0] ||
		returnInstruction == nil || returnInstruction.Op != ir.OpReturn || len(returnInstruction.Operands) != 1 ||
		returnInstruction.Operands[0] != notInstruction.Result {
		return fmt.Errorf("extracted Inner shape is not Not(value)/Return(not)")
	}
	if fixture.authority == nil || fixture.authority.source == nil {
		return errors.New("missing independent fresh source authority")
	}
	innerSource := fixture.authority.source.innerSource
	if err := t15CallIRPositionMatches(fixture.root, notInstruction.Source, fixture.pkg.Fset, innerSource.notPos); err != nil {
		return fmt.Errorf("extracted Inner NOT position: %w", err)
	}
	if err := t15CallIRPositionMatches(fixture.root, returnInstruction.Source, fixture.pkg.Fset, innerSource.returnStmtPos); err != nil {
		return fmt.Errorf("extracted Inner Return position: %w", err)
	}
	return nil
}

func t15CallStraightLineBlock(function *ssa.Function, instructionCount int) (*ssa.BasicBlock, error) {
	if function == nil {
		return nil, errors.New("nil SSA function")
	}
	if len(function.Blocks) != 1 || function.Blocks[0] == nil ||
		function.Recover != nil || len(function.Locals) != 0 || len(function.AnonFuncs) != 0 {
		return nil, fmt.Errorf("%s has extra function/CFG structure", function.Name())
	}
	block := function.Blocks[0]
	if len(block.Preds) != 0 || len(block.Succs) != 0 || len(block.Instrs) != instructionCount {
		return nil, fmt.Errorf("%s block shape has %d instructions and %d successors", function.Name(), len(block.Instrs), len(block.Succs))
	}
	return block, nil
}

func t15CallCheckNot(instruction ssa.Instruction, parameter *ssa.Parameter, source token.Pos, fixture *t15CallFixture) (*ssa.UnOp, error) {
	not, ok := instruction.(*ssa.UnOp)
	if !ok || not.Op != token.NOT || not.X != parameter || !types.Identical(not.Type(), types.Typ[types.Bool]) {
		return nil, fmt.Errorf("expected Boolean Not(parameter), got %T %v", instruction, instruction)
	}
	physical := fixture.pkg.Fset.PositionFor(not.Pos(), false)
	if err := t15CallPositionMatches(fixture.root, fixture.pkg.Fset, physical, source); err != nil {
		return nil, fmt.Errorf("NOT position: %w", err)
	}
	return not, nil
}

func t15CallCheckReturn(instruction ssa.Instruction, result ssa.Value, source token.Pos, fixture *t15CallFixture) error {
	returnInstruction, ok := instruction.(*ssa.Return)
	if !ok || len(returnInstruction.Results) != 1 || returnInstruction.Results[0] != result {
		return fmt.Errorf("expected Return(%v), got %T %v", result, instruction, instruction)
	}
	physical := fixture.pkg.Fset.PositionFor(returnInstruction.Pos(), false)
	if err := t15CallPositionMatches(fixture.root, fixture.pkg.Fset, physical, source); err != nil {
		return fmt.Errorf("Return position: %w", err)
	}
	return nil
}

func t15CallCheckShapes(fixture *t15CallFixture) error {
	if err := t15CallCheckFreshSourceAuthority(fixture); err != nil {
		return err
	}
	innerSource := fixture.authority.source.innerSource
	outerSource := fixture.authority.source.outerSource
	innerBlock, err := t15CallStraightLineBlock(fixture.inner, 2)
	if err != nil {
		return err
	}
	innerNot, err := t15CallCheckNot(innerBlock.Instrs[0], fixture.inner.Params[0], innerSource.notPos, fixture)
	if err != nil {
		return fmt.Errorf("Inner: %w", err)
	}
	if err := t15CallCheckReturn(innerBlock.Instrs[1], innerNot, innerSource.returnStmtPos, fixture); err != nil {
		return fmt.Errorf("Inner: %w", err)
	}

	outerBlock, err := t15CallStraightLineBlock(fixture.outer, 3)
	if err != nil {
		return err
	}
	outerNot, err := t15CallCheckNot(outerBlock.Instrs[0], fixture.outer.Params[0], outerSource.notPos, fixture)
	if err != nil {
		return fmt.Errorf("Outer: %w", err)
	}
	call, ok := outerBlock.Instrs[1].(*ssa.Call)
	if !ok || call.Common() == nil || call.Common().IsInvoke() || len(call.Common().Args) != 1 || call.Common().Args[0] != outerNot {
		return fmt.Errorf("Outer shape is not Not(value)/direct-call/Return")
	}
	common := call.Common()
	if common.StaticCallee() != fixture.inner || common.Value != fixture.inner || !types.Identical(common.Signature(), fixture.inner.Signature) {
		return fmt.Errorf("Outer direct-call target/signature mismatch")
	}
	physical := fixture.pkg.Fset.PositionFor(call.Pos(), false)
	if err := t15CallPositionMatches(fixture.root, fixture.pkg.Fset, physical, outerSource.callLparen); err != nil {
		return fmt.Errorf("Outer call-site position: %w", err)
	}
	if err := t15CallCheckReturn(outerBlock.Instrs[2], call, outerSource.returnStmtPos, fixture); err != nil {
		return fmt.Errorf("Outer: %w", err)
	}
	return nil
}

func t15CallPositionString(root string, fset *token.FileSet, position token.Pos) (string, error) {
	physical := fset.PositionFor(position, false)
	if physical.Line == 0 || physical.Column == 0 || physical.Filename == "" {
		return "", fmt.Errorf("unknown call-site position %v", position)
	}
	canonical, err := t15CallCanonicalFile(root, physical.Filename)
	if err != nil {
		return "", err
	}
	return fmt.Sprintf("%s:%d:%d", canonical, physical.Line, physical.Column), nil
}

func t15CallDirectCallEdge(root string, fset *token.FileSet, caller *ssa.Function, instruction *ssa.Call, declared map[string]*ssa.Function, ssaPkg *ssa.Package) (callproof.CallEdge, error) {
	var edge callproof.CallEdge
	if instruction == nil || instruction.Common() == nil {
		return edge, errors.New("nil call instruction")
	}
	common := instruction.Common()
	if common.IsInvoke() {
		return edge, fmt.Errorf("reachable invoke at %s is outside the static closure", caller.Name())
	}
	if _, ok := common.Value.(*ssa.Builtin); ok {
		return edge, fmt.Errorf("reachable builtin call at %s", caller.Name())
	}
	if _, ok := common.Value.(*ssa.MakeClosure); ok {
		return edge, fmt.Errorf("reachable closure call at %s", caller.Name())
	}
	callee := common.StaticCallee()
	if callee == nil {
		return edge, fmt.Errorf("reachable indirect call at %s", caller.Name())
	}
	if callee.Parent() != nil || callee.Synthetic != "" {
		return edge, fmt.Errorf("reachable closure/synthetic call at %s", caller.Name())
	}
	if callee.Pkg == nil || callee.Pkg != ssaPkg || callee.Pkg.Pkg == nil || callee.Pkg.Pkg.Path() == "" {
		return edge, fmt.Errorf("reachable call at %s leaves the selected package", caller.Name())
	}
	allowed, ok := declared[callee.Name()]
	if !ok || allowed != callee || common.Value != callee {
		return edge, fmt.Errorf("reachable call target %s is not the declared package function", callee.Name())
	}
	site, err := t15CallPositionString(root, fset, instruction.Pos())
	if err != nil {
		return edge, err
	}
	if site == "" {
		return edge, errors.New("empty callsite identity")
	}
	return callproof.CallEdge{Caller: caller.Name(), Callee: callee.Name(), Site: site}, nil
}

func t15CallCFGReachableBlocks(function *ssa.Function) (map[*ssa.BasicBlock]struct{}, error) {
	if function == nil {
		return nil, errors.New("nil SSA function")
	}
	if len(function.Blocks) == 0 || function.Blocks[0] == nil {
		return nil, fmt.Errorf("%s has no SSA entry block", function.Name())
	}
	reachable := make(map[*ssa.BasicBlock]struct{})
	worklist := []*ssa.BasicBlock{function.Blocks[0]}
	for len(worklist) != 0 {
		block := worklist[0]
		worklist = worklist[1:]
		if block == nil {
			return nil, fmt.Errorf("%s contains a nil block", function.Name())
		}
		if _, seen := reachable[block]; seen {
			continue
		}
		reachable[block] = struct{}{}
		worklist = append(worklist, block.Succs...)
	}
	if len(reachable) != len(function.Blocks) {
		return nil, fmt.Errorf("%s contains unreachable SSA blocks; refusing to silently verify them", function.Name())
	}
	return reachable, nil
}

func t15CallRawEdges(fixture *t15CallFixture) ([]callproof.CallEdge, error) {
	declared := map[string]*ssa.Function{t15CallRoot: fixture.outer, t15CallCallee: fixture.inner}
	reachable := map[*ssa.Function]struct{}{fixture.outer: {}}
	worklist := []*ssa.Function{fixture.outer}
	var edges []callproof.CallEdge
	for len(worklist) != 0 {
		caller := worklist[0]
		worklist = worklist[1:]
		if caller.Pkg != fixture.ssaPkg || caller.Synthetic != "" || caller.Parent() != nil {
			return nil, fmt.Errorf("reachable function %s is outside the selected package", caller.Name())
		}
		if _, err := t15CallCFGReachableBlocks(caller); err != nil {
			return nil, err
		}
		for _, block := range caller.Blocks {
			for _, instruction := range block.Instrs {
				switch current := instruction.(type) {
				case *ssa.Call:
					edge, err := t15CallDirectCallEdge(fixture.root, fixture.program.Fset, caller, current, declared, fixture.ssaPkg)
					if err != nil {
						return nil, err
					}
					edges = append(edges, edge)
					if _, seen := reachable[current.Common().StaticCallee()]; !seen {
						reachable[current.Common().StaticCallee()] = struct{}{}
						worklist = append(worklist, current.Common().StaticCallee())
					}
				case *ssa.Go:
					return nil, fmt.Errorf("reachable go call at %s", caller.Name())
				case *ssa.Defer:
					return nil, fmt.Errorf("reachable defer call at %s", caller.Name())
				case *ssa.MakeClosure:
					return nil, fmt.Errorf("reachable closure at %s", caller.Name())
				}
			}
		}
	}
	return edges, nil
}

func t15CallStaticEdges(fixture *t15CallFixture) ([]callproof.CallEdge, error) {
	graph := static.CallGraph(fixture.program)
	declared := map[string]*ssa.Function{t15CallRoot: fixture.outer, t15CallCallee: fixture.inner}
	reachable := map[*ssa.Function]struct{}{fixture.outer: {}}
	worklist := []*ssa.Function{fixture.outer}
	var edges []callproof.CallEdge
	for len(worklist) != 0 {
		caller := worklist[0]
		worklist = worklist[1:]
		node := graph.Nodes[caller]
		if node == nil {
			return nil, fmt.Errorf("static call graph has no node for %s", caller.Name())
		}
		for _, edge := range node.Out {
			if edge == nil || edge.Caller == nil || edge.Callee == nil || edge.Callee.Func == nil {
				return nil, fmt.Errorf("static call graph contains a malformed edge from %s", caller.Name())
			}
			call, ok := edge.Site.(*ssa.Call)
			if !ok {
				return nil, fmt.Errorf("static edge %s -> %s has non-call site %T", caller.Name(), edge.Callee.Func.Name(), edge.Site)
			}
			if edge.Caller.Func != caller || edge.Callee.Func != call.Common().StaticCallee() {
				return nil, fmt.Errorf("static edge identity mismatch at %s", caller.Name())
			}
			converted, err := t15CallDirectCallEdge(fixture.root, fixture.program.Fset, caller, call, declared, fixture.ssaPkg)
			if err != nil {
				return nil, err
			}
			edges = append(edges, converted)
			callee := edge.Callee.Func
			if _, seen := reachable[callee]; !seen {
				reachable[callee] = struct{}{}
				worklist = append(worklist, callee)
			}
		}
	}
	return edges, nil
}

func t15CallCheckEdgeMultiset(raw, staticEdges []callproof.CallEdge) error {
	rawCounts := make(map[callproof.CallEdge]int, len(raw))
	staticCounts := make(map[callproof.CallEdge]int, len(staticEdges))
	for _, edge := range raw {
		rawCounts[edge]++
	}
	for _, edge := range staticEdges {
		staticCounts[edge]++
	}
	for edge, count := range rawCounts {
		if count != 1 || staticCounts[edge] != count {
			return fmt.Errorf("raw/static edge mismatch for %+v: raw=%d static=%d", edge, count, staticCounts[edge])
		}
	}
	for edge, count := range staticCounts {
		if count != 1 || rawCounts[edge] != count {
			return fmt.Errorf("static/raw edge mismatch for %+v: static=%d raw=%d", edge, count, rawCounts[edge])
		}
	}
	if len(raw) != len(staticEdges) {
		return fmt.Errorf("raw/static edge counts = %d/%d", len(raw), len(staticEdges))
	}
	return nil
}

func t15CallCheckPinnedEdges(edges []callproof.CallEdge, expectedSite string) error {
	if len(edges) != 1 {
		return fmt.Errorf("pinned reachable edge count = %d, want exactly one", len(edges))
	}
	edge := edges[0]
	if edge.Caller != t15CallRoot || edge.Callee != t15CallCallee || edge.Site == "" {
		return fmt.Errorf("pinned reachable edge = %+v", edge)
	}
	if expectedSite != "" && edge.Site != expectedSite {
		return fmt.Errorf("callsite = %q, want %q", edge.Site, expectedSite)
	}
	return nil
}

func t15CallCheckEdgeSets(fixture *t15CallFixture, raw, staticEdges []callproof.CallEdge) error {
	declared := []string{t15CallRoot, t15CallCallee}
	if err := callproof.CheckReachableClosure(raw, t15CallRoot, declared); err != nil {
		return fmt.Errorf("raw reachable closure: %w", err)
	}
	if err := callproof.CheckReachableClosure(staticEdges, t15CallRoot, declared); err != nil {
		return fmt.Errorf("static reachable closure: %w", err)
	}
	if err := t15CallCheckEdgeMultiset(raw, staticEdges); err != nil {
		return err
	}
	if fixture.authority == nil || fixture.authority.source == nil {
		return errors.New("missing independent fresh source authority")
	}
	expectedSite, err := t15CallPositionString(fixture.root, fixture.program.Fset, fixture.authority.source.outerSource.callLparen)
	if err != nil {
		return err
	}
	if err := t15CallCheckPinnedEdges(raw, expectedSite); err != nil {
		return err
	}
	return t15CallCheckPinnedEdges(staticEdges, expectedSite)
}

func t15CallCaptureFixtureAuthority(fixture *t15CallFixture) (*t15CallFixtureAuthority, error) {
	if fixture == nil || fixture.pkg == nil || fixture.pkg.Types == nil ||
		fixture.pkg.TypesInfo == nil || fixture.pkg.Fset == nil || fixture.program == nil ||
		fixture.ssaPkg == nil {
		return nil, errors.New("incomplete loaded package/SSA graph")
	}
	authority := &t15CallFixtureAuthority{
		pkg:          fixture.pkg,
		program:      fixture.program,
		ssaPkg:       fixture.ssaPkg,
		typesPkg:     fixture.pkg.Types,
		typesInfo:    fixture.pkg.TypesInfo,
		scope:        fixture.pkg.Types.Scope(),
		fset:         fixture.pkg.Fset,
		functions:    make(map[string]*t15CallFunctionAuthority, 2),
		scopeObjects: make(map[string]types.Object),
		members:      make(map[string]ssa.Member, len(fixture.ssaPkg.Members)),
		syntax:       append([]*ast.File(nil), fixture.pkg.Syntax...),
		defs:         make(map[*ast.Ident]types.Object, len(fixture.pkg.TypesInfo.Defs)),
		uses:         make(map[*ast.Ident]types.Object, len(fixture.pkg.TypesInfo.Uses)),
		objects:      make(map[types.Object]*t15CallObjectAuthority),
		typeValues:   make(map[ast.Expr]t15CallTypeAndValueAuthority, len(fixture.pkg.TypesInfo.Types)),
		implicits:    make(map[ast.Node]types.Object, len(fixture.pkg.TypesInfo.Implicits)),
		selections:   make(map[*ast.SelectorExpr]*t15CallSelectionAuthority, len(fixture.pkg.TypesInfo.Selections)),
		scopes:       make(map[ast.Node]*t15CallScopeAuthority, len(fixture.pkg.TypesInfo.Scopes)),
		instances:    make(map[*ast.Ident]*t15CallInstanceAuthority, len(fixture.pkg.TypesInfo.Instances)),
		fileVersions: make(map[*ast.File]string, len(fixture.pkg.TypesInfo.FileVersions)),
		freshKeys:    make(map[ast.Node]ast.Node),
		typesPkgName: fixture.pkg.Types.Name(),
		typesPkgPath: fixture.pkg.Types.Path(),
		innerShape:   fixture.innerShape,
		outerShape:   fixture.outerShape,
		innerIR:      fixture.innerIR,
	}
	freshSource, err := t15CallCaptureFreshSourceAuthority(fixture)
	if err != nil {
		return nil, fmt.Errorf("capture independent source authority: %w", err)
	}
	authority.source = freshSource
	if len(authority.syntax) == 0 || freshSource.file == nil || len(freshSource.files) != len(authority.syntax) {
		return nil, fmt.Errorf("loaded/fresh syntax file counts = %d/%d", len(authority.syntax), len(freshSource.files))
	}
	for fileIndex, loadedFile := range authority.syntax {
		freshFile := freshSource.files[fileIndex]
		if loadedFile == nil || freshFile == nil {
			return nil, fmt.Errorf("loaded/fresh syntax file %d is nil", fileIndex)
		}
		if err := t15CallCheckIndependentPosition(fixture, fixture.pkg.Fset, loadedFile.Pos(), freshSource.fset, freshFile.Pos(), "loaded/fresh package file"); err != nil {
			return nil, fmt.Errorf("match loaded file %d to independent source: %w", fileIndex, err)
		}
		fileAuthority, err := t15CallCaptureSyntaxFileAuthority(fixture, loadedFile, freshFile, freshSource.fset)
		if err != nil {
			return nil, fmt.Errorf("capture whole-file authority for file %d: %w", fileIndex, err)
		}
		authority.syntaxFiles = append(authority.syntaxFiles, fileAuthority)
		for index, node := range fileAuthority.nodes {
			authority.freshKeys[node] = fileAuthority.freshNodes[index]
		}
	}
	for _, name := range []string{t15CallRoot, t15CallCallee} {
		function := fixture.ssaPkg.Func(name)
		declaration := fixture.decls[name]
		if function == nil || declaration == nil {
			return nil, fmt.Errorf("%s function/declaration is missing", name)
		}
		object, objectOK := function.Object().(*types.Func)
		declared, declaredOK := fixture.pkg.Types.Scope().Lookup(name).(*types.Func)
		if !objectOK || !declaredOK || object == nil || object != declared {
			return nil, fmt.Errorf("%s Go function/object identity is inconsistent", name)
		}
		signature, signatureOK := object.Type().(*types.Signature)
		if !signatureOK || signature == nil || function.Signature != signature {
			return nil, fmt.Errorf("%s Go/SSA signature identity is inconsistent", name)
		}
		if signature.Params().Len() != 1 || signature.Results().Len() != 1 ||
			len(function.Params) != 1 || function.Params[0] == nil {
			return nil, fmt.Errorf("%s does not have the pinned signature shape", name)
		}
		parameter := signature.Params().At(0)
		result := signature.Results().At(0)
		if function.Params[0].Object() != parameter || parameter.Pkg() != fixture.pkg.Types ||
			result.Pkg() != fixture.pkg.Types {
			return nil, fmt.Errorf("%s parameter/result object authority is inconsistent", name)
		}
		authority.functions[name] = &t15CallFunctionAuthority{
			function: function, ssaParameter: function.Params[0], object: object,
			signature: signature, parameter: parameter, result: result, declaration: declaration,
		}
	}
	for _, name := range fixture.pkg.Types.Scope().Names() {
		authority.scopeObjects[name] = fixture.pkg.Types.Scope().Lookup(name)
	}
	for name, member := range fixture.ssaPkg.Members {
		authority.members[name] = member
	}
	for identifier, object := range fixture.pkg.TypesInfo.Defs {
		authority.defs[identifier] = object
		if object != nil {
			authority.objects[object] = t15CallCaptureObjectAuthority(fixture.pkg.Fset, object)
		}
	}
	for identifier, object := range fixture.pkg.TypesInfo.Uses {
		authority.uses[identifier] = object
		if object != nil {
			authority.objects[object] = t15CallCaptureObjectAuthority(fixture.pkg.Fset, object)
		}
	}
	for node, object := range fixture.pkg.TypesInfo.Implicits {
		authority.implicits[node] = object
		if object != nil {
			authority.objects[object] = t15CallCaptureObjectAuthority(fixture.pkg.Fset, object)
		}
	}
	for expression, value := range fixture.pkg.TypesInfo.Types {
		authority.typeValues[expression] = t15CallCaptureTypeAndValueAuthority(value)
	}
	for selector, selection := range fixture.pkg.TypesInfo.Selections {
		authority.selections[selector] = t15CallCaptureSelectionAuthority(fixture.pkg.Fset, selection)
		if selection != nil && selection.Obj() != nil {
			authority.objects[selection.Obj()] = t15CallCaptureObjectAuthority(fixture.pkg.Fset, selection.Obj())
		}
	}
	scopeMemo := make(map[*types.Scope]*t15CallScopeAuthority)
	for node, scope := range fixture.pkg.TypesInfo.Scopes {
		authority.scopes[node] = t15CallCaptureScopeAuthority(fixture.pkg.Fset, scope, scopeMemo)
	}
	authority.packageScope = t15CallCaptureScopeAuthority(fixture.pkg.Fset, fixture.pkg.Types.Scope(), scopeMemo)
	for identifier, instance := range fixture.pkg.TypesInfo.Instances {
		authority.instances[identifier] = t15CallCaptureInstanceAuthority(instance)
	}
	for file, version := range fixture.pkg.TypesInfo.FileVersions {
		authority.fileVersions[file] = version
	}
	for _, initializer := range fixture.pkg.TypesInfo.InitOrder {
		authority.initOrder = append(authority.initOrder, t15CallCaptureInitializerAuthority(initializer))
	}
	typesState, err := t15CallCaptureTypesState(fixture)
	if err != nil {
		return nil, fmt.Errorf("capture deep go/types authority: %w", err)
	}
	authority.typesState = typesState
	packageState, err := t15CallCapturePackageState(fixture)
	if err != nil {
		return nil, fmt.Errorf("capture complete packages.Package authority: %w", err)
	}
	authority.packageState = packageState
	ssaState, err := t15CallCaptureSSAState(fixture)
	if err != nil {
		return nil, fmt.Errorf("capture reachable SSA authority: %w", err)
	}
	authority.ssaState = ssaState
	return authority, nil
}

// t15CallTypesVisit identifies a reference while encoding a graph. Pointer
// addresses are part of the encoding: replacing an object with an equal-looking
// foreign object is therefore different from preserving the original graph.
type t15CallTypesVisit struct {
	typ      reflect.Type
	kind     reflect.Kind
	pointer  uintptr
	length   int
	capacity int
}

func t15CallTypesCloneSeen(seen map[t15CallTypesVisit]bool) map[t15CallTypesVisit]bool {
	clone := make(map[t15CallTypesVisit]bool, len(seen))
	for visit, present := range seen {
		clone[visit] = present
	}
	return clone
}

func t15CallTypesReadableValue(value reflect.Value) reflect.Value {
	if value.CanInterface() {
		return value
	}
	if value.CanAddr() {
		return reflect.NewAt(value.Type(), unsafe.Pointer(value.UnsafeAddr())).Elem()
	}
	// Non-addressable values are not interfaceable through their original
	// flags. Clear reflect's read-only bits on a copy of the Value header so this
	// test-only authority encoder can inspect the same private state as
	// t15CallPrivateFieldValue. The underlying value and all other header bits
	// are left untouched.
	accessible := value
	header := (*struct {
		typ   unsafe.Pointer
		ptr   unsafe.Pointer
		flags uintptr
	})(unsafe.Pointer(&accessible))
	header.flags &^= (uintptr(1) << 5) | (uintptr(1) << 6)
	return accessible
}

// t15CallCheckMapKey rejects keys whose Go equality is non-reflexive because
// they contain a NaN. Interface, struct, and array keys are inspected through
// their dynamic/nested values; pointer and channel keys stop at their identity,
// because equality of those keys does not inspect the referenced value.
func t15CallCheckMapKey(value reflect.Value) error {
	if !value.IsValid() {
		return errors.New("invalid map key")
	}
	value = t15CallTypesReadableValue(value)
	switch value.Kind() {
	case reflect.Interface:
		if value.IsNil() {
			return nil
		}
		return t15CallCheckMapKey(value.Elem())
	case reflect.Ptr, reflect.Chan, reflect.UnsafePointer:
		return nil
	case reflect.Float32, reflect.Float64:
		floatValue := value.Float()
		if math.IsNaN(floatValue) {
			return fmt.Errorf("non-reflexive %s map key contains NaN", value.Type())
		}
		if floatValue == 0 && math.Signbit(floatValue) {
			return fmt.Errorf("ambiguous %s map key contains negative zero", value.Type())
		}
	case reflect.Complex64, reflect.Complex128:
		complexValue := value.Complex()
		if math.IsNaN(real(complexValue)) || math.IsNaN(imag(complexValue)) {
			return fmt.Errorf("non-reflexive %s map key contains NaN", value.Type())
		}
		if (real(complexValue) == 0 && math.Signbit(real(complexValue))) ||
			(imag(complexValue) == 0 && math.Signbit(imag(complexValue))) {
			return fmt.Errorf("ambiguous %s map key contains negative zero", value.Type())
		}
	case reflect.Struct:
		for index := 0; index < value.NumField(); index++ {
			if err := t15CallCheckMapKey(value.Field(index)); err != nil {
				return fmt.Errorf("nested map key field %s: %w", value.Type().Field(index).Name, err)
			}
		}
	case reflect.Array:
		for index := 0; index < value.Len(); index++ {
			if err := t15CallCheckMapKey(value.Index(index)); err != nil {
				return fmt.Errorf("nested map key element %d: %w", index, err)
			}
		}
	}
	return nil
}

// t15CallMapProjectionEntry keeps each encoded key attached to its encoded
// value until the deterministic sort. Sorting is only an ordering operation;
// it never discards or recombines key/value associations.
type t15CallMapProjectionEntry struct {
	key   string
	value string
}

// t15CallEncodeMapProjection encodes a logical current-state map projection.
// The projection covers map identity, length, and every current key/value
// entry. It deliberately does not cover backing storage or operation history:
// earlier mutations which restore identical logical state are not detectable
// and are not claimed as security passes or bypasses.
func t15CallEncodeMapProjection(prefix string, entries []t15CallMapProjectionEntry) (string, error) {
	seenKeys := make(map[string]struct{}, len(entries))
	for _, entry := range entries {
		if _, exists := seenKeys[entry.key]; exists {
			return "", fmt.Errorf("duplicate encoded map key %q; refusing ambiguous projection", entry.key)
		}
		seenKeys[entry.key] = struct{}{}
	}
	sort.Slice(entries, func(left, right int) bool {
		return entries[left].key < entries[right].key
	})
	var encoded strings.Builder
	encoded.WriteString(prefix)
	fmt.Fprintf(&encoded, "(len=%d){", len(entries))
	for _, entry := range entries {
		encoded.WriteString(entry.key)
		encoded.WriteString("=>")
		encoded.WriteString(entry.value)
		encoded.WriteByte(';')
	}
	encoded.WriteByte('}')
	return encoded.String(), nil
}

// t15CallWriteTypeToken writes an unambiguous length-prefixed token. Type
// identities must not depend on Type.String: different packages can contain
// named types with the same string representation.
func t15CallWriteTypeToken(encoded *strings.Builder, token string) {
	encoded.WriteString(strconv.Itoa(len(token)))
	encoded.WriteByte(':')
	encoded.WriteString(token)
}

// t15CallWriteTypeIdentity writes canonical type identity recursively. Named
// types use their package path and name, while unnamed composite types include
// their complete structure so named types nested in pointers, collections,
// structs, arrays, and interfaces cannot be hidden by a matching Type.String.
func t15CallWriteTypeIdentity(encoded *strings.Builder, typ reflect.Type) {
	if typ == nil {
		t15CallWriteTypeToken(encoded, "nil")
		return
	}
	if typ.Name() != "" || typ.PkgPath() != "" {
		encoded.WriteString("named{")
		t15CallWriteTypeToken(encoded, typ.PkgPath())
		t15CallWriteTypeToken(encoded, typ.Name())
		fmt.Fprintf(encoded, ";kind=%d}", typ.Kind())
		return
	}

	encoded.WriteString("unnamed{")
	fmt.Fprintf(encoded, "kind=%d;", typ.Kind())
	switch typ.Kind() {
	case reflect.Array:
		fmt.Fprintf(encoded, "len=%d;", typ.Len())
		t15CallWriteTypeIdentity(encoded, typ.Elem())
	case reflect.Chan:
		fmt.Fprintf(encoded, "dir=%d;", typ.ChanDir())
		t15CallWriteTypeIdentity(encoded, typ.Elem())
	case reflect.Func:
		fmt.Fprintf(encoded, "in=%d;out=%d;variadic=%t;", typ.NumIn(), typ.NumOut(), typ.IsVariadic())
		for index := 0; index < typ.NumIn(); index++ {
			t15CallWriteTypeIdentity(encoded, typ.In(index))
		}
		for index := 0; index < typ.NumOut(); index++ {
			t15CallWriteTypeIdentity(encoded, typ.Out(index))
		}
	case reflect.Interface:
		fmt.Fprintf(encoded, "methods=%d;", typ.NumMethod())
		for index := 0; index < typ.NumMethod(); index++ {
			method := typ.Method(index)
			t15CallWriteTypeToken(encoded, method.PkgPath)
			t15CallWriteTypeToken(encoded, method.Name)
			t15CallWriteTypeIdentity(encoded, method.Type)
		}
	case reflect.Map:
		t15CallWriteTypeIdentity(encoded, typ.Key())
		t15CallWriteTypeIdentity(encoded, typ.Elem())
	case reflect.Ptr, reflect.Slice:
		t15CallWriteTypeIdentity(encoded, typ.Elem())
	case reflect.Struct:
		fmt.Fprintf(encoded, "fields=%d;", typ.NumField())
		for index := 0; index < typ.NumField(); index++ {
			field := typ.Field(index)
			t15CallWriteTypeToken(encoded, field.PkgPath)
			t15CallWriteTypeToken(encoded, field.Name)
			t15CallWriteTypeToken(encoded, string(field.Tag))
			fmt.Fprintf(encoded, "anonymous=%t;", field.Anonymous)
			t15CallWriteTypeIdentity(encoded, field.Type)
		}
	}
	encoded.WriteByte('}')
}

func t15CallTypeIdentity(typ reflect.Type) string {
	var encoded strings.Builder
	t15CallWriteTypeIdentity(&encoded, typ)
	return encoded.String()
}

// t15CallEncodeTypesValue is a deterministic, cycle-safe reflection encoder
// for the complete reachable package/type graph. It reads private fields as
// well as the public API, includes map keys and reference identities, and does
// not treat AST, go/constant, or any other external package as opaque. A
// non-nil func, channel, or unsafe pointer is rejected rather than silently
// dropping its payload. The token.FileSet atomic cache is the one explicit
// exception: its target is loaded and encoded as an ordinary reachable graph.
func t15CallEncodeTypesValue(value reflect.Value, seen map[t15CallTypesVisit]bool) (string, error) {
	if !value.IsValid() {
		return "", errors.New("invalid reflection value cannot be compared")
	}
	value = t15CallTypesReadableValue(value)
	typeIdentity := t15CallTypeIdentity(value.Type())
	if value.Kind() == reflect.Interface {
		if value.IsNil() {
			return typeIdentity + "(nil)", nil
		}
		encoding, err := t15CallEncodeTypesValue(value.Elem(), seen)
		if err != nil {
			return "", err
		}
		return typeIdentity + "{" + encoding + "}", nil
	}

	visit := t15CallTypesVisit{typ: value.Type(), kind: value.Kind()}
	switch value.Kind() {
	case reflect.Ptr, reflect.Map, reflect.Slice, reflect.Chan, reflect.UnsafePointer:
		visit.pointer = value.Pointer()
	}
	if value.Kind() == reflect.Slice {
		// Two headers can share a backing array while having different lengths
		// or capacities. Include both in the cycle identity so one header cannot
		// hide another header's state behind a reference.
		visit.length = value.Len()
		visit.capacity = value.Cap()
	}
	prefix := typeIdentity
	if visit.pointer != 0 {
		prefix += fmt.Sprintf("@%x", visit.pointer)
	}
	if visit.pointer != 0 && (value.Kind() == reflect.Ptr || value.Kind() == reflect.Map || value.Kind() == reflect.Slice) {
		if seen[visit] {
			return prefix + "(ref)", nil
		}
		seen[visit] = true
	}

	switch value.Kind() {
	case reflect.Ptr:
		if value.IsNil() {
			return prefix + "(nil)", nil
		}
		encoding, err := t15CallEncodeTypesValue(value.Elem(), seen)
		if err != nil {
			return "", err
		}
		return prefix + "{" + encoding + "}", nil
	case reflect.Interface:
		return "", errors.New("unhandled interface value")
	case reflect.Struct:
		var encoded strings.Builder
		encoded.WriteString(prefix)
		encoded.WriteByte('{')
		for index := 0; index < value.NumField(); index++ {
			field := value.Type().Field(index)
			if value.Type() == reflect.TypeOf(token.FileSet{}) && field.Name == "last" {
				if field.Type != reflect.TypeOf(atomic.Pointer[token.File]{}) {
					return "", fmt.Errorf("unsupported token.FileSet cache type %s", field.Type)
				}
				cache := t15CallTypesReadableValue(value.Field(index))
				if !cache.CanAddr() {
					return "", errors.New("token.FileSet cache is not addressable")
				}
				typedCache, ok := cache.Addr().Interface().(*atomic.Pointer[token.File])
				if !ok {
					return "", errors.New("cannot access token.FileSet cache")
				}
				last := typedCache.Load()
				if last == nil {
					encoded.WriteString("last=nil;")
					continue
				}
				lastEncoding, err := t15CallEncodeTypesValue(reflect.ValueOf(last), seen)
				if err != nil {
					return "", fmt.Errorf("token.FileSet cache: %w", err)
				}
				encoded.WriteString("last=")
				encoded.WriteString(lastEncoding)
				encoded.WriteByte(';')
				continue
			}
			fieldEncoding, err := t15CallEncodeTypesValue(value.Field(index), seen)
			if err != nil {
				return "", fmt.Errorf("field %s: %w", field.Name, err)
			}
			encoded.WriteString(field.Name)
			encoded.WriteByte('=')
			encoded.WriteString(fieldEncoding)
			encoded.WriteByte(';')
		}
		encoded.WriteByte('}')
		return encoded.String(), nil
	case reflect.Slice:
		if value.IsNil() {
			return prefix + "(nil)", nil
		}
		var encoded strings.Builder
		encoded.WriteString(prefix)
		fmt.Fprintf(&encoded, "(len=%d,cap=%d)[", value.Len(), value.Cap())
		// Include the entire backing array, including elements beyond len. A
		// spare-capacity mutation must not become a new authority bypass.
		extended := value.Slice(0, value.Cap())
		for index := 0; index < extended.Len(); index++ {
			elementEncoding, err := t15CallEncodeTypesValue(extended.Index(index), seen)
			if err != nil {
				return "", fmt.Errorf("slice element %d: %w", index, err)
			}
			encoded.WriteString(elementEncoding)
			encoded.WriteByte(';')
		}
		encoded.WriteByte(']')
		return encoded.String(), nil
	case reflect.Array:
		var encoded strings.Builder
		encoded.WriteString(prefix)
		encoded.WriteByte('[')
		for index := 0; index < value.Len(); index++ {
			elementEncoding, err := t15CallEncodeTypesValue(value.Index(index), seen)
			if err != nil {
				return "", fmt.Errorf("array element %d: %w", index, err)
			}
			encoded.WriteString(elementEncoding)
			encoded.WriteByte(';')
		}
		encoded.WriteByte(']')
		return encoded.String(), nil
	case reflect.Map:
		if value.IsNil() {
			return prefix + "(nil)", nil
		}
		// MapRange preserves the association between each key and value even
		// for keys which cannot be used with MapIndex. Encode each entry in an
		// isolated branch of the ancestor seen-set, then sort complete pairs.
		entries := make([]t15CallMapProjectionEntry, 0, value.Len())
		iterator := value.MapRange()
		for iterator.Next() {
			key := iterator.Key()
			if err := t15CallCheckMapKey(key); err != nil {
				return "", fmt.Errorf("map %s: %w", value.Type(), err)
			}
			branchSeen := t15CallTypesCloneSeen(seen)
			keyEncoding, err := t15CallEncodeTypesValue(key, branchSeen)
			if err != nil {
				return "", err
			}
			valueEncoding, err := t15CallEncodeTypesValue(iterator.Value(), branchSeen)
			if err != nil {
				return "", err
			}
			entries = append(entries, t15CallMapProjectionEntry{key: keyEncoding, value: valueEncoding})
		}
		if len(entries) != value.Len() {
			return "", fmt.Errorf("map %s entry count changed during projection", value.Type())
		}
		projection, err := t15CallEncodeMapProjection(prefix, entries)
		if err != nil {
			return "", fmt.Errorf("map %s: %w", value.Type(), err)
		}
		return projection, nil
	case reflect.Func:
		if value.IsNil() {
			return prefix + "(nil)", nil
		}
		return "", fmt.Errorf("non-nil func %s has an unsafe-to-omit closure payload", value.Type())
	case reflect.Chan:
		if value.IsNil() {
			return prefix + "(nil)", nil
		}
		return "", fmt.Errorf("non-nil channel %s has an unsafe-to-omit payload", value.Type())
	case reflect.UnsafePointer:
		if value.Pointer() == 0 {
			return prefix + "(nil)", nil
		}
		return "", fmt.Errorf("non-nil unsafe pointer %s has an unsafe-to-omit payload", value.Type())
	case reflect.Bool:
		return fmt.Sprintf("%s(%t)", prefix, value.Bool()), nil
	case reflect.String:
		return fmt.Sprintf("%s(%q)", prefix, value.String()), nil
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return fmt.Sprintf("%s(%d)", prefix, value.Int()), nil
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Uintptr:
		return fmt.Sprintf("%s(%d)", prefix, value.Uint()), nil
	case reflect.Float32:
		return fmt.Sprintf("%s(float32=%08x)", prefix, math.Float32bits(float32(value.Float()))), nil
	case reflect.Float64:
		return fmt.Sprintf("%s(float64=%016x)", prefix, math.Float64bits(value.Float())), nil
	case reflect.Complex64:
		complexValue := value.Complex()
		return fmt.Sprintf("%s(complex64=%08x:%08x)", prefix,
			math.Float32bits(float32(real(complexValue))), math.Float32bits(float32(imag(complexValue)))), nil
	case reflect.Complex128:
		complexValue := value.Complex()
		return fmt.Sprintf("%s(complex128=%016x:%016x)", prefix,
			math.Float64bits(real(complexValue)), math.Float64bits(imag(complexValue))), nil
	default:
		return "", fmt.Errorf("unsupported reflection kind %s for %s", value.Kind(), value.Type())
	}
}

func t15CallCaptureTypesState(fixture *t15CallFixture) (state string, err error) {
	defer func() {
		if recovered := recover(); recovered != nil {
			state = ""
			err = fmt.Errorf("deep go/types graph encoding panic: %v", recovered)
		}
	}()
	if fixture == nil || fixture.pkg == nil || fixture.pkg.Types == nil || fixture.pkg.TypesInfo == nil {
		return "", errors.New("incomplete loaded go/types graph")
	}
	roots := []struct {
		name  string
		value any
	}{
		{"loaded package", fixture.pkg.Types},
		{"loaded TypesInfo", fixture.pkg.TypesInfo},
	}
	seen := make(map[t15CallTypesVisit]bool)
	var encoded strings.Builder
	for _, root := range roots {
		rootEncoding, err := t15CallEncodeTypesValue(reflect.ValueOf(root.value), seen)
		if err != nil {
			return "", fmt.Errorf("%s: %w", root.name, err)
		}
		fmt.Fprintf(&encoded, "%s=%s;", root.name, rootEncoding)
	}
	// Retain the complete immutable encoding, not merely a digest, so validation
	// compares every captured scalar, reference, map entry, and constant value.
	return encoded.String(), nil
}

func t15CallCapturePackageState(fixture *t15CallFixture) (state string, err error) {
	defer func() {
		if recovered := recover(); recovered != nil {
			state = ""
			err = fmt.Errorf("complete package graph encoding panic: %v", recovered)
		}
	}()
	if fixture == nil || fixture.pkg == nil || fixture.pkg.Fset == nil {
		return "", errors.New("incomplete loaded packages.Package/token.FileSet graph")
	}
	// packages.Package is the root authority for every exported and private
	// metadata field, including fields added by future x/tools versions. Fset is
	// also a root so its tree and file metadata cannot be hidden by a pointer
	// identity check or by omission from the package structure.
	roots := []struct {
		name  string
		value any
	}{
		{"loaded packages.Package", fixture.pkg},
		{"loaded token.FileSet", fixture.pkg.Fset},
	}
	seen := make(map[t15CallTypesVisit]bool)
	var encoded strings.Builder
	for _, root := range roots {
		rootEncoding, err := t15CallEncodeTypesValue(reflect.ValueOf(root.value), seen)
		if err != nil {
			return "", fmt.Errorf("%s: %w", root.name, err)
		}
		fmt.Fprintf(&encoded, "%s=%s;", root.name, rootEncoding)
	}
	return encoded.String(), nil
}

func t15CallCaptureSSAState(fixture *t15CallFixture) (state string, err error) {
	defer func() {
		if recovered := recover(); recovered != nil {
			state = ""
			err = fmt.Errorf("reachable SSA graph encoding panic: %v", recovered)
		}
	}()
	if fixture == nil || fixture.program == nil || fixture.ssaPkg == nil || fixture.outer == nil || fixture.inner == nil {
		return "", errors.New("incomplete reachable SSA graph")
	}
	// The program root covers all packages and caches reachable from SSA. The
	// additional roots ensure the selected functions remain covered even if a
	// tampered program package map omits them; shared seen state avoids
	// duplicate encodings while retaining every reachable object.
	roots := []struct {
		name  string
		value any
	}{
		{"SSA program", fixture.program},
		{"SSA package", fixture.ssaPkg},
		{"SSA Outer", fixture.outer},
		{"SSA Inner", fixture.inner},
	}
	seen := make(map[t15CallTypesVisit]bool)
	var encoded strings.Builder
	for _, root := range roots {
		rootEncoding, encodeErr := t15CallEncodeTypesValue(reflect.ValueOf(root.value), seen)
		if encodeErr != nil {
			return "", fmt.Errorf("%s: %w", root.name, encodeErr)
		}
		fmt.Fprintf(&encoded, "%s=%s;", root.name, rootEncoding)
	}
	return encoded.String(), nil
}

func t15CallFileSetCache(fset *token.FileSet) (*token.File, error) {
	if fset == nil {
		return nil, errors.New("nil token.FileSet")
	}
	field := reflect.ValueOf(fset).Elem().FieldByName("last")
	if !field.IsValid() {
		// Older token.FileSet implementations have no last cache. Their other
		// private fields are still covered by the reflection snapshot.
		return nil, nil
	}
	if field.Type() != reflect.TypeOf(atomic.Pointer[token.File]{}) {
		return nil, fmt.Errorf("unsupported token.FileSet cache type %s", field.Type())
	}
	cache := t15CallTypesReadableValue(field)
	if !cache.CanAddr() {
		return nil, errors.New("token.FileSet cache is not addressable")
	}
	typedCache, ok := cache.Addr().Interface().(*atomic.Pointer[token.File])
	if !ok {
		return nil, fmt.Errorf("cannot access token.FileSet cache %s", field.Type())
	}
	return typedCache.Load(), nil
}

func t15CallCheckFileSetCache(fset *token.FileSet) error {
	last, err := t15CallFileSetCache(fset)
	if err != nil {
		return err
	}
	if last == nil {
		return nil
	}
	// This early check is only a membership check: later position lookups may
	// refresh a legitimate derived cache. The immutable package snapshot also
	// encodes the cache target and payload. A foreign cache can redirect
	// Position lookups and is rejected before those lookups can repair it.
	found := false
	fset.Iterate(func(file *token.File) bool {
		if file == last {
			found = true
			return false
		}
		return true
	})
	if !found {
		return errors.New("token.FileSet last cache points outside the captured file tree")
	}
	return nil
}

func t15CallCheckTypesState(fixture *t15CallFixture) error {
	if fixture == nil || fixture.authority == nil {
		return nil // The established validator reports the missing authority.
	}
	if fixture.authority.typesState == "" {
		return errors.New("deep go/types authority snapshot is missing")
	}
	current, err := t15CallCaptureTypesState(fixture)
	if err != nil {
		return err
	}
	if current != fixture.authority.typesState {
		return errors.New("deep loaded go/types package/TypesInfo graph changed from the immutable snapshot")
	}
	if err := t15CallCheckFileSetCache(fixture.pkg.Fset); err != nil {
		return fmt.Errorf("token.FileSet authority: %w", err)
	}
	return nil
}

// The validator records this comparison before the established semantic
// oracles and repeats it afterward. Keeping both results prevents derived-state
// refresh from hiding a mutation, while the oracles can still provide their
// more specific AST/position diagnostics. The comparison covers every
// packages.Package field and any payload those oracles do not inspect.
func t15CallCheckSSAState(fixture *t15CallFixture) error {
	if fixture == nil || fixture.authority == nil {
		return nil // The established validator reports the missing authority.
	}
	if fixture.authority.ssaState == "" {
		return errors.New("reachable SSA authority snapshot is missing")
	}
	current, err := t15CallCaptureSSAState(fixture)
	if err != nil {
		return err
	}
	if current != fixture.authority.ssaState {
		return errors.New("reachable SSA/CFG graph changed from the immutable snapshot")
	}
	return nil
}

func t15CallCheckPackageState(fixture *t15CallFixture) error {
	if fixture == nil || fixture.authority == nil {
		return nil // The established validator reports the missing authority.
	}
	if fixture.authority.packageState == "" {
		return errors.New("complete packages.Package authority snapshot is missing")
	}
	current, err := t15CallCapturePackageState(fixture)
	if err != nil {
		return err
	}
	if current != fixture.authority.packageState {
		return errors.New("complete loaded packages.Package/token.FileSet graph changed from the immutable snapshot")
	}
	return nil
}

// Scope references are checked against fresh authority without recursively
// expanding the entire universe for every object binding. The deep snapshot
// above covers the complete graph; this check supplies an independent semantic
// comparison of the scope's position, bindings, and children.
func t15CallCheckScopeReferenceFresh(fixture *t15CallFixture, current, fresh *types.Scope, label string) error {
	if current == nil || fresh == nil {
		if current != nil || fresh != nil {
			return fmt.Errorf("%s fresh scope presence differs", label)
		}
		return nil
	}
	if current.Len() != fresh.Len() || current.NumChildren() != fresh.NumChildren() ||
		!reflect.DeepEqual(current.Names(), fresh.Names()) {
		return fmt.Errorf("%s loaded/fresh scope bindings or children differ", label)
	}
	currentPosition := fixture.pkg.Fset.PositionFor(current.Pos(), false)
	freshPosition := fixture.authority.source.fset.PositionFor(fresh.Pos(), false)
	if !reflect.DeepEqual(currentPosition, freshPosition) {
		return fmt.Errorf("%s loaded/fresh scope position = %+v/%+v", label, currentPosition, freshPosition)
	}
	return nil
}

func t15CallCheckFreshPosition(fixture *t15CallFixture, gotFset *token.FileSet, got token.Pos, wantFset *token.FileSet, want token.Pos, label string) error {
	if got == token.NoPos || want == token.NoPos {
		if got != want {
			return fmt.Errorf("%s position = %v, want %v", label, got, want)
		}
		return nil
	}
	return t15CallCheckIndependentPosition(fixture, gotFset, got, wantFset, want, label)
}

func t15CallCollectASTNodes(node ast.Node) []ast.Node {
	var nodes []ast.Node
	ast.Inspect(node, func(node ast.Node) bool {
		if node != nil {
			nodes = append(nodes, node)
		}
		return true
	})
	return nodes
}

func t15CallCollectFileNodes(file *ast.File) []ast.Node {
	if file == nil {
		return nil
	}
	nodes := t15CallCollectASTNodes(file)
	seen := make(map[ast.Node]struct{}, len(nodes))
	for _, node := range nodes {
		seen[node] = struct{}{}
	}
	appendTree := func(root ast.Node) {
		for _, node := range t15CallCollectASTNodes(root) {
			if _, ok := seen[node]; ok {
				continue
			}
			seen[node] = struct{}{}
			nodes = append(nodes, node)
		}
	}
	// ast.Walk intentionally does not traverse File.Comments. Include any
	// free-floating comments, and also preserve the secondary File lists.
	for _, group := range file.Comments {
		appendTree(group)
	}
	for _, imported := range file.Imports {
		appendTree(imported)
	}
	for _, identifier := range file.Unresolved {
		appendTree(identifier)
	}
	return nodes
}

func t15CallCaptureASTObject(object *ast.Object) *t15CallASTObjectAuthority {
	if object == nil {
		return nil
	}
	return &t15CallASTObjectAuthority{
		object: object, kind: object.Kind, name: object.Name,
		decl: object.Decl, data: object.Data, typ: object.Type,
	}
}

func t15CallSameASTValue(got, want any) bool {
	if got == nil || want == nil {
		return got == want
	}
	gotValue, wantValue := reflect.ValueOf(got), reflect.ValueOf(want)
	if gotValue.Type() != wantValue.Type() {
		return false
	}
	if gotValue.Kind() == reflect.Ptr {
		return gotValue.Pointer() == wantValue.Pointer()
	}
	return reflect.DeepEqual(got, want)
}

func t15CallCheckASTObject(got *ast.Object, want *t15CallASTObjectAuthority, label string) error {
	if got == nil || want == nil {
		if got != nil || want != nil {
			return fmt.Errorf("%s syntactic object presence changed", label)
		}
		return nil
	}
	if got != want.object || got.Kind != want.kind || got.Name != want.name ||
		!t15CallSameASTValue(got.Decl, want.decl) ||
		!t15CallSameASTValue(got.Data, want.data) ||
		!t15CallSameASTValue(got.Type, want.typ) {
		return fmt.Errorf("%s syntactic object identity/metadata changed", label)
	}
	return nil
}

func t15CallCaptureASScopeGraph(file *ast.File, nodes []ast.Node) (*ast.Scope, []*t15CallASScopeAuthority, map[*ast.Ident]*t15CallASTObjectAuthority) {
	memo := make(map[*ast.Scope]*t15CallASScopeAuthority)
	var order []*t15CallASScopeAuthority
	var capture func(*ast.Scope) *t15CallASScopeAuthority
	capture = func(scope *ast.Scope) *t15CallASScopeAuthority {
		if scope == nil {
			return nil
		}
		if existing := memo[scope]; existing != nil {
			return existing
		}
		snapshot := &t15CallASScopeAuthority{
			scope: scope, outer: scope.Outer, objects: make(map[string]*t15CallASTObjectAuthority, len(scope.Objects)),
			dataScopes: make(map[string]*t15CallASScopeAuthority), declScopes: make(map[string]*t15CallASScopeAuthority),
		}
		memo[scope] = snapshot
		order = append(order, snapshot)
		for name, object := range scope.Objects {
			snapshot.objects[name] = t15CallCaptureASTObject(object)
			if object == nil {
				continue
			}
			if data, ok := object.Data.(*ast.Scope); ok {
				snapshot.dataScopes[name] = capture(data)
			}
			if declaration, ok := object.Decl.(*ast.Scope); ok {
				snapshot.declScopes[name] = capture(declaration)
			}
		}
		snapshot.outerAuthority = capture(scope.Outer)
		return snapshot
	}
	capture(file.Scope)
	identifiers := make(map[*ast.Ident]*t15CallASTObjectAuthority)
	for _, node := range nodes {
		identifier, ok := node.(*ast.Ident)
		if !ok {
			continue
		}
		object := identifier.Obj
		identifiers[identifier] = t15CallCaptureASTObject(object)
		if object == nil {
			continue
		}
		if data, ok := object.Data.(*ast.Scope); ok {
			capture(data)
		}
		if declaration, ok := object.Decl.(*ast.Scope); ok {
			capture(declaration)
		}
	}
	return file.Scope, order, identifiers
}

func t15CallCheckASScope(got *ast.Scope, want *t15CallASScopeAuthority, label string) error {
	if got == nil || want == nil {
		if got != nil || want != nil {
			return fmt.Errorf("%s syntactic scope presence changed", label)
		}
		return nil
	}
	if got != want.scope || got.Outer != want.outer || len(got.Objects) != len(want.objects) {
		return fmt.Errorf("%s syntactic scope identity/shape changed", label)
	}
	for name, expected := range want.objects {
		object, ok := got.Objects[name]
		if !ok {
			return fmt.Errorf("%s syntactic scope object %q is missing", label, name)
		}
		if err := t15CallCheckASTObject(object, expected, label+" object "+name); err != nil {
			return err
		}
	}
	return nil
}

type t15CallASScopePair struct {
	current  *ast.Scope
	expected *ast.Scope
}

func t15CallCheckASScopeGraph(current *ast.Scope, expected *t15CallASScopeAuthority, label string, visited map[t15CallASScopePair]bool) error {
	if expected == nil {
		if current != nil {
			return fmt.Errorf("%s unexpected current syntactic scope", label)
		}
		return nil
	}
	if current == nil || current != expected.scope {
		return fmt.Errorf("%s current syntactic scope identity changed", label)
	}
	pair := t15CallASScopePair{current: current, expected: expected.scope}
	if visited[pair] {
		return nil
	}
	visited[pair] = true
	if err := t15CallCheckASScope(current, expected, label); err != nil {
		return err
	}
	if expected.outerAuthority != nil {
		if err := t15CallCheckASScopeGraph(current.Outer, expected.outerAuthority, label+" outer", visited); err != nil {
			return err
		}
	}
	for name, expectedObject := range expected.objects {
		currentObject := current.Objects[name]
		if currentObject == nil && expectedObject != nil {
			return fmt.Errorf("%s object %q disappeared during graph traversal", label, name)
		}
		if expectedScope := expected.dataScopes[name]; expectedScope != nil {
			currentScope, ok := currentObject.Data.(*ast.Scope)
			if !ok {
				return fmt.Errorf("%s object %q Data scope reference changed", label, name)
			}
			if err := t15CallCheckASScopeGraph(currentScope, expectedScope, label+" Data "+name, visited); err != nil {
				return err
			}
		}
		if expectedScope := expected.declScopes[name]; expectedScope != nil {
			currentScope, ok := currentObject.Decl.(*ast.Scope)
			if !ok {
				return fmt.Errorf("%s object %q Decl scope reference changed", label, name)
			}
			if err := t15CallCheckASScopeGraph(currentScope, expectedScope, label+" Decl "+name, visited); err != nil {
				return err
			}
		}
	}
	return nil
}

func t15CallFindASScope(scopes []*t15CallASScopeAuthority, scope *ast.Scope) *t15CallASScopeAuthority {
	for _, candidate := range scopes {
		if candidate.scope == scope {
			return candidate
		}
	}
	return nil
}

func t15CallCheckSliceIdentity[T comparable](got, want []T, label string) error {
	if len(got) != len(want) {
		return fmt.Errorf("%s slice length = %d, want %d", label, len(got), len(want))
	}
	for index := range want {
		if got[index] != want[index] {
			return fmt.Errorf("%s element %d identity changed", label, index)
		}
	}
	return nil
}

func t15CallCaptureSyntaxFileAuthority(fixture *t15CallFixture, loaded, fresh *ast.File, freshFset *token.FileSet) (t15CallSyntaxFileAuthority, error) {
	var authority t15CallSyntaxFileAuthority
	if loaded == nil || fresh == nil || freshFset == nil {
		return authority, errors.New("incomplete loaded/fresh syntax file")
	}
	nodes := t15CallCollectFileNodes(loaded)
	freshNodes := t15CallCollectFileNodes(fresh)
	if len(nodes) != len(freshNodes) {
		return authority, fmt.Errorf("loaded/fresh whole-file AST node counts = %d/%d", len(nodes), len(freshNodes))
	}
	for index := range nodes {
		if reflect.TypeOf(nodes[index]) != reflect.TypeOf(freshNodes[index]) {
			return authority, fmt.Errorf("loaded/fresh whole-file AST node %d types = %T/%T", index, nodes[index], freshNodes[index])
		}
	}
	var formatted strings.Builder
	if err := format.Node(&formatted, freshFset, fresh); err != nil {
		return authority, fmt.Errorf("format independent whole file: %w", err)
	}
	scope, scopes, identifiers := t15CallCaptureASScopeGraph(loaded, nodes)
	authority = t15CallSyntaxFileAuthority{
		file: loaded, nodes: nodes, fresh: fresh, freshNodes: freshNodes,
		formatted: formatted.String(), decls: append([]ast.Decl(nil), loaded.Decls...),
		imports:    append([]*ast.ImportSpec(nil), loaded.Imports...),
		unresolved: append([]*ast.Ident(nil), loaded.Unresolved...),
		comments:   append([]*ast.CommentGroup(nil), loaded.Comments...),
		goVersion:  loaded.GoVersion, scope: scope, scopes: scopes, identObjects: identifiers,
	}
	return authority, nil
}

func t15CallTypeQualifier(pkg *types.Package) string {
	if pkg == nil {
		return ""
	}
	// Include both path and name so an in-place Package.SetName is visible even
	// when a named type's printed representation would otherwise stay unchanged.
	return pkg.Path() + "@" + pkg.Name()
}

func t15CallCaptureTypeMetadata(typ types.Type) t15CallTypeMetadata {
	if typ == nil {
		return t15CallTypeMetadata{}
	}
	qualifier := t15CallTypeQualifier
	metadata := t15CallTypeMetadata{
		kind: fmt.Sprintf("%T", typ), text: types.TypeString(typ, qualifier),
		underlying: types.TypeString(typ.Underlying(), qualifier),
	}
	if basic, ok := typ.(*types.Basic); ok {
		metadata.basic = t15CallBasicMetadata{kind: basic.Kind(), info: basic.Info(), name: basic.Name()}
		metadata.hasBasic = true
	}
	return metadata
}

func t15CallCaptureObjectMetadataBase(fset *token.FileSet, object types.Object) t15CallObjectMetadata {
	if object == nil {
		return t15CallObjectMetadata{}
	}
	metadata := t15CallObjectMetadata{
		kind: fmt.Sprintf("%T", object), name: object.Name(),
		typ: t15CallCaptureTypeMetadata(object.Type()),
	}
	if pkg := object.Pkg(); pkg != nil {
		metadata.pkgPath, metadata.pkgName = pkg.Path(), pkg.Name()
	}
	if fset != nil {
		metadata.position = fset.PositionFor(object.Pos(), false)
	}
	if constantObject, ok := object.(*types.Const); ok {
		captured := t15CallCaptureConstantMetadata(constantObject.Val())
		metadata.constant = &captured
	}
	return metadata
}

func t15CallCaptureTupleMetadata(fset *token.FileSet, tuple *types.Tuple) []t15CallObjectMetadata {
	if tuple == nil {
		return nil
	}
	metadata := make([]t15CallObjectMetadata, tuple.Len())
	for index := 0; index < tuple.Len(); index++ {
		metadata[index] = t15CallCaptureObjectMetadataBase(fset, tuple.At(index))
	}
	return metadata
}

func t15CallCaptureTypeParamsMetadata(fset *token.FileSet, list *types.TypeParamList) []t15CallTypeParamMetadata {
	if list == nil {
		return nil
	}
	metadata := make([]t15CallTypeParamMetadata, list.Len())
	for index := 0; index < list.Len(); index++ {
		parameter := list.At(index)
		if parameter == nil {
			continue
		}
		metadata[index] = t15CallTypeParamMetadata{
			object:     t15CallCaptureObjectMetadata(fset, parameter.Obj()),
			constraint: t15CallCaptureTypeMetadata(parameter.Constraint()), index: index,
		}
	}
	return metadata
}

func t15CallCaptureSignatureMetadata(fset *token.FileSet, signature *types.Signature) t15CallSignatureMetadata {
	if signature == nil {
		return t15CallSignatureMetadata{}
	}
	metadata := t15CallSignatureMetadata{
		params:         t15CallCaptureTupleMetadata(fset, signature.Params()),
		results:        t15CallCaptureTupleMetadata(fset, signature.Results()),
		variadic:       signature.Variadic(),
		typeParams:     t15CallCaptureTypeParamsMetadata(fset, signature.TypeParams()),
		recvTypeParams: t15CallCaptureTypeParamsMetadata(fset, signature.RecvTypeParams()),
	}
	if receiver := signature.Recv(); receiver != nil {
		captured := t15CallCaptureObjectMetadataBase(fset, receiver)
		metadata.recv = &captured
	}
	return metadata
}

func t15CallCaptureSignatureAuthority(fset *token.FileSet, signature *types.Signature) *t15CallSignatureAuthority {
	if signature == nil {
		return nil
	}
	scope, _ := t15CallPrivateFieldValue(signature, "scope").Interface().(*types.Scope)
	return &t15CallSignatureAuthority{
		signature: signature, scope: scope, recv: signature.Recv(), params: signature.Params(), results: signature.Results(),
		typeParams: signature.TypeParams(), recvTypeParams: signature.RecvTypeParams(),
		metadata: t15CallCaptureSignatureMetadata(fset, signature),
	}
}

func t15CallCaptureObjectAuthority(fset *token.FileSet, object types.Object) *t15CallObjectAuthority {
	if object == nil {
		return nil
	}
	authority := &t15CallObjectAuthority{
		object: object, pkg: object.Pkg(), parent: object.Parent(), pos: object.Pos(), typ: object.Type(),
		metadata: t15CallCaptureObjectMetadataBase(fset, object),
	}
	if signature, ok := object.Type().(*types.Signature); ok {
		authority.signature = t15CallCaptureSignatureAuthority(fset, signature)
		authority.metadata.signature = &authority.signature.metadata
	}
	return authority
}

func t15CallCaptureObjectMetadata(fset *token.FileSet, object types.Object) t15CallObjectMetadata {
	authority := t15CallCaptureObjectAuthority(fset, object)
	if authority == nil {
		return t15CallObjectMetadata{}
	}
	return authority.metadata
}

func t15CallCheckObjectAuthority(fixture *t15CallFixture, object types.Object, expected *t15CallObjectAuthority, label string) error {
	if object == nil || expected == nil {
		if object != nil || expected != nil {
			return fmt.Errorf("%s Go object presence changed", label)
		}
		return nil
	}
	current := t15CallCaptureObjectAuthority(fixture.pkg.Fset, object)
	if object != expected.object || object.Pkg() != expected.pkg || object.Parent() != expected.parent ||
		object.Pos() != expected.pos || object.Type() != expected.typ || !reflect.DeepEqual(current.metadata, expected.metadata) {
		return fmt.Errorf("%s Go object name/package/position/type/signature metadata changed", label)
	}
	if (current.signature == nil) != (expected.signature == nil) {
		return fmt.Errorf("%s Go signature presence changed", label)
	}
	if current.signature != nil {
		before := expected.signature
		if current.signature.signature != before.signature || current.signature.scope != before.scope ||
			current.signature.recv != before.recv || current.signature.params != before.params || current.signature.results != before.results ||
			current.signature.typeParams != before.typeParams || current.signature.recvTypeParams != before.recvTypeParams ||
			!reflect.DeepEqual(current.signature.metadata, before.metadata) {
			return fmt.Errorf("%s Go signature/tuple/type-parameter identity or metadata changed", label)
		}
	}
	return nil
}

func t15CallCheckObjectFresh(fixture *t15CallFixture, current, fresh types.Object, label string) error {
	if current == nil || fresh == nil {
		if current != nil || fresh != nil {
			return fmt.Errorf("%s fresh Go object binding presence differs", label)
		}
		return nil
	}
	currentMetadata := t15CallCaptureObjectMetadata(fixture.pkg.Fset, current)
	freshMetadata := t15CallCaptureObjectMetadata(fixture.authority.source.fset, fresh)
	if !reflect.DeepEqual(currentMetadata, freshMetadata) {
		return fmt.Errorf("%s loaded Go object metadata differs from independent fresh authority", label)
	}
	if err := t15CallCheckScopeReferenceFresh(fixture, current.Parent(), fresh.Parent(), label+" parent scope"); err != nil {
		return err
	}
	currentFunction, currentOK := current.(*types.Func)
	freshFunction, freshOK := fresh.(*types.Func)
	if currentOK != freshOK {
		return fmt.Errorf("%s loaded/fresh function object kinds differ", label)
	}
	if currentOK {
		if err := t15CallCheckScopeReferenceFresh(fixture, currentFunction.Scope(), freshFunction.Scope(), label+" signature scope"); err != nil {
			return err
		}
	}
	return nil
}

func t15CallCaptureConstantMetadata(value constant.Value) t15CallConstantMetadata {
	if value == nil {
		return t15CallConstantMetadata{}
	}
	return t15CallConstantMetadata{kind: fmt.Sprintf("%T", value), text: value.ExactString()}
}

func t15CallCaptureTypeAndValueMode(value types.TypeAndValue) int64 {
	field := reflect.ValueOf(value).FieldByName("mode")
	if !field.IsValid() {
		return 0
	}
	switch field.Kind() {
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		return field.Int()
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64:
		return int64(field.Uint())
	default:
		return 0
	}
}

func t15CallCaptureTypeAndValueAuthority(value types.TypeAndValue) t15CallTypeAndValueAuthority {
	return t15CallTypeAndValueAuthority{
		value: value, typ: value.Type, metadata: t15CallCaptureTypeMetadata(value.Type),
		constant: t15CallCaptureConstantMetadata(value.Value), mode: t15CallCaptureTypeAndValueMode(value),
	}
}

func t15CallCheckTypeAndValueAuthority(fixture *t15CallFixture, value types.TypeAndValue, expected t15CallTypeAndValueAuthority, label string) error {
	if value.Type != expected.typ || t15CallCaptureTypeAndValueMode(value) != expected.mode ||
		t15CallCaptureConstantMetadata(value.Value) != expected.constant ||
		!reflect.DeepEqual(value.Value, expected.value.Value) ||
		!reflect.DeepEqual(t15CallCaptureTypeMetadata(value.Type), expected.metadata) {
		return fmt.Errorf("%s TypesInfo type/value/mode binding changed", label)
	}
	return nil
}

func t15CallCheckTypeAndValueFresh(fixture *t15CallFixture, current, fresh types.TypeAndValue, label string) error {
	currentMetadata := t15CallCaptureTypeAndValueAuthority(current)
	freshMetadata := t15CallCaptureTypeAndValueAuthority(fresh)
	if currentMetadata.metadata != freshMetadata.metadata || currentMetadata.constant != freshMetadata.constant ||
		currentMetadata.mode != freshMetadata.mode {
		return fmt.Errorf("%s TypesInfo type/value metadata differs from independent fresh authority", label)
	}
	return nil
}

func t15CallCaptureSelectionAuthority(fset *token.FileSet, selection *types.Selection) *t15CallSelectionAuthority {
	if selection == nil {
		return nil
	}
	authority := &t15CallSelectionAuthority{
		selection: selection, recv: selection.Recv(), object: selection.Obj(), typ: selection.Type(),
	}
	authority.metadata = t15CallSelectionMetadata{
		kind: selection.Kind(), recv: t15CallCaptureTypeMetadata(selection.Recv()),
		object: t15CallCaptureObjectMetadata(fset, selection.Obj()), typ: t15CallCaptureTypeMetadata(selection.Type()),
		index: append([]int(nil), selection.Index()...), indirect: selection.Indirect(),
	}
	return authority
}

func t15CallCheckSelectionAuthority(fixture *t15CallFixture, selection *types.Selection, expected *t15CallSelectionAuthority, label string) error {
	if selection == nil || expected == nil {
		if selection != nil || expected != nil {
			return fmt.Errorf("%s selection presence changed", label)
		}
		return nil
	}
	current := t15CallCaptureSelectionAuthority(fixture.pkg.Fset, selection)
	if selection != expected.selection || selection.Recv() != expected.recv || selection.Obj() != expected.object ||
		selection.Type() != expected.typ || !reflect.DeepEqual(current.metadata, expected.metadata) {
		return fmt.Errorf("%s selection identity/metadata changed", label)
	}
	return nil
}

func t15CallCheckSelectionFresh(fixture *t15CallFixture, current, fresh *types.Selection, label string) error {
	if current == nil || fresh == nil {
		if current != nil || fresh != nil {
			return fmt.Errorf("%s fresh selection presence differs", label)
		}
		return nil
	}
	currentMetadata := t15CallCaptureSelectionAuthority(fixture.pkg.Fset, current).metadata
	freshMetadata := t15CallCaptureSelectionAuthority(fixture.authority.source.fset, fresh).metadata
	if !reflect.DeepEqual(currentMetadata, freshMetadata) {
		return fmt.Errorf("%s selection metadata differs from independent fresh authority", label)
	}
	return nil
}

func t15CallCaptureInstanceAuthority(instance types.Instance) *t15CallInstanceAuthority {
	authority := &t15CallInstanceAuthority{instance: instance, typeArgs: instance.TypeArgs, typ: instance.Type}
	if instance.TypeArgs != nil {
		authority.metadata.typeArgs = make([]t15CallTypeMetadata, instance.TypeArgs.Len())
		for index := 0; index < instance.TypeArgs.Len(); index++ {
			authority.metadata.typeArgs[index] = t15CallCaptureTypeMetadata(instance.TypeArgs.At(index))
		}
	}
	authority.metadata.typ = t15CallCaptureTypeMetadata(instance.Type)
	return authority
}

func t15CallCheckInstanceAuthority(fixture *t15CallFixture, instance types.Instance, expected *t15CallInstanceAuthority, label string) error {
	current := t15CallCaptureInstanceAuthority(instance)
	if instance.TypeArgs != expected.typeArgs || instance.Type != expected.typ ||
		!reflect.DeepEqual(current.metadata, expected.metadata) {
		return fmt.Errorf("%s instance type-argument/type identity or metadata changed", label)
	}
	return nil
}

func t15CallCheckInstanceFresh(fixture *t15CallFixture, current, fresh types.Instance, label string) error {
	currentMetadata := t15CallCaptureInstanceAuthority(current).metadata
	freshMetadata := t15CallCaptureInstanceAuthority(fresh).metadata
	if !reflect.DeepEqual(currentMetadata, freshMetadata) {
		return fmt.Errorf("%s instance metadata differs from independent fresh authority", label)
	}
	return nil
}

func t15CallCaptureScopeMetadata(fset *token.FileSet, scope *types.Scope, memo map[*types.Scope]*t15CallScopeMetadata) *t15CallScopeMetadata {
	if scope == nil {
		return nil
	}
	if existing := memo[scope]; existing != nil {
		return existing
	}
	metadata := &t15CallScopeMetadata{names: scope.Names(), objects: make(map[string]t15CallObjectMetadata, len(scope.Names()))}
	memo[scope] = metadata
	if fset != nil {
		metadata.position = fset.PositionFor(scope.Pos(), false)
		metadata.end = fset.PositionFor(scope.End(), false)
	}
	for _, name := range scope.Names() {
		metadata.objects[name] = t15CallCaptureObjectMetadata(fset, scope.Lookup(name))
	}
	metadata.parent = t15CallCaptureScopeMetadata(fset, scope.Parent(), memo)
	return metadata
}

func t15CallCaptureScopeAuthority(fset *token.FileSet, scope *types.Scope, memo map[*types.Scope]*t15CallScopeAuthority) *t15CallScopeAuthority {
	if scope == nil {
		return nil
	}
	if existing := memo[scope]; existing != nil {
		return existing
	}
	authority := &t15CallScopeAuthority{
		scope: scope, parent: scope.Parent(), objects: make(map[string]types.Object, scope.Len()),
		metadata: *t15CallCaptureScopeMetadata(fset, scope, make(map[*types.Scope]*t15CallScopeMetadata)),
	}
	memo[scope] = authority
	for index := 0; index < scope.NumChildren(); index++ {
		authority.children = append(authority.children, scope.Child(index))
	}
	for _, name := range scope.Names() {
		authority.objects[name] = scope.Lookup(name)
	}
	return authority
}

func t15CallCheckScopeAuthority(fixture *t15CallFixture, scope *types.Scope, expected *t15CallScopeAuthority, label string) error {
	if scope == nil || expected == nil {
		if scope != nil || expected != nil {
			return fmt.Errorf("%s scope presence changed", label)
		}
		return nil
	}
	if scope != expected.scope || scope.Parent() != expected.parent || scope.NumChildren() != len(expected.children) ||
		len(scope.Names()) != len(expected.objects) {
		return fmt.Errorf("%s scope identity/parent/children/shape changed", label)
	}
	for index, child := range expected.children {
		if scope.Child(index) != child {
			return fmt.Errorf("%s scope child %d identity changed", label, index)
		}
	}
	for name, object := range expected.objects {
		found := false
		for _, currentName := range scope.Names() {
			if currentName == name {
				found = true
				break
			}
		}
		if !found || scope.Lookup(name) != object {
			return fmt.Errorf("%s scope object %q identity changed", label, name)
		}
	}
	currentMetadata := t15CallCaptureScopeMetadata(fixture.pkg.Fset, scope, make(map[*types.Scope]*t15CallScopeMetadata))
	if !reflect.DeepEqual(currentMetadata, &expected.metadata) {
		return fmt.Errorf("%s scope position/object metadata changed", label)
	}
	return nil
}

func t15CallCheckScopeFresh(fixture *t15CallFixture, current, fresh *types.Scope, label string) error {
	if current == nil || fresh == nil {
		if current != nil || fresh != nil {
			return fmt.Errorf("%s fresh scope presence differs", label)
		}
		return nil
	}
	currentMetadata := t15CallCaptureScopeMetadata(fixture.pkg.Fset, current, make(map[*types.Scope]*t15CallScopeMetadata))
	freshMetadata := t15CallCaptureScopeMetadata(fixture.authority.source.fset, fresh, make(map[*types.Scope]*t15CallScopeMetadata))
	if !reflect.DeepEqual(currentMetadata, freshMetadata) {
		return fmt.Errorf("%s scope metadata differs from independent fresh authority", label)
	}
	return nil
}

func t15CallCaptureInitializerAuthority(initializer *types.Initializer) *t15CallInitializerAuthority {
	if initializer == nil {
		return nil
	}
	return &t15CallInitializerAuthority{
		initializer: initializer, lhs: append([]*types.Var(nil), initializer.Lhs...), rhs: initializer.Rhs,
		metadata: initializer.String(),
	}
}

func t15CallCheckInitializerAuthority(initializer *types.Initializer, expected *t15CallInitializerAuthority, label string) error {
	if initializer == nil || expected == nil {
		if initializer != nil || expected != nil {
			return fmt.Errorf("%s initializer presence changed", label)
		}
		return nil
	}
	if initializer != expected.initializer || initializer.Rhs != expected.rhs || len(initializer.Lhs) != len(expected.lhs) ||
		initializer.String() != expected.metadata {
		return fmt.Errorf("%s initializer identity/content changed", label)
	}
	for index, variable := range expected.lhs {
		if initializer.Lhs[index] != variable {
			return fmt.Errorf("%s initializer LHS %d identity changed", label, index)
		}
	}
	return nil
}

func t15CallCheckFreshNodeScalarPositions(fixture *t15CallFixture, current, fresh ast.Node, label string) error {
	if current == nil || fresh == nil || reflect.TypeOf(current) != reflect.TypeOf(fresh) {
		return fmt.Errorf("%s current/fresh scalar node types differ", label)
	}
	currentValue := reflect.ValueOf(current)
	freshValue := reflect.ValueOf(fresh)
	if currentValue.Kind() != reflect.Ptr || freshValue.Kind() != reflect.Ptr ||
		currentValue.IsNil() || freshValue.IsNil() || currentValue.Elem().Kind() != reflect.Struct {
		return fmt.Errorf("%s current/fresh scalar nodes are not AST structs", label)
	}
	currentValue, freshValue = currentValue.Elem(), freshValue.Elem()
	positionType := reflect.TypeOf(token.Pos(0))
	for index := 0; index < currentValue.NumField(); index++ {
		field := currentValue.Type().Field(index)
		got, want := currentValue.Field(index), freshValue.Field(index)
		if !got.CanInterface() || !want.CanInterface() {
			return fmt.Errorf("%s scalar field %s is not inspectable", label, field.Name)
		}
		if field.Type == positionType {
			if err := t15CallCheckFreshPosition(fixture, fixture.pkg.Fset, got.Interface().(token.Pos),
				fixture.authority.source.fset, want.Interface().(token.Pos), label+" "+field.Name); err != nil {
				return err
			}
			continue
		}
		switch field.Type.Kind() {
		case reflect.Bool, reflect.String,
			reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64,
			reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64,
			reflect.Float32, reflect.Float64, reflect.Complex64, reflect.Complex128:
			if !reflect.DeepEqual(got.Interface(), want.Interface()) {
				return fmt.Errorf("%s scalar field %s differs from independent fresh authority", label, field.Name)
			}
		}
	}
	return nil
}

func t15CallCheckFreshDeclaration(fixture *t15CallFixture, name string) error {
	source := fixture.authority.source
	current := fixture.decls[name]
	fresh := source.declarations[name]
	if current == nil || fresh == nil {
		return fmt.Errorf("%s declaration is missing from current or fresh authority", name)
	}
	currentFormatted, err := t15CallFormatDeclaration(fixture.pkg.Fset, current)
	if err != nil {
		return fmt.Errorf("%s current declaration formatting: %w", name, err)
	}
	if currentFormatted != source.formatted[name] {
		return fmt.Errorf("%s declaration/body content differs from the independent pinned source", name)
	}
	currentNodes := t15CallCollectASTNodes(current)
	freshNodes := t15CallCollectASTNodes(fresh)
	if len(currentNodes) != len(freshNodes) {
		return fmt.Errorf("%s AST node count = %d, fresh = %d", name, len(currentNodes), len(freshNodes))
	}
	for index := range currentNodes {
		if reflect.TypeOf(currentNodes[index]) != reflect.TypeOf(freshNodes[index]) {
			return fmt.Errorf("%s AST node %d type = %T, fresh = %T", name, index, currentNodes[index], freshNodes[index])
		}
		label := fmt.Sprintf("%s AST node %d (%T)", name, index, currentNodes[index])
		if err := t15CallCheckFreshPosition(fixture, fixture.pkg.Fset, currentNodes[index].Pos(), source.fset, freshNodes[index].Pos(), label+" start"); err != nil {
			return err
		}
		if err := t15CallCheckFreshPosition(fixture, fixture.pkg.Fset, currentNodes[index].End(), source.fset, freshNodes[index].End(), label+" end"); err != nil {
			return err
		}
		if err := t15CallCheckFreshNodeScalarPositions(fixture, currentNodes[index], freshNodes[index], label); err != nil {
			return err
		}
	}
	return nil
}

func t15CallCheckFreshSourceAuthority(fixture *t15CallFixture) error {
	if fixture == nil || fixture.authority == nil || fixture.authority.source == nil {
		return errors.New("missing independent fresh source authority")
	}
	for _, name := range []string{t15CallRoot, t15CallCallee} {
		if err := t15CallCheckFreshDeclaration(fixture, name); err != nil {
			return err
		}
	}
	source := fixture.authority.source
	for _, item := range []struct {
		name     string
		current  t15CallSourceShape
		snapshot t15CallSourceShapeSnapshot
	}{
		{t15CallCallee, fixture.innerShape, source.innerSource},
		{t15CallRoot, fixture.outerShape, source.outerSource},
	} {
		parsed, err := t15CallParseSourceShape(fixture.decls[item.name], item.name)
		if err != nil {
			return fmt.Errorf("%s current source shape: %w", item.name, err)
		}
		current := item.current
		if current.returnStmt == nil || current.not == nil || (item.name == t15CallRoot && current.call == nil) {
			return fmt.Errorf("%s current source shape is incomplete", item.name)
		}
		positions := []struct {
			label string
			got   token.Pos
			want  token.Pos
		}{
			{item.name + " Return", current.returnStmt.Pos(), item.snapshot.returnStmtPos},
			{item.name + " NOT", current.not.Pos(), item.snapshot.notPos},
		}
		if current.call != nil {
			positions = append(positions, struct {
				label string
				got   token.Pos
				want  token.Pos
			}{item.name + " call-site", current.call.Lparen, item.snapshot.callLparen})
		}
		for _, position := range positions {
			if position.got != position.want {
				return fmt.Errorf("%s source position = %v, independent fresh position = %v", position.label, position.got, position.want)
			}
		}
		if current.returnStmt != parsed.returnStmt || current.not != parsed.not || current.call != parsed.call {
			return fmt.Errorf("%s source shape node identity differs from its current declaration", item.name)
		}
	}
	if fixture.innerShape != fixture.authority.innerShape || fixture.outerShape != fixture.authority.outerShape {
		return errors.New("source shape node identity differs from the original authority")
	}
	return nil
}

func t15CallCheckWholeFileAuthority(fixture *t15CallFixture) error {
	if fixture == nil || fixture.authority == nil || fixture.pkg == nil {
		return errors.New("missing whole-file authority")
	}
	authority := fixture.authority
	if len(authority.syntaxFiles) != len(authority.syntax) || len(fixture.pkg.Syntax) != len(authority.syntaxFiles) {
		return errors.New("whole-file authority/syntax file count changed")
	}
	for fileIndex, expected := range authority.syntaxFiles {
		current := fixture.pkg.Syntax[fileIndex]
		if current == nil || current != expected.file {
			return fmt.Errorf("whole-file %d identity changed", fileIndex)
		}
		currentNodes := t15CallCollectFileNodes(current)
		if len(currentNodes) != len(expected.nodes) || len(currentNodes) != len(expected.freshNodes) {
			return fmt.Errorf("whole-file %d current/authority/fresh node counts = %d/%d/%d", fileIndex, len(currentNodes), len(expected.nodes), len(expected.freshNodes))
		}
		for nodeIndex := range currentNodes {
			currentNode := currentNodes[nodeIndex]
			originalNode := expected.nodes[nodeIndex]
			freshNode := expected.freshNodes[nodeIndex]
			if currentNode != originalNode || reflect.TypeOf(currentNode) != reflect.TypeOf(originalNode) ||
				reflect.TypeOf(currentNode) != reflect.TypeOf(freshNode) {
				return fmt.Errorf("whole-file %d AST node %d (%T) identity/type changed", fileIndex, nodeIndex, currentNode)
			}
			label := fmt.Sprintf("whole-file %d AST node %d (%T)", fileIndex, nodeIndex, currentNode)
			if err := t15CallCheckFreshPosition(fixture, fixture.pkg.Fset, currentNode.Pos(), authority.source.fset, freshNode.Pos(), label+" start"); err != nil {
				return err
			}
			if err := t15CallCheckFreshPosition(fixture, fixture.pkg.Fset, currentNode.End(), authority.source.fset, freshNode.End(), label+" end"); err != nil {
				return err
			}
			if err := t15CallCheckFreshNodeScalarPositions(fixture, currentNode, freshNode, label); err != nil {
				return err
			}
			if identifier, ok := currentNode.(*ast.Ident); ok {
				object, ok := expected.identObjects[identifier]
				if !ok {
					return fmt.Errorf("%s identifier has no original syntactic-object snapshot", label)
				}
				if err := t15CallCheckASTObject(identifier.Obj, object, label); err != nil {
					return err
				}
			}
		}
		if err := t15CallCheckSliceIdentity(current.Decls, expected.decls, fmt.Sprintf("whole-file %d declarations", fileIndex)); err != nil {
			return err
		}
		if err := t15CallCheckSliceIdentity(current.Imports, expected.imports, fmt.Sprintf("whole-file %d imports", fileIndex)); err != nil {
			return err
		}
		if err := t15CallCheckSliceIdentity(current.Unresolved, expected.unresolved, fmt.Sprintf("whole-file %d unresolved identifiers", fileIndex)); err != nil {
			return err
		}
		if err := t15CallCheckSliceIdentity(current.Comments, expected.comments, fmt.Sprintf("whole-file %d comments", fileIndex)); err != nil {
			return err
		}
		if current.GoVersion != expected.goVersion {
			return fmt.Errorf("whole-file %d GoVersion scalar changed", fileIndex)
		}
		if current.Scope != expected.scope {
			return fmt.Errorf("whole-file %d file scope identity changed", fileIndex)
		}
		expectedRoot := t15CallFindASScope(expected.scopes, expected.scope)
		if expected.scope != nil && expectedRoot == nil {
			return fmt.Errorf("whole-file %d file scope has no authority snapshot", fileIndex)
		}
		if err := t15CallCheckASScopeGraph(current.Scope, expectedRoot, fmt.Sprintf("whole-file %d file scope graph", fileIndex), make(map[t15CallASScopePair]bool)); err != nil {
			return err
		}
		// Identifier objects can point to scopes which are not reachable from
		// File.Scope. Follow those references from the current identifiers too.
		for identifier, expectedObject := range expected.identObjects {
			if expectedObject == nil {
				continue
			}
			currentObject := identifier.Obj
			if currentObject == nil {
				return fmt.Errorf("whole-file %d identifier syntactic object disappeared", fileIndex)
			}
			if originalScope, ok := expectedObject.data.(*ast.Scope); ok {
				currentScope, ok := currentObject.Data.(*ast.Scope)
				if !ok {
					return fmt.Errorf("whole-file %d identifier Data scope reference changed", fileIndex)
				}
				if err := t15CallCheckASScopeGraph(currentScope, t15CallFindASScope(expected.scopes, originalScope), fmt.Sprintf("whole-file %d identifier Data scope", fileIndex), make(map[t15CallASScopePair]bool)); err != nil {
					return err
				}
			}
			if originalScope, ok := expectedObject.decl.(*ast.Scope); ok {
				currentScope, ok := currentObject.Decl.(*ast.Scope)
				if !ok {
					return fmt.Errorf("whole-file %d identifier Decl scope reference changed", fileIndex)
				}
				if err := t15CallCheckASScopeGraph(currentScope, t15CallFindASScope(expected.scopes, originalScope), fmt.Sprintf("whole-file %d identifier Decl scope", fileIndex), make(map[t15CallASScopePair]bool)); err != nil {
					return err
				}
			}
		}
		var formatted strings.Builder
		if err := format.Node(&formatted, fixture.pkg.Fset, current); err != nil {
			return fmt.Errorf("whole-file %d current formatting: %w", fileIndex, err)
		}
		if formatted.String() != expected.formatted {
			return fmt.Errorf("whole-file %d formatted content differs from independent fresh source", fileIndex)
		}
	}
	return nil
}

func t15CallCheckIdentifierBindings(fixture *t15CallFixture, expected t15CallSyntaxFileAuthority, fileIndex int) error {
	// Use the current file, not the authority's saved pointer, for map lookup.
	// The whole-file check has already established pointer identity.
	currentNodes := t15CallCollectFileNodes(fixture.pkg.Syntax[fileIndex])
	if len(currentNodes) != len(expected.freshNodes) {
		return errors.New("current/fresh identifier traversal length changed")
	}
	for index, node := range currentNodes {
		identifier, ok := node.(*ast.Ident)
		if !ok {
			continue
		}
		freshIdentifier, ok := expected.freshNodes[index].(*ast.Ident)
		if !ok {
			return fmt.Errorf("fresh node %d is not the corresponding identifier", index)
		}
		check := func(name string, currentMap, freshMap map[*ast.Ident]types.Object) error {
			currentObject, currentOK := currentMap[identifier]
			freshObject, freshOK := freshMap[freshIdentifier]
			if currentOK != freshOK || (currentObject == nil) != (freshObject == nil) {
				return fmt.Errorf("%s identifier %q Defs/Uses binding presence differs from fresh authority", name, identifier.Name)
			}
			if currentObject != nil {
				if err := t15CallCheckObjectFresh(fixture, currentObject, freshObject, name+" identifier "+identifier.Name); err != nil {
					return err
				}
			}
			return nil
		}
		if err := check("Defs", fixture.pkg.TypesInfo.Defs, fixture.authority.source.typesInfo.Defs); err != nil {
			return err
		}
		if err := check("Uses", fixture.pkg.TypesInfo.Uses, fixture.authority.source.typesInfo.Uses); err != nil {
			return err
		}
	}
	return nil
}

func t15CallFreshKey(fixture *t15CallFixture, key ast.Node) (ast.Node, error) {
	fresh, ok := fixture.authority.freshKeys[key]
	if !ok || fresh == nil {
		return nil, fmt.Errorf("TypesInfo key %T is outside the pinned whole-file authority", key)
	}
	return fresh, nil
}

func t15CallCheckTypeStateAuthority(fixture *t15CallFixture) error {
	authority := fixture.authority
	if authority == nil || authority.source == nil || fixture.pkg.TypesInfo == nil {
		return errors.New("missing Go type-state authority")
	}
	currentPackage := fixture.pkg.Types
	freshPackage := authority.source.typesPkg
	if currentPackage == nil || freshPackage == nil {
		return errors.New("loaded or independent fresh go/types package is missing")
	}
	if currentPackage.Name() != authority.typesPkgName || currentPackage.Path() != authority.typesPkgPath {
		return errors.New("loaded go/types package Name/Path changed from the original snapshot")
	}
	if currentPackage.Name() != freshPackage.Name() || currentPackage.Path() != freshPackage.Path() {
		return errors.New("loaded go/types package Name/Path differs from independent fresh authority")
	}
	if currentPackage.GoVersion() != freshPackage.GoVersion() || currentPackage.Complete() != freshPackage.Complete() {
		return errors.New("loaded go/types package GoVersion/Complete differs from independent fresh authority")
	}
	currentImports, freshImports := currentPackage.Imports(), freshPackage.Imports()
	if len(currentImports) != len(freshImports) {
		return fmt.Errorf("loaded/fresh go/types package import counts = %d/%d", len(currentImports), len(freshImports))
	}
	for index := range currentImports {
		currentImport, freshImport := currentImports[index], freshImports[index]
		if currentImport == nil || freshImport == nil {
			if currentImport != nil || freshImport != nil {
				return fmt.Errorf("loaded/fresh go/types package import %d presence differs", index)
			}
			continue
		}
		if currentImport.Path() != freshImport.Path() || currentImport.Name() != freshImport.Name() ||
			currentImport.GoVersion() != freshImport.GoVersion() || currentImport.Complete() != freshImport.Complete() {
			return fmt.Errorf("loaded/fresh go/types package import %d metadata differs", index)
		}
	}
	for object, expected := range authority.objects {
		if err := t15CallCheckObjectAuthority(fixture, object, expected, "pinned Go object"); err != nil {
			return err
		}
	}
	if err := t15CallCheckScopeAuthority(fixture, currentPackage.Scope(), authority.packageScope, "package scope"); err != nil {
		return err
	}
	if err := t15CallCheckScopeFresh(fixture, currentPackage.Scope(), freshPackage.Scope(), "package scope"); err != nil {
		return err
	}

	checkObjectMapFresh := func(name string, key ast.Node, current, expected types.Object) error {
		freshKey, err := t15CallFreshKey(fixture, key)
		if err != nil {
			return err
		}
		var freshObject types.Object
		var freshOK bool
		switch name {
		case "Defs":
			identifier, ok := freshKey.(*ast.Ident)
			if !ok {
				return fmt.Errorf("fresh Defs key has type %T", freshKey)
			}
			freshObject, freshOK = authority.source.typesInfo.Defs[identifier]
		case "Uses":
			identifier, ok := freshKey.(*ast.Ident)
			if !ok {
				return fmt.Errorf("fresh Uses key has type %T", freshKey)
			}
			freshObject, freshOK = authority.source.typesInfo.Uses[identifier]
		case "Implicits":
			freshObject, freshOK = authority.source.typesInfo.Implicits[freshKey]
		default:
			return fmt.Errorf("unknown object map %q", name)
		}
		if !freshOK || (current == nil) != (freshObject == nil) {
			return fmt.Errorf("%s key %T binding presence differs from fresh authority", name, key)
		}
		return t15CallCheckObjectFresh(fixture, current, freshObject, name+" original key")
	}
	if len(fixture.pkg.TypesInfo.Defs) != len(authority.defs) || len(fixture.pkg.TypesInfo.Uses) != len(authority.uses) ||
		len(fixture.pkg.TypesInfo.Implicits) != len(authority.implicits) {
		return errors.New("Defs/Uses/Implicits entry counts changed")
	}
	for identifier, expected := range authority.defs {
		current, ok := fixture.pkg.TypesInfo.Defs[identifier]
		if !ok || current != expected {
			return errors.New("Defs contains a replaced or foreign Go object")
		}
		if err := checkObjectMapFresh("Defs", identifier, current, expected); err != nil {
			return err
		}
	}
	for identifier, expected := range authority.uses {
		current, ok := fixture.pkg.TypesInfo.Uses[identifier]
		if !ok || current != expected {
			return errors.New("Uses contains a replaced or foreign Go object")
		}
		if err := checkObjectMapFresh("Uses", identifier, current, expected); err != nil {
			return err
		}
	}
	for node, expected := range authority.implicits {
		current, ok := fixture.pkg.TypesInfo.Implicits[node]
		if !ok || current != expected {
			return fmt.Errorf("Implicits key %T contains a replaced or foreign Go object", node)
		}
		if err := checkObjectMapFresh("Implicits", node, current, expected); err != nil {
			return err
		}
	}

	if len(fixture.pkg.TypesInfo.Types) != len(authority.typeValues) {
		return errors.New("Types entry count changed")
	}
	for expression, expected := range authority.typeValues {
		current, ok := fixture.pkg.TypesInfo.Types[expression]
		if !ok {
			return fmt.Errorf("Types key %T is missing", expression)
		}
		if err := t15CallCheckTypeAndValueAuthority(fixture, current, expected, "Types original key"); err != nil {
			return err
		}
		freshKey, err := t15CallFreshKey(fixture, expression)
		if err != nil {
			return err
		}
		freshExpression, ok := freshKey.(ast.Expr)
		if !ok {
			return fmt.Errorf("fresh Types key has type %T", freshKey)
		}
		freshValue, ok := authority.source.typesInfo.Types[freshExpression]
		if !ok {
			return fmt.Errorf("fresh Types key %T is missing", freshExpression)
		}
		if err := t15CallCheckTypeAndValueFresh(fixture, current, freshValue, "Types original key"); err != nil {
			return err
		}
	}

	if len(fixture.pkg.TypesInfo.Selections) != len(authority.selections) {
		return errors.New("Selections entry count changed")
	}
	for selector, expected := range authority.selections {
		current, ok := fixture.pkg.TypesInfo.Selections[selector]
		if !ok {
			return fmt.Errorf("Selections key %p is missing", selector)
		}
		if err := t15CallCheckSelectionAuthority(fixture, current, expected, "Selections original key"); err != nil {
			return err
		}
		freshKey, err := t15CallFreshKey(fixture, selector)
		if err != nil {
			return err
		}
		freshSelector, ok := freshKey.(*ast.SelectorExpr)
		if !ok {
			return fmt.Errorf("fresh Selections key has type %T", freshKey)
		}
		freshSelection, ok := authority.source.typesInfo.Selections[freshSelector]
		if !ok {
			return fmt.Errorf("fresh Selections key %p is missing", freshSelector)
		}
		if err := t15CallCheckSelectionFresh(fixture, current, freshSelection, "Selections original key"); err != nil {
			return err
		}
	}

	if len(fixture.pkg.TypesInfo.Scopes) != len(authority.scopes) {
		return errors.New("Scopes entry count changed")
	}
	for node, expected := range authority.scopes {
		current, ok := fixture.pkg.TypesInfo.Scopes[node]
		if !ok {
			return fmt.Errorf("Scopes key %T is missing", node)
		}
		if err := t15CallCheckScopeAuthority(fixture, current, expected, "Scopes original key"); err != nil {
			return err
		}
		freshKey, err := t15CallFreshKey(fixture, node)
		if err != nil {
			return err
		}
		freshScope, ok := authority.source.typesInfo.Scopes[freshKey]
		if !ok {
			return fmt.Errorf("fresh Scopes key %T is missing", freshKey)
		}
		if err := t15CallCheckScopeFresh(fixture, current, freshScope, "Scopes original key"); err != nil {
			return err
		}
	}

	if len(fixture.pkg.TypesInfo.Instances) != len(authority.instances) {
		return errors.New("Instances entry count changed")
	}
	for identifier, expected := range authority.instances {
		current, ok := fixture.pkg.TypesInfo.Instances[identifier]
		if !ok {
			return fmt.Errorf("Instances key %p is missing", identifier)
		}
		if err := t15CallCheckInstanceAuthority(fixture, current, expected, "Instances original key"); err != nil {
			return err
		}
		freshKey, err := t15CallFreshKey(fixture, identifier)
		if err != nil {
			return err
		}
		freshIdentifier, ok := freshKey.(*ast.Ident)
		if !ok {
			return fmt.Errorf("fresh Instances key has type %T", freshKey)
		}
		freshInstance, ok := authority.source.typesInfo.Instances[freshIdentifier]
		if !ok {
			return fmt.Errorf("fresh Instances key %p is missing", freshIdentifier)
		}
		if err := t15CallCheckInstanceFresh(fixture, current, freshInstance, "Instances original key"); err != nil {
			return err
		}
	}

	if len(fixture.pkg.TypesInfo.FileVersions) != len(authority.fileVersions) {
		return errors.New("FileVersions entry count changed")
	}
	for file, expected := range authority.fileVersions {
		current, ok := fixture.pkg.TypesInfo.FileVersions[file]
		if !ok || current != expected {
			return fmt.Errorf("FileVersions key %p changed", file)
		}
		freshKey, err := t15CallFreshKey(fixture, file)
		if err != nil {
			return err
		}
		freshFile, ok := freshKey.(*ast.File)
		if !ok {
			return fmt.Errorf("fresh FileVersions key has type %T", freshKey)
		}
		if freshVersion, ok := authority.source.typesInfo.FileVersions[freshFile]; !ok || freshVersion != current {
			return fmt.Errorf("FileVersions key %p current=%q original=%q fresh=%q present=%v", file, current, expected, freshVersion, ok)
		}
	}

	if len(fixture.pkg.TypesInfo.InitOrder) != len(authority.initOrder) ||
		len(authority.source.typesInfo.InitOrder) != len(authority.initOrder) {
		return errors.New("InitOrder length changed")
	}
	for index, expected := range authority.initOrder {
		current := fixture.pkg.TypesInfo.InitOrder[index]
		if err := t15CallCheckInitializerAuthority(current, expected, "InitOrder original entry"); err != nil {
			return err
		}
		fresh := authority.source.typesInfo.InitOrder[index]
		if fresh == nil || current == nil || current.String() != fresh.String() || len(current.Lhs) != len(fresh.Lhs) {
			return fmt.Errorf("InitOrder entry %d differs from fresh authority", index)
		}
		for variableIndex := range current.Lhs {
			if err := t15CallCheckObjectFresh(fixture, current.Lhs[variableIndex], fresh.Lhs[variableIndex], "InitOrder LHS"); err != nil {
				return err
			}
		}
	}
	return nil
}

func t15CallCheckFixtureAuthority(fixture *t15CallFixture) error {
	if fixture == nil || fixture.authority == nil {
		return errors.New("missing immutable call fixture authority")
	}
	authority := fixture.authority
	switch {
	case fixture.pkg != authority.pkg:
		return errors.New("current packages.Package is not the original loaded package")
	case fixture.program != authority.program:
		return errors.New("current SSA program is not the original program")
	case fixture.ssaPkg != authority.ssaPkg:
		return errors.New("current SSA package is not the original package")
	case fixture.pkg.Types != authority.typesPkg:
		return errors.New("current go/types package is not the original package")
	case fixture.pkg.TypesInfo != authority.typesInfo:
		return errors.New("current types.Info is not the original type information")
	case fixture.pkg.Types.Scope() != authority.scope:
		return errors.New("current package scope is not the original scope")
	case fixture.pkg.Fset != authority.fset || fixture.program.Fset != authority.fset:
		return errors.New("current FileSet is not the original FileSet")
	case fixture.ssaPkg.Prog != authority.program || fixture.ssaPkg.Pkg != authority.typesPkg:
		return errors.New("SSA package ownership does not match the original graph")
	case fixture.innerIR != authority.innerIR:
		return errors.New("extracted Inner IR is not the original extraction")
	case fixture.innerShape != authority.innerShape || fixture.outerShape != authority.outerShape:
		return errors.New("source shapes do not belong to the original declarations")
	case len(fixture.pkg.Syntax) != len(authority.syntax):
		return errors.New("package syntax count differs from the original package")
	}
	for index, file := range authority.syntax {
		if fixture.pkg.Syntax[index] != file {
			return fmt.Errorf("package syntax file %d is not the original AST", index)
		}
	}
	if len(fixture.decls) != len(authority.functions) {
		return errors.New("declaration count differs from the original authority")
	}
	for name, expected := range authority.functions {
		function := fixture.ssaPkg.Func(name)
		current := map[string]*ssa.Function{t15CallRoot: fixture.outer, t15CallCallee: fixture.inner}[name]
		if fixture.decls[name] != expected.declaration || function != expected.function ||
			current != expected.function {
			return fmt.Errorf("%s declaration/SSA function is not the original identity", name)
		}
		if function.Prog != authority.program || function.Pkg != authority.ssaPkg ||
			function.Object() != expected.object || function.Signature != expected.signature ||
			function.Syntax() != expected.declaration {
			return fmt.Errorf("%s SSA function ownership/object/signature/AST identity changed", name)
		}
		object, ok := function.Object().(*types.Func)
		if !ok || object.Pkg() != authority.typesPkg || object.Type() != expected.signature {
			return fmt.Errorf("%s Go object package/signature does not match the original authority", name)
		}
		if len(function.Params) != 1 || function.Params[0] != expected.ssaParameter ||
			function.Params[0].Object() != expected.parameter {
			return fmt.Errorf("%s SSA parameter identity changed", name)
		}
		if expected.signature.Params().Len() != 1 || expected.signature.Results().Len() != 1 {
			return fmt.Errorf("%s original signature arity changed", name)
		}
		parameter := function.Signature.Params().At(0)
		result := function.Signature.Results().At(0)
		if parameter != expected.parameter || result != expected.result ||
			parameter.Pkg() != authority.typesPkg || result.Pkg() != authority.typesPkg ||
			object.Type().(*types.Signature).Params().At(0) != expected.parameter ||
			object.Type().(*types.Signature).Results().At(0) != expected.result {
			return fmt.Errorf("%s parameter/result objects or packages changed", name)
		}
	}
	if len(fixture.pkg.TypesInfo.Defs) != len(authority.defs) ||
		len(fixture.pkg.TypesInfo.Uses) != len(authority.uses) {
		return errors.New("Defs/Uses entry counts differ from the original authority")
	}
	for identifier, expected := range authority.defs {
		if object, ok := fixture.pkg.TypesInfo.Defs[identifier]; !ok || object != expected {
			return errors.New("Defs contains a replaced or foreign Go object")
		}
	}
	for identifier, expected := range authority.uses {
		if object, ok := fixture.pkg.TypesInfo.Uses[identifier]; !ok || object != expected {
			return errors.New("Uses contains a replaced or foreign Go object")
		}
	}
	if len(fixture.pkg.Types.Scope().Names()) != len(authority.scopeObjects) {
		return errors.New("package scope size differs from the original authority")
	}
	for name, expected := range authority.scopeObjects {
		if object := fixture.pkg.Types.Scope().Lookup(name); object != expected {
			return fmt.Errorf("package scope object %q is not the original Go object", name)
		}
	}
	if len(fixture.ssaPkg.Members) != len(authority.members) {
		return errors.New("SSA package member count differs from the original authority")
	}
	for name, expected := range authority.members {
		if member := fixture.ssaPkg.Members[name]; member != expected {
			return fmt.Errorf("SSA package member %q is not the original member", name)
		}
	}
	if err := t15CallCheckFreshSourceAuthority(fixture); err != nil {
		return fmt.Errorf("independent source authority: %w", err)
	}
	return nil
}

func t15CallValidate(fixture *t15CallFixture) error {
	// Position lookups below may refresh a legitimate derived cache. Check for
	// a foreign cache before any such lookup can overwrite the evidence.
	if fixture != nil && fixture.pkg != nil && fixture.pkg.Fset != nil {
		if err := t15CallCheckFileSetCache(fixture.pkg.Fset); err != nil {
			return fmt.Errorf("token.FileSet authority: %w", err)
		}
	}
	// Record deep mismatches before semantic checks can refresh derived state.
	// A later semantic error may provide the established, more specific
	// diagnostic; otherwise the recorded authority error is returned below.
	var deferredAuthorityErr error
	if err := t15CallCheckTypesState(fixture); err != nil {
		deferredAuthorityErr = fmt.Errorf("immutable package/object authority: deep go/types graph: %w", err)
	}
	if err := t15CallCheckPackageState(fixture); err != nil && deferredAuthorityErr == nil {
		deferredAuthorityErr = fmt.Errorf("immutable package/object authority: complete package graph: %w", err)
	}
	if err := t15CallCheckSSAState(fixture); err != nil && deferredAuthorityErr == nil {
		deferredAuthorityErr = fmt.Errorf("immutable SSA authority: %w", err)
	}
	if err := t15CallCheckMetadata(fixture, callproof.Metadata()); err != nil {
		return err
	}
	if err := t15CallCheckSourcePath(fixture, fixture.sourcePath); err != nil {
		return err
	}
	if err := t15CallCheckSSA(fixture); err != nil {
		return err
	}
	if err := t15CallCheckFixtureAuthority(fixture); err != nil {
		return fmt.Errorf("immutable package/object authority: %w", err)
	}
	if err := t15CallCheckWholeFileAuthority(fixture); err != nil {
		return fmt.Errorf("whole-file authority: %w", err)
	}
	for fileIndex, expected := range fixture.authority.syntaxFiles {
		if err := t15CallCheckIdentifierBindings(fixture, expected, fileIndex); err != nil {
			return fmt.Errorf("current identifier/type bindings: %w", err)
		}
	}
	if err := t15CallCheckTypeStateAuthority(fixture); err != nil {
		return fmt.Errorf("mutable Go type-state authority: %w", err)
	}
	if err := t15CallCheckInnerIR(fixture); err != nil {
		return err
	}
	if err := t15CallCheckShapes(fixture); err != nil {
		return err
	}
	raw, err := t15CallRawEdges(fixture)
	if err != nil {
		return fmt.Errorf("raw SSA reachable-call scan: %w", err)
	}
	staticEdges, err := t15CallStaticEdges(fixture)
	if err != nil {
		return fmt.Errorf("independent static call graph: %w", err)
	}
	fixture.rawEdges, fixture.staticEdges = raw, staticEdges
	if err := t15CallCheckEdgeSets(fixture, raw, staticEdges); err != nil {
		return err
	}
	if deferredAuthorityErr != nil {
		return deferredAuthorityErr
	}
	// Recheck after the semantic oracles as well. This covers any state they
	// legitimately refresh while preserving the early mismatch evidence above.
	if err := t15CallCheckTypesState(fixture); err != nil {
		return fmt.Errorf("immutable package/object authority: deep go/types graph: %w", err)
	}
	if err := t15CallCheckPackageState(fixture); err != nil {
		return fmt.Errorf("immutable package/object authority: complete package graph: %w", err)
	}
	if err := t15CallCheckSSAState(fixture); err != nil {
		return fmt.Errorf("immutable SSA authority: %w", err)
	}
	return nil
}

func TestCallChainRejectsCoordinatedInPlaceCallsiteTampering(t *testing.T) {
	base := newT15CallFixture(t)
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact-source validation: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("exact-clone validation: %v", err)
	}

	t.Run("AST and SSA position", func(t *testing.T) {
		fixture := t15CallCloneFixture(base)
		astCall := fixture.outerShape.call
		ssaCall := fixture.outer.Blocks[0].Instrs[1].(*ssa.Call)
		oldAST, oldSSA := astCall.Lparen, ssaCall.Common().Pos()
		if oldAST != oldSSA {
			t.Fatalf("initial callsite positions differ: AST=%v SSA=%v", oldAST, oldSSA)
		}
		astCall.Lparen = oldAST + 1
		t15CallSetPrivateField(ssaCall.Common(), "pos", oldSSA+1)
		defer func() {
			astCall.Lparen = oldAST
			t15CallSetPrivateField(ssaCall.Common(), "pos", oldSSA)
		}()

		raw, err := t15CallRawEdges(fixture)
		if err != nil {
			t.Fatalf("raw scan after coordinated mutation: %v", err)
		}
		staticEdges, err := t15CallStaticEdges(fixture)
		if err != nil {
			t.Fatalf("static scan after coordinated mutation: %v", err)
		}
		if len(raw) != 1 || len(staticEdges) != 1 || raw[0].Site != staticEdges[0].Site ||
			!strings.HasSuffix(raw[0].Site, ":5:44") {
			t.Fatalf("coordinated mutation did not reach both scans: raw=%+v static=%+v", raw, staticEdges)
		}
		if err := t15CallValidate(fixture); err == nil {
			t.Fatalf("BYPASS: full validator accepted in-place AST/SSA callsite tampering %v -> %v", oldAST, astCall.Lparen)
		} else {
			t.Logf("full validator rejected coordinated callsite mutation: %v", err)
		}
	})

	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact-source validation after restoration: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("exact-clone validation after restoration: %v", err)
	}
}

func TestCallChainRejectsInPlaceBodyAuthorityTampering(t *testing.T) {
	base := newT15CallFixture(t)
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact-source validation: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("exact-clone validation: %v", err)
	}

	t.Run("body statement and SSA position", func(t *testing.T) {
		fixture := t15CallCloneFixture(base)
		astNot := fixture.outerShape.not
		ssaNot := fixture.outer.Blocks[0].Instrs[0].(*ssa.UnOp)
		oldAST, oldSSA := astNot.OpPos, ssaNot.Pos()
		if oldAST != oldSSA {
			t.Fatalf("initial body positions differ: AST=%v SSA=%v", oldAST, oldSSA)
		}
		astNot.OpPos = oldAST + 1
		t15CallSetPrivateField(ssaNot, "pos", oldSSA+1)
		defer func() {
			astNot.OpPos = oldAST
			t15CallSetPrivateField(ssaNot, "pos", oldSSA)
		}()
		if astNot.Pos() != oldAST+1 || ssaNot.Pos() != oldSSA+1 {
			t.Fatalf("body mutation did not reach AST and SSA: AST=%v SSA=%v", astNot.Pos(), ssaNot.Pos())
		}
		if err := t15CallValidate(fixture); err == nil {
			t.Fatalf("BYPASS: full validator accepted coordinated body statement tampering %v -> %v", oldAST, astNot.OpPos)
		} else {
			t.Logf("full validator rejected coordinated body mutation: %v", err)
		}
	})

	t.Run("body identifier content", func(t *testing.T) {
		fixture := t15CallCloneFixture(base)
		identifier := fixture.outerShape.call.Fun.(*ast.Ident)
		oldName := identifier.Name
		identifier.Name = "NotInner"
		defer func() { identifier.Name = oldName }()
		if err := t15CallValidate(fixture); err == nil {
			t.Fatalf("BYPASS: full validator accepted in-place body identifier content tampering %q -> %q", oldName, identifier.Name)
		} else {
			t.Logf("full validator rejected body identifier content mutation: %v", err)
		}
	})

	t.Run("body statement node replacement", func(t *testing.T) {
		fixture := t15CallCloneFixture(base)
		returnStmt := fixture.outerShape.returnStmt
		original := returnStmt.Results[0].(*ast.CallExpr)
		replacement := *original
		returnStmt.Results[0] = &replacement
		defer func() { returnStmt.Results[0] = original }()
		if err := t15CallValidate(fixture); err == nil {
			t.Fatal("BYPASS: full validator accepted in-place replacement of a return-statement call node")
		} else {
			t.Logf("full validator rejected body statement node replacement: %v", err)
		}
	})

	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact-source validation after restoration: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("exact-clone validation after restoration: %v", err)
	}
}

func TestCallChainProductionIntegration(t *testing.T) {
	fixture := newT15CallFixture(t)
	if err := callproof.CheckCallChainProof(); err != nil {
		t.Fatalf("model-only CheckCallChainProof() error = %v", err)
	}
	if len(fixture.rawEdges) != 1 || len(fixture.staticEdges) != 1 {
		t.Fatalf("reachable edge counts raw/static = %d/%d", len(fixture.rawEdges), len(fixture.staticEdges))
	}
	if !strings.HasSuffix(fixture.rawEdges[0].Site, t15CallExpectedSiteSuffix) {
		t.Fatalf("callsite = %q, want suffix %q", fixture.rawEdges[0].Site, t15CallExpectedSiteSuffix)
	}
	t.Logf("source SHA-256: %s", t15CallSourceSHA256)
	t.Logf("classification: %s", t15CallClassification)
	t.Logf("raw SSA and independent static call graph agree on one Outer->Inner edge at %s", fixture.rawEdges[0].Site)
}

func t15CallPrivateFieldValue(target any, name string) reflect.Value {
	field := reflect.ValueOf(target).Elem().FieldByName(name)
	if !field.IsValid() || !field.CanAddr() {
		panic(fmt.Sprintf("private field %s is unavailable on %T", name, target))
	}
	return reflect.NewAt(field.Type(), unsafe.Pointer(field.UnsafeAddr())).Elem()
}

func t15CallSetPrivateField(target any, name string, value any) {
	t15CallPrivateFieldValue(target, name).Set(reflect.ValueOf(value))
}

func t15CallCloneFixture(fixture *t15CallFixture) *t15CallFixture {
	clone := *fixture
	clone.decls = make(map[string]*ast.FuncDecl, len(fixture.decls))
	for name, declaration := range fixture.decls {
		// Keep unchanged declarations identical to function.Syntax(). Mutating
		// cases clone the declaration (and any shared type) before replacing it.
		clone.decls[name] = declaration
	}
	clone.rawEdges = append([]callproof.CallEdge(nil), fixture.rawEdges...)
	clone.staticEdges = append([]callproof.CallEdge(nil), fixture.staticEdges...)
	return &clone
}

func TestCallChainRejectsWholeFileAndMutableTypeAuthority(t *testing.T) {
	base := newT15CallFixture(t)
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact base positive: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("exact clone positive: %v", err)
	}

	tests := []struct {
		name   string
		mutate func(*t15CallFixture) func()
	}{
		{"loaded types package SetName", func(fixture *t15CallFixture) func() {
			original := fixture.pkg.Types.Name()
			fixture.pkg.Types.SetName("foreign")
			return func() { fixture.pkg.Types.SetName(original) }
		}},
		{"package file declaration replacement", func(fixture *t15CallFixture) func() {
			file := fixture.pkg.Syntax[0]
			index := -1
			for i, declaration := range file.Decls {
				if function, ok := declaration.(*ast.FuncDecl); ok && function.Name.Name == t15CallCallee {
					index = i
					break
				}
			}
			if index < 0 {
				t.Fatal("Inner declaration not found")
			}
			original := file.Decls[index].(*ast.FuncDecl)
			replacement := *original
			replacement.Name = ast.NewIdent("Tampered")
			file.Decls[index] = &replacement
			return func() { file.Decls[index] = original }
		}},
		{"exact copy call target", func(fixture *t15CallFixture) func() {
			call := fixture.outerShape.call
			original := call.Fun.(*ast.Ident)
			replacement := *original
			call.Fun = &replacement
			return func() { call.Fun = original }
		}},
		{"foreign object on exact copy call target", func(fixture *t15CallFixture) func() {
			call := fixture.outerShape.call
			original := call.Fun.(*ast.Ident)
			replacement := *original
			replacement.Obj = ast.NewObj(ast.Fun, "foreign")
			call.Fun = &replacement
			return func() { call.Fun = original }
		}},
		{"in-place package clause rename", func(fixture *t15CallFixture) func() {
			file := fixture.pkg.Syntax[0]
			original := file.Name.Name
			file.Name.Name = "foreign"
			return func() { file.Name.Name = original }
		}},
		{"exact copy package clause", func(fixture *t15CallFixture) func() {
			file := fixture.pkg.Syntax[0]
			original := file.Name
			replacement := *original
			file.Name = &replacement
			return func() { file.Name = original }
		}},
		{"replacement file scope", func(fixture *t15CallFixture) func() {
			file := fixture.pkg.Syntax[0]
			original := file.Scope
			if original == nil {
				t.Fatal("expected parser file scope")
			}
			replacement := *original
			file.Scope = &replacement
			return func() { file.Scope = original }
		}},
		{"exact copy non-shape child", func(fixture *t15CallFixture) func() {
			declaration := fixture.decls[t15CallCallee]
			original := declaration.Type.Results
			replacement := *original
			declaration.Type.Results = &replacement
			return func() { declaration.Type.Results = original }
		}},
		{"in-place foreign syntactic object", func(fixture *t15CallFixture) func() {
			identifier := fixture.outerShape.call.Fun.(*ast.Ident)
			original := identifier.Obj
			identifier.Obj = ast.NewObj(ast.Fun, "foreign")
			return func() { identifier.Obj = original }
		}},
		{"in-place Go object name", func(fixture *t15CallFixture) func() {
			parameter := fixture.authority.functions[t15CallCallee].parameter
			original := parameter.Name()
			t15CallSetPrivateField(parameter, "name", "foreign")
			return func() { t15CallSetPrivateField(parameter, "name", original) }
		}},
		{"in-place Go function object name", func(fixture *t15CallFixture) func() {
			object := fixture.authority.functions[t15CallCallee].object
			original := object.Name()
			t15CallSetPrivateField(object, "name", "foreign")
			return func() { t15CallSetPrivateField(object, "name", original) }
		}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fixture := t15CallCloneFixture(base)
			restore := test.mutate(fixture)
			defer restore()
			if err := t15CallValidate(fixture); err == nil {
				t.Fatal("full validator accepted an authority mutation")
			} else {
				t.Logf("rejected: %v", err)
			}
		})
	}
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("base positive after restored mutations: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("clone positive after restored mutations: %v", err)
	}
}

func TestCallChainRejectsDeepMutableGoTypesMetadata(t *testing.T) {
	base := newT15CallFixture(t)
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("base deep-authority positive: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("clone deep-authority positive: %v", err)
	}

	tests := []struct {
		name   string
		mutate func(*testing.T, *t15CallFixture) func()
	}{
		{"package imports", func(t *testing.T, fixture *t15CallFixture) func() {
			pkg := fixture.pkg.Types
			original := pkg.Imports()
			mutated := append([]*types.Package(nil), original...)
			mutated = append(mutated, types.NewPackage("example.com/foreign", "foreign"))
			pkg.SetImports(mutated)
			if len(pkg.Imports()) != len(original)+1 || pkg.Imports()[len(original)] == nil {
				t.Fatal("package import mutation was not installed")
			}
			return func() { pkg.SetImports(original) }
		}},
		{"package GoVersion", func(t *testing.T, fixture *t15CallFixture) func() {
			pkg := fixture.pkg.Types
			original := pkg.GoVersion()
			t15CallSetPrivateField(pkg, "goVersion", "go1.99")
			if pkg.GoVersion() == original {
				t.Fatal("package GoVersion mutation was not installed")
			}
			return func() { t15CallSetPrivateField(pkg, "goVersion", original) }
		}},
		{"package completeness", func(t *testing.T, fixture *t15CallFixture) func() {
			pkg := fixture.pkg.Types
			original := pkg.Complete()
			t15CallSetPrivateField(pkg, "complete", !original)
			if pkg.Complete() == original {
				t.Fatal("package Complete mutation was not installed")
			}
			return func() { t15CallSetPrivateField(pkg, "complete", original) }
		}},
		{"coordinated package name path and scope", func(t *testing.T, fixture *t15CallFixture) func() {
			pkg := fixture.pkg.Types
			originalName, originalPath, originalScope := pkg.Name(), pkg.Path(), pkg.Scope()
			foreign := types.NewPackage("example.com/foreign", "foreign")
			pkg.SetName(foreign.Name())
			t15CallSetPrivateField(pkg, "path", foreign.Path())
			t15CallSetPrivateField(pkg, "scope", foreign.Scope())
			if pkg.Name() == originalName || pkg.Path() == originalPath || pkg.Scope() == originalScope {
				t.Fatal("coordinated package identity mutation was not installed")
			}
			return func() {
				pkg.SetName(originalName)
				t15CallSetPrivateField(pkg, "path", originalPath)
				t15CallSetPrivateField(pkg, "scope", originalScope)
			}
		}},
		{"function object parent scope", func(t *testing.T, fixture *t15CallFixture) func() {
			function := fixture.authority.functions[t15CallCallee].object
			original := function.Parent()
			foreign := types.NewScope(types.Universe, token.NoPos, token.NoPos, "foreign parent")
			t15CallSetPrivateField(function, "parent", foreign)
			if function.Parent() != foreign || function.Parent() == original {
				t.Fatal("function parent scope mutation was not installed")
			}
			return func() { t15CallSetPrivateField(function, "parent", original) }
		}},
		{"signature private scope", func(t *testing.T, fixture *t15CallFixture) func() {
			function := fixture.authority.functions[t15CallCallee].object
			signature := function.Type().(*types.Signature)
			original := t15CallPrivateFieldValue(signature, "scope").Interface().(*types.Scope)
			foreign := types.NewScope(types.Universe, token.NoPos, token.NoPos, "foreign signature")
			t15CallSetPrivateField(signature, "scope", foreign)
			if t15CallPrivateFieldValue(signature, "scope").Interface().(*types.Scope) != foreign || function.Scope() != foreign {
				t.Fatal("signature scope mutation was not installed")
			}
			return func() { t15CallSetPrivateField(signature, "scope", original) }
		}},
		{"TypesInfo object identity", func(t *testing.T, fixture *t15CallFixture) func() {
			identifier := fixture.decls[t15CallRoot].Type.Params.List[0].Names[0]
			original := fixture.pkg.TypesInfo.Defs[identifier]
			replacement := types.NewVar(original.Pos(), original.Pkg(), original.Name(), original.Type())
			fixture.pkg.TypesInfo.Defs[identifier] = replacement
			if fixture.pkg.TypesInfo.Defs[identifier] != replacement || fixture.pkg.TypesInfo.Defs[identifier] == original {
				t.Fatal("TypesInfo object identity mutation was not installed")
			}
			return func() { fixture.pkg.TypesInfo.Defs[identifier] = original }
		}},
		{"used universe bool basic info", func(t *testing.T, fixture *t15CallFixture) func() {
			basic := types.Typ[types.Bool]
			original := basic.Info()
			t15CallSetPrivateField(basic, "info", original&^types.IsBoolean)
			if basic.Info() == original {
				t.Fatal("used bool Basic.Info mutation was not installed")
			}
			return func() { t15CallSetPrivateField(basic, "info", original) }
		}},
		{"coordinated basic kind info and name", func(t *testing.T, fixture *t15CallFixture) func() {
			basic := types.Typ[types.Bool]
			originalKind, originalInfo, originalName := basic.Kind(), basic.Info(), basic.Name()
			t15CallSetPrivateField(basic, "kind", types.String)
			t15CallSetPrivateField(basic, "info", types.IsString)
			t15CallSetPrivateField(basic, "name", "foreign")
			if basic.Kind() == originalKind || basic.Info() == originalInfo || basic.Name() == originalName {
				t.Fatal("coordinated Basic metadata mutation was not installed")
			}
			return func() {
				t15CallSetPrivateField(basic, "kind", originalKind)
				t15CallSetPrivateField(basic, "info", originalInfo)
				t15CallSetPrivateField(basic, "name", originalName)
			}
		}},
		{"universe true constant value", func(t *testing.T, fixture *t15CallFixture) func() {
			constantObject := types.Universe.Lookup("true").(*types.Const)
			original := constantObject.Val()
			t15CallSetPrivateField(constantObject, "val", constant.MakeBool(false))
			if constantObject.Val().ExactString() == original.ExactString() {
				t.Fatal("universe true Const.Val mutation was not installed")
			}
			return func() { t15CallSetPrivateField(constantObject, "val", original) }
		}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fixture := t15CallCloneFixture(base)
			restore := test.mutate(t, fixture)
			defer restore()
			if err := t15CallValidate(fixture); err == nil {
				t.Fatal("full validator accepted a deep go/types authority mutation")
			} else {
				t.Logf("rejected: %v", err)
			}
		})
	}
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("base deep-authority positive after restored mutations: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("clone deep-authority positive after restored mutations: %v", err)
	}
}

// t15CallMutableExternalError deliberately lives outside go/types and
// go/constant. The deep encoder must inspect its payload rather than treating
// it as an opaque external pointer.
type t15CallMutableExternalError struct {
	Message string
}

func (err *t15CallMutableExternalError) Error() string { return err.Message }

// t15CallCheckPreparedPackageMutation creates a fresh immutable authority for
// a prepared graph, proves the exact prepared graph is accepted, and then
// requires an installed nested mutation to be rejected. It is used for cases
// where the original fixture does not have a non-nil metadata value to mutate.
func t15CallCheckPreparedPackageMutation(t *testing.T, base *t15CallFixture,
	prepare func(*t15CallFixture) func(), mutate func(*t15CallFixture) (func(), bool)) {
	t.Helper()
	fixture := t15CallCloneFixture(base)
	restorePrepared := prepare(fixture)
	if restorePrepared == nil {
		t.Fatal("prepared mutation did not provide a restore function")
	}
	defer restorePrepared()
	authority, err := t15CallCaptureFixtureAuthority(fixture)
	if err != nil {
		t.Fatalf("capture prepared authority: %v", err)
	}
	fixture.authority = authority
	if err := t15CallValidate(fixture); err != nil {
		t.Fatalf("exact prepared positive: %v", err)
	}
	restoreMutation, installed := mutate(fixture)
	if restoreMutation != nil {
		defer restoreMutation()
	}
	if !installed {
		t.Fatal("nested mutation was not installed")
	}
	if err := t15CallValidate(fixture); err == nil {
		t.Fatal("full validator accepted an installed nested package mutation")
	} else {
		t.Logf("rejected: %v", err)
	}
}

func TestCallChainRejectsEveryPackagesPackageMetadataField(t *testing.T) {
	base := newT15CallFixture(t)
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact base positive: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("exact clone positive: %v", err)
	}

	setString := func(value reflect.Value) { value.SetString("foreign") }
	setStrings := func(value reflect.Value) { value.Set(reflect.ValueOf([]string{"foreign"})) }
	tests := []struct {
		name   string
		field  string
		mutate func(reflect.Value)
	}{
		{"ID", "ID", setString},
		{"Name", "Name", setString},
		{"PkgPath", "PkgPath", setString},
		{"Dir", "Dir", setString},
		{"Errors", "Errors", func(value reflect.Value) {
			value.Set(reflect.ValueOf([]packages.Error{{Msg: "foreign", Kind: packages.ParseError}}))
		}},
		{"TypeErrors", "TypeErrors", func(value reflect.Value) {
			value.Set(reflect.ValueOf([]types.Error{{Msg: "foreign"}}))
		}},
		{"GoFiles", "GoFiles", setStrings},
		{"CompiledGoFiles", "CompiledGoFiles", setStrings},
		{"OtherFiles", "OtherFiles", setStrings},
		{"EmbedFiles", "EmbedFiles", setStrings},
		{"EmbedPatterns", "EmbedPatterns", setStrings},
		{"IgnoredFiles", "IgnoredFiles", setStrings},
		{"ExportFile", "ExportFile", setString},
		{"Target", "Target", setString},
		{"Imports", "Imports", func(value reflect.Value) {
			value.Set(reflect.ValueOf(map[string]*packages.Package{"foreign": {PkgPath: "foreign"}}))
		}},
		{"Module", "Module", func(value reflect.Value) {
			value.Set(reflect.ValueOf(&packages.Module{Path: "foreign"}))
		}},
		{"Types", "Types", func(value reflect.Value) {
			value.Set(reflect.ValueOf(types.NewPackage("example.com/foreign", "foreign")))
		}},
		{"Fset", "Fset", func(value reflect.Value) {
			value.Set(reflect.ValueOf(token.NewFileSet()))
		}},
		{"IllTyped", "IllTyped", func(value reflect.Value) { value.SetBool(!value.Bool()) }},
		{"Syntax", "Syntax", func(value reflect.Value) {
			value.Set(reflect.ValueOf([]*ast.File{nil}))
		}},
		{"TypesInfo", "TypesInfo", func(value reflect.Value) {
			value.Set(reflect.ValueOf(&types.Info{}))
		}},
		{"TypesSizes", "TypesSizes", func(value reflect.Value) {
			value.Set(reflect.ValueOf(&types.StdSizes{WordSize: 1, MaxAlign: 1}))
		}},
		{"ForTest", "ForTest", setString},
		{"depsErrors", "depsErrors", func(value reflect.Value) {
			value.Set(reflect.MakeSlice(value.Type(), 1, 1))
		}},
		{"exportDataError", "exportDataError", func(value reflect.Value) {
			value.Set(reflect.ValueOf(errors.New("foreign")))
		}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fixture := t15CallCloneFixture(base)
			field := t15CallPrivateFieldValue(fixture.pkg, test.field)
			original := reflect.New(field.Type()).Elem()
			original.Set(field)
			before := field.Interface()
			defer field.Set(original)
			test.mutate(field)
			if reflect.DeepEqual(field.Interface(), before) {
				t.Fatalf("%s mutation was not installed", test.field)
			}
			if err := t15CallValidate(fixture); err == nil {
				t.Fatalf("full validator accepted packages.Package.%s mutation", test.field)
			} else {
				t.Logf("rejected: %v", err)
			}
		})
	}
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("base positive after restored metadata mutations: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("clone positive after restored metadata mutations: %v", err)
	}
}

func TestCallChainRejectsNestedPackageAndBackingArrayMutations(t *testing.T) {
	base := newT15CallFixture(t)
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact base positive: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("exact clone positive: %v", err)
	}

	t.Run("Errors element", func(t *testing.T) {
		t15CallCheckPreparedPackageMutation(t, base, func(fixture *t15CallFixture) func() {
			original := fixture.pkg.Errors
			backing := make([]packages.Error, 1, 1)
			backing[0] = packages.Error{Msg: "original", Kind: packages.ParseError}
			fixture.pkg.Errors = backing
			return func() { fixture.pkg.Errors = original }
		}, func(fixture *t15CallFixture) (func(), bool) {
			backing := fixture.pkg.Errors
			original := backing[0].Msg
			backing[0].Msg = "foreign"
			return func() { backing[0].Msg = original }, backing[0].Msg == "foreign"
		})
	})
	t.Run("Errors spare backing capacity", func(t *testing.T) {
		t15CallCheckPreparedPackageMutation(t, base, func(fixture *t15CallFixture) func() {
			original := fixture.pkg.Errors
			backing := make([]packages.Error, 2, 2)
			backing[0] = packages.Error{Msg: "original", Kind: packages.ParseError}
			backing[1] = packages.Error{Msg: "original-spare", Kind: packages.ListError}
			fixture.pkg.Errors = backing[:1]
			return func() { fixture.pkg.Errors = original }
		}, func(fixture *t15CallFixture) (func(), bool) {
			backing := fixture.pkg.Errors
			extended := backing[:cap(backing)]
			original := extended[1].Msg
			extended[1].Msg = "foreign-spare"
			return func() { extended[1].Msg = original }, extended[1].Msg == "foreign-spare"
		})
	})
	t.Run("Module nested cyclic payload", func(t *testing.T) {
		t15CallCheckPreparedPackageMutation(t, base, func(fixture *t15CallFixture) func() {
			original := fixture.pkg.Module
			nested := &packages.Module{Path: "original"}
			nested.Replace = &packages.Module{Path: "nested-original"}
			nested.Replace.Replace = nested // Exercise cycle-safe external traversal.
			fixture.pkg.Module = nested
			return func() { fixture.pkg.Module = original }
		}, func(fixture *t15CallFixture) (func(), bool) {
			child := fixture.pkg.Module.Replace
			original := child.Path
			child.Path = "foreign"
			return func() { child.Path = original }, child.Path == "foreign"
		})
	})
	t.Run("Imports nested package payload", func(t *testing.T) {
		t15CallCheckPreparedPackageMutation(t, base, func(fixture *t15CallFixture) func() {
			original := fixture.pkg.Imports
			nested := &packages.Package{PkgPath: "original"}
			fixture.pkg.Imports = map[string]*packages.Package{"nested": nested}
			return func() { fixture.pkg.Imports = original }
		}, func(fixture *t15CallFixture) (func(), bool) {
			nested := fixture.pkg.Imports["nested"]
			original := nested.PkgPath
			nested.PkgPath = "foreign"
			return func() { nested.PkgPath = original }, nested.PkgPath == "foreign"
		})
	})
	t.Run("TypesSizes nested payload", func(t *testing.T) {
		t15CallCheckPreparedPackageMutation(t, base, func(fixture *t15CallFixture) func() {
			original := fixture.pkg.TypesSizes
			sizes := &types.StdSizes{WordSize: 8, MaxAlign: 8}
			fixture.pkg.TypesSizes = sizes
			return func() { fixture.pkg.TypesSizes = original }
		}, func(fixture *t15CallFixture) (func(), bool) {
			sizes := fixture.pkg.TypesSizes.(*types.StdSizes)
			original := sizes.MaxAlign
			sizes.MaxAlign = 1
			return func() { sizes.MaxAlign = original }, sizes.MaxAlign == 1
		})
	})
	t.Run("external error payload", func(t *testing.T) {
		t15CallCheckPreparedPackageMutation(t, base, func(fixture *t15CallFixture) func() {
			field := t15CallPrivateFieldValue(fixture.pkg, "exportDataError")
			original := reflect.New(field.Type()).Elem()
			original.Set(field)
			current := &t15CallMutableExternalError{Message: "original"}
			field.Set(reflect.ValueOf(current))
			return func() { field.Set(original) }
		}, func(fixture *t15CallFixture) (func(), bool) {
			current := t15CallPrivateFieldValue(fixture.pkg, "exportDataError").Interface().(*t15CallMutableExternalError)
			original := current.Message
			current.Message = "foreign"
			return func() { current.Message = original }, current.Message == "foreign"
		})
	})
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("base positive after restored nested mutations: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("clone positive after restored nested mutations: %v", err)
	}
}

func TestCallChainRejectsFileSetMetadataAndForeignCache(t *testing.T) {
	base := newT15CallFixture(t)
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact base positive: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("exact clone positive: %v", err)
	}

	t.Run("token.File name", func(t *testing.T) {
		fixture := t15CallCloneFixture(base)
		var file *token.File
		fixture.pkg.Fset.Iterate(func(candidate *token.File) bool {
			file = candidate
			return false
		})
		if file == nil {
			t.Fatal("loaded file set has no file")
		}
		name := t15CallPrivateFieldValue(file, "name")
		original := name.String()
		name.SetString("foreign")
		defer name.SetString(original)
		if name.String() != "foreign" {
			t.Fatal("token.File name mutation was not installed")
		}
		if err := t15CallValidate(fixture); err == nil {
			t.Fatal("full validator accepted token.File metadata mutation")
		}
	})
	t.Run("foreign last cache", func(t *testing.T) {
		fixture := t15CallCloneFixture(base)
		field := t15CallPrivateFieldValue(fixture.pkg.Fset, "last")
		cache := t15CallTypesReadableValue(field).Addr().Interface().(*atomic.Pointer[token.File])
		original := cache.Load()
		foreign := &token.File{}
		cache.Store(foreign)
		defer cache.Store(original)
		if cache.Load() != foreign {
			t.Fatal("token.FileSet foreign cache mutation was not installed")
		}
		if err := t15CallValidate(fixture); err == nil {
			t.Fatal("full validator accepted a foreign token.FileSet cache")
		}
	})
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("base positive after restored file-set mutations: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("clone positive after restored file-set mutations: %v", err)
	}
}

func TestT15CallDeepEncoderFailsClosedOnExternalPayloads(t *testing.T) {
	type node struct {
		Value string
		Next  *node
	}
	root := &node{Value: "original"}
	root.Next = root
	encode := func(value any) string {
		t.Helper()
		encoded, err := t15CallEncodeTypesValue(reflect.ValueOf(value), make(map[t15CallTypesVisit]bool))
		if err != nil {
			t.Fatalf("encode cyclic external graph: %v", err)
		}
		return encoded
	}
	before := encode(root)
	root.Value = "foreign"
	if after := encode(root); after == before {
		t.Fatal("cyclic external payload mutation was omitted")
	}

	payload := &struct{ Message string }{Message: "original"}
	withStringKey := map[string]*struct{ Message string }{"key": payload}
	before = encode(withStringKey)
	for iteration := 0; iteration < 4; iteration++ {
		if after := encode(withStringKey); after != before {
			t.Fatal("map encoding is not deterministic")
		}
	}
	payload.Message = "foreign"
	if after := encode(withStringKey); after == before {
		t.Fatal("MapRange value payload was omitted")
	}

	nan := math.Float64frombits(0x7ff8000000000001)
	negativeZero := math.Copysign(0, -1)
	type nestedKey struct{ Value float64 }
	for _, test := range []struct {
		name  string
		value any
		want  string
	}{
		{name: "float64 NaN key", value: map[float64]string{nan: "value"}, want: "NaN"},
		{name: "complex128 NaN key", value: map[complex128]string{complex(nan, 0): "value"}, want: "NaN"},
		{name: "nested struct NaN key", value: map[nestedKey]string{{Value: nan}: "value"}, want: "NaN"},
		{name: "dynamic NaN key", value: map[any]string{any(nan): "value"}, want: "NaN"},
		{name: "nested dynamic NaN key", value: map[any]string{struct{ Value any }{Value: nan}: "value"}, want: "NaN"},
		{name: "float64 negative zero key", value: map[float64]string{negativeZero: "value"}, want: "negative zero"},
		{name: "complex128 negative zero key", value: map[complex128]string{complex(negativeZero, 0): "value"}, want: "negative zero"},
	} {
		if _, err := t15CallEncodeTypesValue(reflect.ValueOf(test.value), make(map[t15CallTypesVisit]bool)); err == nil {
			t.Errorf("%s was accepted", test.name)
		} else if !strings.Contains(err.Error(), test.want) {
			t.Errorf("%s was rejected for an unrelated reason: %v", test.name, err)
		}
	}

	if _, err := t15CallEncodeMapProjection("map[string]int", []t15CallMapProjectionEntry{
		{key: "duplicate", value: "first"},
		{key: "duplicate", value: "second"},
	}); err == nil || !strings.Contains(err.Error(), "duplicate encoded map key") {
		t.Fatalf("duplicate encoded key was not rejected: %v", err)
	}
	projection, err := t15CallEncodeMapProjection("map[string]int", []t15CallMapProjectionEntry{
		{key: "b", value: "value-b"},
		{key: "a", value: "value-a"},
	})
	if err != nil {
		t.Fatalf("encode ordered map projection: %v", err)
	}
	const wantProjection = "map[string]int(len=2){a=>value-a;b=>value-b;}"
	if projection != wantProjection {
		t.Fatalf("map projection lost key/value association: got %q want %q", projection, wantProjection)
	}

	backing := []string{"original", "original-spare"}
	slice := backing[:1]
	before = encode(slice)
	backing[1] = "foreign-spare"
	if after := encode(slice); after == before {
		t.Fatal("spare slice backing-array payload was omitted")
	}

	for name, value := range map[string]any{
		"func":    func() {},
		"channel": make(chan int),
		"unsafe":  unsafe.Pointer(&root),
	} {
		if _, err := t15CallEncodeTypesValue(reflect.ValueOf(value), make(map[t15CallTypesVisit]bool)); err == nil {
			t.Errorf("non-nil %s payload was accepted without comparison", name)
		}
	}
}

func TestT15CallTypeIdentityDistinguishesNestedNamedTypes(t *testing.T) {
	beforeType := reflect.TypeOf(randv1.Zipf{})
	afterType := reflect.TypeOf(randv2.Zipf{})
	if beforeType.String() != afterType.String() {
		t.Fatal("test requires two distinct named types with equal Type.String output")
	}
	tests := []struct {
		name   string
		before reflect.Type
		after  reflect.Type
	}{
		{"named", beforeType, afterType},
		{"pointer", reflect.TypeOf((*randv1.Zipf)(nil)), reflect.TypeOf((*randv2.Zipf)(nil))},
		{"slice", reflect.TypeOf([]randv1.Zipf{}), reflect.TypeOf([]randv2.Zipf{})},
		{"array", reflect.TypeOf([1]randv1.Zipf{}), reflect.TypeOf([1]randv2.Zipf{})},
		{"map", reflect.TypeOf(map[string]randv1.Zipf{}), reflect.TypeOf(map[string]randv2.Zipf{})},
		{"struct", reflect.TypeOf(struct{ Value randv1.Zipf }{}), reflect.TypeOf(struct{ Value randv2.Zipf }{})},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if t15CallTypeIdentity(test.before) == t15CallTypeIdentity(test.after) {
				t.Fatalf("type identity collided for %s and %s", test.before, test.after)
			}
		})
	}

	// Use one pointer and one interface variable so the before/after difference
	// can only come from the dynamic named type, not a replaced pointer.
	dynamic := any(randv1.Zipf{})
	pointer := &dynamic
	encode := func() string {
		encoded, err := t15CallEncodeTypesValue(reflect.ValueOf(pointer), make(map[t15CallTypesVisit]bool))
		if err != nil {
			t.Fatalf("encode dynamic interface pointer: %v", err)
		}
		return encoded
	}
	before := encode()
	dynamic = randv2.Zipf{}
	if after := encode(); after == before {
		t.Fatal("dynamic named type replacement collided through interface and pointer prefixes")
	}
}

type t15CallIteration11TypeValueError struct {
	Values map[string]any
}

func (err *t15CallIteration11TypeValueError) Error() string {
	return "iteration 11 type value authority"
}

type t15CallIteration11TypeKeyError struct {
	Keys map[any]string
}

func (err *t15CallIteration11TypeKeyError) Error() string { return "iteration 11 type key authority" }

func TestCallChainRejectsPersistentDynamicTypeReplacement(t *testing.T) {
	base := newT15CallFixture(t)
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact base positive: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("exact clone positive: %v", err)
	}

	t.Run("clean map value assignment", func(t *testing.T) {
		fixture := t15CallCloneFixture(base)
		field := t15CallPrivateFieldValue(fixture.pkg, "exportDataError")
		original := reflect.New(field.Type()).Elem()
		original.Set(field)
		defer field.Set(original)

		values := map[string]any{"key": randv1.Zipf{}}
		external := &t15CallIteration11TypeValueError{Values: values}
		field.Set(reflect.ValueOf(external))
		authority, err := t15CallCaptureFixtureAuthority(fixture)
		if err != nil {
			t.Fatalf("capture prepared authority: %v", err)
		}
		fixture.authority = authority
		if err := t15CallValidate(fixture); err != nil {
			t.Fatalf("exact prepared positive: %v", err)
		}
		encode := func() string {
			encoded, err := t15CallEncodeTypesValue(reflect.ValueOf(external), make(map[t15CallTypesVisit]bool))
			if err != nil {
				t.Fatalf("encode external payload: %v", err)
			}
			return encoded
		}

		before := encode()
		beforeType := reflect.TypeOf(values["key"])
		beforeLogical := fmt.Sprintf("%s|%s|%#v", beforeType.PkgPath(), beforeType.String(), values["key"])
		oldValue := values["key"]
		values["key"] = randv2.Zipf{}
		newValue := values["key"]
		newType := reflect.TypeOf(newValue)
		if newType != reflect.TypeOf(randv2.Zipf{}) || newType == beforeType || oldValue == newValue {
			t.Fatal("persistent map value type replacement was not installed")
		}
		after := encode()
		afterLogical := fmt.Sprintf("%s|%s|%#v", newType.PkgPath(), newType.String(), newValue)
		if beforeLogical == afterLogical {
			t.Fatal("independent logical projection did not change")
		}
		if before == after {
			t.Fatal("dynamic named value types collided in the authority projection")
		}
		if err := t15CallValidate(fixture); err == nil {
			t.Fatal("BYPASS: full validator accepted a persistent map value type replacement")
		} else if !strings.Contains(err.Error(), "complete package graph") {
			t.Fatalf("map value mutation was rejected by an unrelated check: %v", err)
		} else {
			t.Logf("rejected with changed logical projection: %v", err)
		}
	})

	t.Run("map key dynamic type replacement", func(t *testing.T) {
		fixture := t15CallCloneFixture(base)
		field := t15CallPrivateFieldValue(fixture.pkg, "exportDataError")
		original := reflect.New(field.Type()).Elem()
		original.Set(field)
		defer field.Set(original)

		keys := map[any]string{randv1.Zipf{}: "value"}
		external := &t15CallIteration11TypeKeyError{Keys: keys}
		field.Set(reflect.ValueOf(external))
		authority, err := t15CallCaptureFixtureAuthority(fixture)
		if err != nil {
			t.Fatalf("capture prepared authority: %v", err)
		}
		fixture.authority = authority
		if err := t15CallValidate(fixture); err != nil {
			t.Fatalf("exact prepared positive: %v", err)
		}
		encode := func() string {
			encoded, err := t15CallEncodeTypesValue(reflect.ValueOf(external), make(map[t15CallTypesVisit]bool))
			if err != nil {
				t.Fatalf("encode external payload: %v", err)
			}
			return encoded
		}

		before := encode()
		oldKey := reflect.ValueOf(keys).MapKeys()[0].Interface()
		oldValue := keys[oldKey]
		beforeType := reflect.TypeOf(oldKey)
		beforeLogical := fmt.Sprintf("%s|%s|%s", beforeType.PkgPath(), beforeType.String(), oldValue)
		delete(keys, oldKey)
		keys[randv2.Zipf{}] = oldValue
		if len(keys) != 1 {
			t.Fatal("key replacement did not preserve one entry")
		}
		newKey := reflect.ValueOf(keys).MapKeys()[0].Interface()
		newType := reflect.TypeOf(newKey)
		newValue := keys[newKey]
		if newType != reflect.TypeOf(randv2.Zipf{}) || newType == beforeType || newValue != oldValue {
			t.Fatal("persistent key type replacement was not installed")
		}
		after := encode()
		afterLogical := fmt.Sprintf("%s|%s|%s", newType.PkgPath(), newType.String(), newValue)
		if beforeLogical == afterLogical {
			t.Fatal("independent logical projection did not change")
		}
		if before == after {
			t.Fatal("dynamic named key types collided in the authority projection")
		}
		if err := t15CallValidate(fixture); err == nil {
			t.Fatal("BYPASS: full validator accepted a persistent map key type replacement")
		} else if !strings.Contains(err.Error(), "complete package graph") {
			t.Fatalf("map key mutation was rejected by an unrelated check: %v", err)
		} else {
			t.Logf("rejected with changed logical projection: %v", err)
		}
	})

	if err := t15CallValidate(base); err != nil {
		t.Fatalf("base positive after restored type mutations: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("clone positive after restored type mutations: %v", err)
	}
}

type t15CallMapPayload struct {
	Message string
}

type t15CallMapExternalError struct {
	Values map[string]*t15CallMapPayload
}

func (err *t15CallMapExternalError) Error() string { return "logical map payload" }

func TestCallChainRejectsDeepSSAStateTampering(t *testing.T) {
	base := newT15CallFixture(t)
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact base positive: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("exact clone positive: %v", err)
	}

	tests := []struct {
		name   string
		mutate func(*testing.T, *t15CallFixture)
	}{
		{"entry block index", func(t *testing.T, fixture *t15CallFixture) {
			block := fixture.outer.Blocks[0]
			old := block.Index
			block.Index = old + 1
			if block.Index == old {
				t.Fatal("SSA block index mutation was not installed")
			}
		}},
		{"instruction ordering", func(t *testing.T, fixture *t15CallFixture) {
			instructions := fixture.outer.Blocks[0].Instrs
			if len(instructions) < 2 {
				t.Fatal("SSA fixture has fewer than two instructions")
			}
			old0, old1 := instructions[0], instructions[1]
			instructions[0], instructions[1] = instructions[1], instructions[0]
			if instructions[0] != old1 || instructions[1] != old0 {
				t.Fatal("SSA instruction ordering mutation was not installed")
			}
		}},
		{"predecessor ordering", func(t *testing.T, fixture *t15CallFixture) {
			block := fixture.outer.Blocks[0]
			oldLength := len(block.Preds)
			block.Preds = append(block.Preds, block)
			if len(block.Preds) != oldLength+1 || block.Preds[len(block.Preds)-1] != block {
				t.Fatal("SSA predecessor mutation was not installed")
			}
		}},
		{"successor ordering", func(t *testing.T, fixture *t15CallFixture) {
			block := fixture.outer.Blocks[0]
			oldLength := len(block.Succs)
			block.Succs = append(block.Succs, block)
			if len(block.Succs) != oldLength+1 || block.Succs[len(block.Succs)-1] != block {
				t.Fatal("SSA successor mutation was not installed")
			}
		}},
		{"call operand identity", func(t *testing.T, fixture *t15CallFixture) {
			call, ok := fixture.outer.Blocks[0].Instrs[1].(*ssa.Call)
			if !ok || len(call.Common().Args) == 0 {
				t.Fatal("SSA call operand fixture is unavailable")
			}
			old := call.Common().Args[0]
			replacement := fixture.inner.Params[0]
			call.Common().Args[0] = replacement
			if call.Common().Args[0] == old || call.Common().Args[0] != replacement {
				t.Fatal("SSA call operand mutation was not installed")
			}
		}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			// Use an independent graph so each persistent mutation is isolated
			// from the shared base fixture.
			fixture := newT15CallFixture(t)
			before, err := t15CallCaptureSSAState(fixture)
			if err != nil {
				t.Fatalf("encode SSA before mutation: %v", err)
			}
			test.mutate(t, fixture)
			after, err := t15CallCaptureSSAState(fixture)
			if err != nil {
				t.Fatalf("encode SSA after mutation: %v", err)
			}
			if before == after {
				t.Fatal("persistent SSA mutation did not change the defined projection")
			}
			if err := t15CallCheckSSAState(fixture); err == nil {
				t.Fatal("deep SSA snapshot omitted an installed mutation")
			}
			if err := t15CallValidate(fixture); err == nil {
				t.Fatalf("BYPASS: full validator accepted SSA %s mutation", test.name)
			} else {
				t.Logf("rejected: %v", err)
			}
		})
	}
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("base positive after SSA mutations: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("clone positive after SSA mutations: %v", err)
	}
}

func TestCallChainRejectsPersistentMapAssociationTampering(t *testing.T) {
	base := newT15CallFixture(t)
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact base positive: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("exact clone positive: %v", err)
	}

	t.Run("persistent value association swap", func(t *testing.T) {
		fixture := t15CallCloneFixture(base)
		field := t15CallPrivateFieldValue(fixture.pkg, "exportDataError")
		original := reflect.New(field.Type()).Elem()
		original.Set(field)
		defer field.Set(original)

		value0 := &t15CallMapPayload{Message: "value-zero"}
		value1 := &t15CallMapPayload{Message: "value-one"}
		values := map[string]*t15CallMapPayload{"zero": value0, "one": value1}
		external := &t15CallMapExternalError{Values: values}
		field.Set(reflect.ValueOf(external))
		authority, err := t15CallCaptureFixtureAuthority(fixture)
		if err != nil {
			t.Fatalf("capture prepared authority: %v", err)
		}
		fixture.authority = authority
		if err := t15CallValidate(fixture); err != nil {
			t.Fatalf("exact prepared positive: %v", err)
		}
		before, err := t15CallEncodeTypesValue(reflect.ValueOf(external), make(map[t15CallTypesVisit]bool))
		if err != nil {
			t.Fatalf("encode before mutation: %v", err)
		}

		values["zero"], values["one"] = values["one"], values["zero"]
		if values["zero"] != value1 || values["one"] != value0 {
			t.Fatal("persistent map association swap was not installed")
		}
		after, err := t15CallEncodeTypesValue(reflect.ValueOf(external), make(map[t15CallTypesVisit]bool))
		if err != nil {
			t.Fatalf("encode after mutation: %v", err)
		}
		if before == after {
			t.Fatal("persistent map association swap did not change the logical projection")
		}
		if err := t15CallValidate(fixture); err == nil {
			t.Fatal("BYPASS: full validator accepted a persistent map association swap")
		} else if !strings.Contains(err.Error(), "complete package graph") {
			t.Fatalf("map mutation was rejected by an unrelated check: %v", err)
		} else {
			t.Logf("rejected with logical current-state map authority: %v", err)
		}
	})
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("base positive after map mutation: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("clone positive after map mutation: %v", err)
	}
}

func TestCallChainMapCurrentStateProjection(t *testing.T) {
	base := newT15CallFixture(t)
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact base positive: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("exact clone positive: %v", err)
	}

	t.Run("persistent Defs deletion", func(t *testing.T) {
		fixture := newT15CallFixture(t)
		definitions := fixture.pkg.TypesInfo.Defs
		key := fixture.decls[t15CallRoot].Name
		if definitions[key] == nil {
			t.Fatal("selected Defs entry has no object")
		}
		before, err := t15CallEncodeTypesValue(reflect.ValueOf(definitions), make(map[t15CallTypesVisit]bool))
		if err != nil {
			t.Fatal(err)
		}
		oldLength := len(definitions)
		delete(definitions, key)
		if len(definitions) != oldLength-1 {
			t.Fatal("persistent Defs deletion was not installed")
		}
		after, err := t15CallEncodeTypesValue(reflect.ValueOf(definitions), make(map[t15CallTypesVisit]bool))
		if err != nil {
			t.Fatal(err)
		}
		if before == after {
			t.Fatal("persistent Defs deletion did not change the logical projection")
		}
		if err := t15CallCheckTypesState(fixture); err == nil {
			t.Fatal("deep go/types authority accepted a persistent Defs deletion")
		}
		if err := t15CallValidate(fixture); err == nil {
			t.Fatal("BYPASS: full validator accepted a persistent Defs deletion")
		} else {
			t.Logf("rejected persistent Defs deletion: %v", err)
		}
	})

	t.Run("delete and identical reinsert (no-op characterization)", func(t *testing.T) {
		fixture := newT15CallFixture(t)
		definitions := fixture.pkg.TypesInfo.Defs
		key := fixture.decls[t15CallRoot].Name
		object := definitions[key]
		if object == nil {
			t.Fatal("selected Defs entry has no object")
		}
		before, err := t15CallEncodeTypesValue(reflect.ValueOf(definitions), make(map[t15CallTypesVisit]bool))
		if err != nil {
			t.Fatal(err)
		}
		oldLength := len(definitions)
		delete(definitions, key)
		if len(definitions) != oldLength-1 {
			t.Fatal("Defs delete was not installed")
		}
		definitions[key] = object
		if len(definitions) != oldLength || definitions[key] != object {
			t.Fatal("identical Defs reinsertion was not installed")
		}
		after, err := t15CallEncodeTypesValue(reflect.ValueOf(definitions), make(map[t15CallTypesVisit]bool))
		if err != nil {
			t.Fatal(err)
		}
		if before != after {
			t.Fatal("identical delete/reinsert changed the logical current-state projection")
		}
		t.Log("NO-OP CHARACTERIZATION: delete/reinsert restored identical logical state; earlier history is not detectable and no security pass or bypass is claimed")
	})

	t.Run("clear and identical coordinated reinsertion (no-op characterization)", func(t *testing.T) {
		fixture := newT15CallFixture(t)
		definitions := fixture.pkg.TypesInfo.Defs
		type entry struct {
			key   *ast.Ident
			value types.Object
		}
		entries := make([]entry, 0, len(definitions))
		for key, value := range definitions {
			entries = append(entries, entry{key: key, value: value})
		}
		before, err := t15CallEncodeTypesValue(reflect.ValueOf(definitions), make(map[t15CallTypesVisit]bool))
		if err != nil {
			t.Fatal(err)
		}
		clear(definitions)
		if len(definitions) != 0 {
			t.Fatal("Defs clear was not installed")
		}
		for _, entry := range entries {
			definitions[entry.key] = entry.value
		}
		if len(definitions) != len(entries) {
			t.Fatal("Defs coordinated reinsertion was not installed")
		}
		for _, entry := range entries {
			if definitions[entry.key] != entry.value {
				t.Fatal("Defs coordinated reinsertion changed an association")
			}
		}
		after, err := t15CallEncodeTypesValue(reflect.ValueOf(definitions), make(map[t15CallTypesVisit]bool))
		if err != nil {
			t.Fatal(err)
		}
		if before != after {
			t.Fatal("identical clear/reinsertion changed the logical current-state projection")
		}
		t.Log("NO-OP CHARACTERIZATION: clear/reinsertion restored identical logical state; earlier history is not detectable and no security pass or bypass is claimed")
	})
}

func t15CallRebuildForeignPackageGraph(t *testing.T, base *t15CallFixture) *t15CallFixture {
	t.Helper()
	wrapper := types.NewPackage(t15CallPackagePath, "calls")
	info := *base.pkg.TypesInfo
	info.Defs = make(map[*ast.Ident]types.Object, len(base.pkg.TypesInfo.Defs))
	for identifier, object := range base.pkg.TypesInfo.Defs {
		info.Defs[identifier] = object
	}
	info.Uses = make(map[*ast.Ident]types.Object, len(base.pkg.TypesInfo.Uses))
	for identifier, object := range base.pkg.TypesInfo.Uses {
		info.Uses[identifier] = object
	}
	foreignPackage := *base.pkg
	foreignPackage.Types = wrapper
	foreignPackage.TypesInfo = &info
	replacements := make(map[types.Object]types.Object)
	for _, name := range []string{t15CallRoot, t15CallCallee} {
		declaration := base.decls[name]
		oldFunction, ok := base.pkg.Types.Scope().Lookup(name).(*types.Func)
		if !ok {
			t.Fatalf("original %s is not a Go function", name)
		}
		oldSignature, ok := oldFunction.Type().(*types.Signature)
		if !ok || oldSignature.Params().Len() != 1 || oldSignature.Results().Len() != 1 {
			t.Fatalf("original %s signature has unexpected shape", name)
		}
		oldParameter := oldSignature.Params().At(0)
		oldResult := oldSignature.Results().At(0)
		parameterName := declaration.Type.Params.List[0].Names[0]
		parameter := types.NewVar(parameterName.Pos(), wrapper, t15CallParameter, types.Typ[types.Bool])
		result := types.NewVar(declaration.Type.Results.List[0].Type.Pos(), wrapper, "", types.Typ[types.Bool])
		signature := types.NewSignatureType(nil, nil, nil, types.NewTuple(parameter), types.NewTuple(result), false)
		function := types.NewFunc(declaration.Name.Pos(), wrapper, name, signature)
		wrapper.Scope().Insert(function)
		info.Defs[declaration.Name] = function
		info.Defs[parameterName] = parameter
		replacements[oldFunction] = function
		replacements[oldParameter] = parameter
		replacements[oldResult] = result
	}
	for identifier, object := range info.Uses {
		if replacement, ok := replacements[object]; ok {
			info.Uses[identifier] = replacement
		}
	}
	program, ssaPackages := ssautil.Packages([]*packages.Package{&foreignPackage}, ssa.SanityCheckFunctions|ssa.BuildSerially)
	if program == nil || len(ssaPackages) != 1 || ssaPackages[0] == nil {
		t.Fatal("foreign SSA build failed")
	}
	program.Build()
	fixture := t15CallCloneFixture(base)
	fixture.pkg = &foreignPackage
	fixture.program = program
	fixture.ssaPkg = ssaPackages[0]
	fixture.outer = ssaPackages[0].Func(t15CallRoot)
	fixture.inner = ssaPackages[0].Func(t15CallCallee)
	if fixture.outer == nil || fixture.inner == nil {
		t.Fatal("foreign SSA functions are missing")
	}
	if fixture.pkg.Types == base.pkg.Types || fixture.outer == base.outer || fixture.inner == base.inner ||
		fixture.outer.Object() == base.outer.Object() || fixture.inner.Object() == base.inner.Object() {
		t.Fatal("probe did not replace the package, SSA functions, and Go function objects")
	}
	if fixture.outer.Syntax() != base.outer.Syntax() || fixture.inner.Syntax() != base.inner.Syntax() ||
		fixture.pkg.Fset != base.pkg.Fset {
		t.Fatal("probe did not preserve the pinned AST and FileSet")
	}
	if fixture.outer.Object().Pkg() != wrapper || fixture.inner.Object().Pkg() != wrapper {
		t.Fatal("probe did not install the replacement package consistently")
	}
	if _, err := t15CallSourceDigest(fixture); err != nil {
		t.Fatalf("probe did not preserve the pinned source: %v", err)
	}
	return fixture
}

func TestCallChainRejectsRebuiltForeignPackageGraph(t *testing.T) {
	base := newT15CallFixture(t)
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact-source full validation: %v", err)
	}
	if err := t15CallValidate(t15CallCloneFixture(base)); err != nil {
		t.Fatalf("cloned exact-source full validation: %v", err)
	}

	for _, functionName := range []string{t15CallRoot, t15CallCallee} {
		t.Run(functionName+" foreign SSA function", func(t *testing.T) {
			foreign := t15CallRebuildForeignPackageGraph(t, base)
			fixture := t15CallCloneFixture(base)
			if functionName == t15CallRoot {
				fixture.outer = foreign.outer
			} else {
				fixture.inner = foreign.inner
			}
			if err := t15CallValidate(fixture); err == nil {
				t.Fatalf("BYPASS: full validator accepted a foreign %s function", functionName)
			} else {
				t.Logf("rejected foreign %s function: %v", functionName, err)
			}
		})
	}

	t.Run("coordinated Outer and Inner package rebuild", func(t *testing.T) {
		fixture := t15CallRebuildForeignPackageGraph(t, base)
		err := t15CallValidate(fixture)
		if err == nil {
			t.Fatal("BYPASS: full validator accepted the coordinated foreign package/object rebuild")
		}
		if !strings.Contains(err.Error(), "immutable package/object authority") {
			t.Fatalf("coordinated rebuild was not rejected by the authority check: %v", err)
		}
		t.Logf("rejected coordinated foreign package/object rebuild: %v", err)
	})
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact-source authority changed during rebuild probes: %v", err)
	}
}

func TestCallChainRejectsSourcePositionTampering(t *testing.T) {
	base := newT15CallFixture(t)
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact-source full validation: %v", err)
	}

	for _, functionName := range []string{t15CallRoot, t15CallCallee} {
		for _, mutation := range []string{"parameter type relabeling", "result type relabeling", "SSA result erasure"} {
			t.Run(functionName+"/"+mutation, func(t *testing.T) {
				fixture := t15CallCloneFixture(base)
				var restore func()
				switch mutation {
				case "parameter type relabeling", "result type relabeling":
					declaration := fixture.decls[functionName]
					var typeIdent *ast.Ident
					if mutation == "parameter type relabeling" {
						typeIdent = declaration.Type.Params.List[0].Type.(*ast.Ident)
					} else {
						typeIdent = declaration.Type.Results.List[0].Type.(*ast.Ident)
					}
					oldPosition := typeIdent.NamePos
					typeIdent.NamePos = oldPosition + 1
					restore = func() { typeIdent.NamePos = oldPosition }
				case "SSA result erasure":
					function := fixture.inner
					if functionName == t15CallRoot {
						function = fixture.outer
					}
					oldSignature := function.Signature
					result := types.NewVar(token.NoPos, fixture.pkg.Types, "", types.Typ[types.Bool])
					function.Signature = types.NewSignatureType(nil, nil, nil, oldSignature.Params(), types.NewTuple(result), false)
					restore = func() { function.Signature = oldSignature }
				}
				defer restore()

				// Exercise the complete production validator, not just the SSA
				// signature helper, with the mutation made in place.
				if err := t15CallValidate(fixture); err == nil {
					t.Fatalf("full validator accepted %s %s", functionName, mutation)
				} else {
					t.Logf("full validator rejected %s %s: %v", functionName, mutation, err)
				}
			})
		}
	}
}

func TestCallChainRejectsCrossPackageIdentityTampering(t *testing.T) {
	base := newT15CallFixture(t)
	if err := t15CallValidate(base); err != nil {
		t.Fatalf("exact-source full validation: %v", err)
	}

	for _, functionName := range []string{t15CallRoot, t15CallCallee} {
		for _, mutation := range []string{
			"foreign parameter Defs",
			"foreign parameter type Use",
			"foreign result type Use",
			"foreign SSA result replacement",
		} {
			t.Run(functionName+"/"+mutation, func(t *testing.T) {
				fixture := t15CallCloneFixture(base)
				declaration := fixture.decls[functionName]
				parameterName := declaration.Type.Params.List[0].Names[0]
				parameterType := declaration.Type.Params.List[0].Type.(*ast.Ident)
				resultType := declaration.Type.Results.List[0].Type.(*ast.Ident)
				foreignPackage := types.NewPackage("example.com/foreign/"+functionName, "foreign")
				var restore func()

				switch mutation {
				case "foreign parameter Defs":
					old := fixture.pkg.TypesInfo.Defs[parameterName]
					replacement := types.NewVar(parameterName.Pos(), foreignPackage, parameterName.Name, types.Typ[types.Bool])
					fixture.pkg.TypesInfo.Defs[parameterName] = replacement
					restore = func() { fixture.pkg.TypesInfo.Defs[parameterName] = old }
				case "foreign parameter type Use", "foreign result type Use":
					typeIdent := parameterType
					if mutation == "foreign result type Use" {
						typeIdent = resultType
					}
					old := fixture.pkg.TypesInfo.Uses[typeIdent]
					replacement := types.NewTypeName(typeIdent.Pos(), foreignPackage, typeIdent.Name, types.Typ[types.Bool])
					fixture.pkg.TypesInfo.Uses[typeIdent] = replacement
					restore = func() { fixture.pkg.TypesInfo.Uses[typeIdent] = old }
				case "foreign SSA result replacement":
					function := fixture.outer
					if functionName == t15CallCallee {
						function = fixture.inner
					}
					oldSignature := function.Signature
					oldResult := oldSignature.Results().At(0)
					replacement := types.NewVar(oldResult.Pos(), foreignPackage, oldResult.Name(), oldResult.Type())
					function.Signature = types.NewSignatureType(nil, nil, nil, oldSignature.Params(), types.NewTuple(replacement), false)
					restore = func() { function.Signature = oldSignature }
				}
				defer restore()

				// Keep the mutation at the same position, name, and type so the
				// full validator must reject object/package identity, not shape.
				if err := t15CallValidate(fixture); err == nil {
					t.Fatalf("full validator accepted %s %s", functionName, mutation)
				} else {
					t.Logf("full validator rejected %s %s: %v", functionName, mutation, err)
				}
			})
		}
	}
}

func TestCallChainRejectsTamperedIdentitySignaturesAndEdges(t *testing.T) {
	base := newT15CallFixture(t)
	tests := []struct {
		name    string
		wantErr string
		mutate  func(*t15CallFixture)
		check   func(*t15CallFixture) error
	}{
		{
			name: "proof source hash", wantErr: "source",
			check: func(fixture *t15CallFixture) error {
				metadata := callproof.Metadata()
				metadata.SourceSHA256 = strings.Repeat("0", sha256.Size*2)
				return t15CallCheckMetadata(fixture, metadata)
			},
		},
		{
			name: "extracted source hash", wantErr: "SHA-256",
			mutate: func(fixture *t15CallFixture) {
				clone := *fixture.innerIR
				clone.Source.SHA256[0] ^= 0xff
				fixture.innerIR = &clone
			},
			check: func(fixture *t15CallFixture) error { return t15CallCheckInnerIR(fixture) },
		},
		{
			name: "source path", wantErr: "source",
			mutate: func(fixture *t15CallFixture) {
				clone := *fixture.innerIR
				clone.Source.Path = filepath.Join(fixture.root, "examples/calls/calls_test.go")
				fixture.innerIR = &clone
			},
			check: func(fixture *t15CallFixture) error { return t15CallCheckInnerIR(fixture) },
		},
		{
			name: "declaration identity", wantErr: "declaration",
			mutate: func(fixture *t15CallFixture) {
				declaration := *fixture.decls[t15CallCallee]
				name := *declaration.Name
				name.Name = "NotInner"
				declaration.Name = &name
				fixture.decls[t15CallCallee] = &declaration
			},
			check: func(fixture *t15CallFixture) error { return t15CallCheckSSA(fixture) },
		},
		{
			name: "parameter name and order", wantErr: "parameter",
			mutate: func(fixture *t15CallFixture) {
				declaration := *fixture.decls[t15CallRoot]
				parameters := *declaration.Type.Params
				fields := append([]*ast.Field(nil), parameters.List...)
				field := *fields[0]
				names := append([]*ast.Ident(nil), field.Names...)
				name := *names[0]
				name.Name = "other"
				names[0] = &name
				field.Names = names
				fields[0] = &field
				parameters.List = fields
				functionType := *declaration.Type
				functionType.Params = &parameters
				declaration.Type = &functionType
				fixture.decls[t15CallRoot] = &declaration
			},
			check: func(fixture *t15CallFixture) error { return t15CallCheckSSA(fixture) },
		},
		{
			name: "signature", wantErr: "signature",
			mutate: func(fixture *t15CallFixture) {
				clone := *fixture.innerIR
				clone.Signature.Params = []ir.Type{ir.TypeInt}
				fixture.innerIR = &clone
			},
			check: func(fixture *t15CallFixture) error { return t15CallCheckInnerIR(fixture) },
		},
		{
			name: "SSA signature", wantErr: "signature",
			mutate: func(fixture *t15CallFixture) {
				clone := *fixture.inner
				parameter := types.NewVar(token.NoPos, fixture.pkg.Types, t15CallParameter, types.Typ[types.Int])
				result := types.NewVar(token.NoPos, fixture.pkg.Types, "", types.Typ[types.Bool])
				clone.Signature = types.NewSignatureType(nil, nil, nil, types.NewTuple(parameter), types.NewTuple(result), false)
				fixture.inner = &clone
			},
			check: func(fixture *t15CallFixture) error { return t15CallCheckSSA(fixture) },
		},
		{
			name: "callsite source position", wantErr: "call-site",
			mutate: func(fixture *t15CallFixture) {
				call := *fixture.outerShape.call
				call.Lparen++
				fixture.outerShape.call = &call
			},
			check: func(fixture *t15CallFixture) error { return t15CallCheckShapes(fixture) },
		},
		{
			name: "callsite", wantErr: "edge mismatch",
			mutate: func(fixture *t15CallFixture) { fixture.rawEdges[0].Site += "-tampered" },
			check: func(fixture *t15CallFixture) error {
				return t15CallCheckEdgeSets(fixture, fixture.rawEdges, fixture.staticEdges)
			},
		},
		{
			name: "call target", wantErr: "closure",
			mutate: func(fixture *t15CallFixture) { fixture.rawEdges[0].Callee = t15CallRoot },
			check: func(fixture *t15CallFixture) error {
				return t15CallCheckEdgeSets(fixture, fixture.rawEdges, fixture.staticEdges)
			},
		},
		{
			name: "edge closure", wantErr: "closure",
			mutate: func(fixture *t15CallFixture) { fixture.rawEdges = nil },
			check: func(fixture *t15CallFixture) error {
				return t15CallCheckEdgeSets(fixture, fixture.rawEdges, fixture.staticEdges)
			},
		},
		{
			name: "extra edge", wantErr: "edge",
			mutate: func(fixture *t15CallFixture) {
				extra := fixture.rawEdges[0]
				extra.Site += "-extra"
				fixture.rawEdges = append(fixture.rawEdges, extra)
			},
			check: func(fixture *t15CallFixture) error {
				return t15CallCheckEdgeSets(fixture, fixture.rawEdges, fixture.staticEdges)
			},
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fixture := t15CallCloneFixture(base)
			if test.mutate != nil {
				test.mutate(fixture)
			}
			err := test.check(fixture)
			if err == nil || !strings.Contains(strings.ToLower(err.Error()), strings.ToLower(test.wantErr)) {
				t.Fatalf("tamper check error = %v, want substring %q", err, test.wantErr)
			}
		})
	}
}

func TestCallChainRejectsSSATargetIdentityTampering(t *testing.T) {
	fixture := newT15CallFixture(t)
	original := fixture.outer.Blocks[0].Instrs[1].(*ssa.Call)
	innerClone := *fixture.inner
	call := *original
	common := *original.Common()
	common.Value = &innerClone
	call.Call = common
	declared := map[string]*ssa.Function{t15CallRoot: fixture.outer, t15CallCallee: fixture.inner}
	_, err := t15CallDirectCallEdge(fixture.root, fixture.program.Fset, fixture.outer, &call, declared, fixture.ssaPkg)
	if err == nil || !strings.Contains(err.Error(), "target") {
		t.Fatalf("SSA target identity tamper error = %v, want target rejection", err)
	}
}

func TestCallChainRejectsUnreachableDeclaredFunction(t *testing.T) {
	base := newT15CallFixture(t)
	err := callproof.CheckReachableClosure(base.rawEdges, t15CallRoot, []string{t15CallRoot, t15CallCallee, "Unused"})
	if !errors.Is(err, callproof.ErrClosure) {
		t.Fatalf("extra unreachable declaration error = %v", err)
	}
}

func t15CallTemporaryPackage(t *testing.T, source string) (*t15CallFixture, error) {
	t.Helper()
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.com/calltest\n\ngo 1.23\n"), 0o600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "calls.go"), []byte(source), 0o600); err != nil {
		t.Fatal(err)
	}
	pkg, program, ssaPkg := t15CallLoadPackage(t, dir, ".")
	outer, inner := ssaPkg.Func(t15CallRoot), ssaPkg.Func(t15CallCallee)
	if outer == nil || inner == nil {
		return nil, fmt.Errorf("temporary package lacks Outer/Inner")
	}
	declaration := pkg.Syntax[0].Decls
	var outerDecl *ast.FuncDecl
	for _, item := range declaration {
		if function, ok := item.(*ast.FuncDecl); ok && function.Name.Name == t15CallRoot {
			outerDecl = function
		}
	}
	if outerDecl == nil {
		return nil, fmt.Errorf("temporary package lacks Outer declaration")
	}
	shape, err := t15CallParseSourceShape(outerDecl, t15CallRoot)
	if err != nil {
		// Unsupported-call fixtures intentionally have different statement shapes;
		// edge scanners do not need a source shape.
		shape = t15CallSourceShape{}
	}
	fixture := &t15CallFixture{
		root: dir, pkg: pkg, program: program, ssaPkg: ssaPkg,
		outer: outer, inner: inner, sourcePath: filepath.Join(dir, "calls.go"), outerShape: shape,
	}
	return fixture, nil
}

func TestCallChainRejectsReachableUnsupportedCalls(t *testing.T) {
	tests := []struct {
		name   string
		source string
	}{
		{
			name: "indirect call omitted by static graph",
			source: `package calls
var callee = Inner
func Inner(value bool) bool { return !value }
func Outer(value bool) bool { return callee(!value) }
`,
		},
		{
			name: "builtin",
			source: `package calls
func Inner(value bool) bool { return !value }
func Outer(value bool) bool { println(!value); return Inner(value) }
`,
		},
		{
			name: "invoke",
			source: `package calls
type callable interface { Call(bool) bool }
var target callable
func Inner(value bool) bool { return !value }
func Outer(value bool) bool { return target.Call(!value) }
`,
		},
		{
			name: "go",
			source: `package calls
func Inner(value bool) bool { return !value }
func Outer(value bool) bool { go Inner(!value); return value }
`,
		},
		{
			name: "defer",
			source: `package calls
func Inner(value bool) bool { return !value }
func Outer(value bool) bool { defer Inner(!value); return value }
`,
		},
		{
			name: "closure",
			source: `package calls
func Inner(value bool) bool { return !value }
func Outer(value bool) bool { f := func(v bool) bool { return !v && value }; return f(!value) }
`,
		},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			fixture, err := t15CallTemporaryPackage(t, test.source)
			if err != nil {
				t.Fatal(err)
			}
			_, rawErr := t15CallRawEdges(fixture)
			if rawErr == nil {
				t.Fatal("raw SSA scan accepted a reachable unsupported call")
			}
			if test.name == "indirect call omitted by static graph" {
				staticEdges, staticErr := t15CallStaticEdges(fixture)
				if staticErr != nil {
					t.Fatalf("static graph setup error = %v", staticErr)
				}
				for _, edge := range staticEdges {
					if edge.Caller == t15CallRoot {
						t.Fatalf("static graph unexpectedly contains indirect edge %+v", edge)
					}
				}
			}
		})
	}
}

func TestCallChainRejectsExtraDirectEdgeAndDoesNotCountUnreachableCode(t *testing.T) {
	extraSource := `package calls
func Inner(value bool) bool { return !value }
func Outer(value bool) bool { Inner(value); return Inner(!value) }
`
	fixture, err := t15CallTemporaryPackage(t, extraSource)
	if err != nil {
		t.Fatal(err)
	}
	edges, err := t15CallRawEdges(fixture)
	if err != nil {
		t.Fatalf("raw extra-edge scan: %v", err)
	}
	if len(edges) != 2 {
		t.Fatalf("extra direct edge count = %d, want 2", len(edges))
	}
	if err := callproof.CheckReachableClosure(edges, t15CallRoot, []string{t15CallRoot, t15CallCallee}); err != nil {
		t.Fatalf("parallel acyclic closure should remain representable: %v", err)
	}
	if err := t15CallCheckPinnedEdges(edges, ""); err == nil {
		t.Fatal("pinned integration shape accepted an extra direct edge")
	}

	unreachableSource := `package calls
var callee = Inner
func Inner(value bool) bool { return !value }
func Outer(value bool) bool { return Inner(!value) }
func Unused() bool { return callee(true) }
`
	fixture, err = t15CallTemporaryPackage(t, unreachableSource)
	if err != nil {
		t.Fatal(err)
	}
	edges, err = t15CallRawEdges(fixture)
	if err != nil {
		t.Fatalf("unreachable out-of-scope function affected reachable scan: %v", err)
	}
	if len(edges) != 1 || edges[0].Caller != t15CallRoot {
		t.Fatalf("unreachable code was counted as verified: %+v", edges)
	}
	if err := callproof.CheckReachableClosure(edges, t15CallRoot, []string{t15CallRoot, t15CallCallee, "Unused"}); !errors.Is(err, callproof.ErrClosure) {
		t.Fatalf("declaring unreachable out-of-scope function was accepted: %v", err)
	}
}
