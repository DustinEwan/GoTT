package gosem

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"go/token"
	"go/types"
	"os"
	"path/filepath"
	"sort"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// EntrySpec names a package-level function or a method declaration. Receiver
// is empty for a package function, "T" for a value-receiver method, or "*T"
// for a pointer-receiver method. Method receivers are lowered as an explicit
// first parameter.
type EntrySpec struct {
	Name     string
	Receiver string
}

// Load packages matching pattern (usually ".") with syntax and type
// information. dir is the working directory for package loading; empty means
// the current directory.
func Load(dir, pattern string) (*packages.Package, error) {
	if pattern == "" {
		pattern = "."
	}
	cfg := &packages.Config{
		Mode: packages.LoadSyntax,
		Dir:  dir,
	}
	loaded, err := packages.Load(cfg, pattern)
	if err != nil {
		return nil, fmt.Errorf("gosem: load package %q: %w", pattern, err)
	}
	if len(loaded) != 1 {
		return nil, unsupportedf(SourcePos{}, "pattern %q matched %d packages; want exactly one", pattern, len(loaded))
	}
	return loaded[0], nil
}

// LoadAndExtract loads a package in dir and extracts the named entrypoint.
func LoadAndExtract(dir, pattern string, entry EntrySpec) (*Module, error) {
	pkg, err := Load(dir, pattern)
	if err != nil {
		return nil, err
	}
	return Extract(pkg, entry)
}

// ExtractFunction extracts a package-level function declaration.
func ExtractFunction(pkg *packages.Package, name string) (*Module, error) {
	return Extract(pkg, EntrySpec{Name: name})
}

// ExtractMethod extracts a method declaration with its receiver as an explicit
// parameter. receiver is "T" for a value receiver or "*T" for a pointer
// receiver.
func ExtractMethod(pkg *packages.Package, receiver, method string) (*Module, error) {
	return Extract(pkg, EntrySpec{Name: method, Receiver: receiver})
}

type funcInfo struct {
	fn       *ssa.Function
	obj      *types.Func
	id       string
	name     string
	recvType string
	recvPtr  bool
	entry    bool
	source   SourcePos
}

// Extract loads SSA for pkg, resolves entry, discovers the statically
// reachable same-package helper call closure, and translates all functions to
// the semantic IR.
func Extract(pkg *packages.Package, entry EntrySpec) (result *Module, err error) {
	defer func() {
		if recovered := recover(); recovered != nil {
			result = nil
			err = unsupportedf(SourcePos{}, "SSA construction or extraction panicked: %v", recovered)
		}
	}()
	if pkg == nil {
		return nil, fmt.Errorf("gosem: nil package")
	}
	if entry.Name == "" {
		return nil, unsupportedf(SourcePos{}, "empty entrypoint name")
	}
	if err := checkPackageErrors(pkg, map[*packages.Package]bool{}); err != nil {
		return nil, err
	}
	if pkg.Types != nil {
		for _, imp := range pkg.Types.Imports() {
			if imp == nil {
				continue
			}
			switch imp.Path() {
			case "unsafe":
				return nil, unsupportedf(SourcePos{}, "use of package unsafe is unsupported")
			case "reflect":
				return nil, unsupportedf(SourcePos{}, "use of package reflect is unsupported")
			}
		}
	}
	if pkg.Types == nil || pkg.Fset == nil || pkg.TypesInfo == nil || len(pkg.Syntax) == 0 {
		return nil, unsupportedf(SourcePos{}, "package %q lacks syntax or type information", pkg.PkgPath)
	}
	reg := newTypeRegistry()

	funcObj, recvPtr, err := resolveEntryObject(pkg, entry)
	if err != nil {
		return nil, err
	}

	prog, ssaPkgs := ssautil.Packages(
		[]*packages.Package{pkg},
		ssa.SanityCheckFunctions|ssa.BuildSerially,
	)
	if prog == nil || len(ssaPkgs) != 1 || ssaPkgs[0] == nil {
		return nil, unsupportedf(SourcePos{}, "could not construct SSA for package %q", pkg.PkgPath)
	}
	prog.Build()
	ssaFn := prog.FuncValue(funcObj)
	if ssaFn == nil || ssaFn.Blocks == nil {
		return nil, unsupportedf(SourcePos{}, "entrypoint %q has no SSA body", funcObj.Name())
	}

	pkgPath := pkg.PkgPath
	if pkgPath == "" {
		pkgPath = pkg.Types.Path()
	}
	if pkgPath == "" {
		return nil, unsupportedf(SourcePos{}, "package has empty path")
	}

	// Discover the statically reachable pure same-package call closure.
	infos := make(map[*ssa.Function]*funcInfo)
	order := []*ssa.Function{}
	queue := []*ssa.Function{}
	add := func(fn *ssa.Function, isEntry bool) error {
		if fn == nil {
			return unsupportedf(SourcePos{}, "nil callee")
		}
		if existing, ok := infos[fn]; ok {
			if isEntry {
				existing.entry = true
			}
			return nil
		}
		if fn.Blocks == nil || len(fn.Blocks) == 0 {
			return unsupportedf(SourcePos{}, "function %s has no SSA body", fn.String())
		}
		if fn.Synthetic != "" || fn.Object() == nil {
			return unsupportedf(SourcePos{}, "synthetic function or wrapper %q is unsupported", fn.String())
		}
		if len(fn.FreeVars) != 0 {
			return unsupportedf(SourcePos{}, "closure/free variables in %q are unsupported", fn.String())
		}
		if fn.Recover != nil {
			return unsupportedf(SourcePos{}, "recover control flow in %q is unsupported", fn.String())
		}
		obj, ok := fn.Object().(*types.Func)
		if !ok {
			return unsupportedf(SourcePos{}, "function %q has unsupported object", fn.String())
		}
		sig, ok := obj.Type().(*types.Signature)
		if !ok || sig == nil {
			return unsupportedf(SourcePos{}, "function %q has unsupported signature", fn.String())
		}
		if sig.Variadic() {
			return unsupportedf(SourcePos{}, "variadic function %q is unsupported", fn.String())
		}
		if sig.TypeParams() != nil && sig.TypeParams().Len() > 0 {
			return unsupportedf(SourcePos{}, "generic function %q is unsupported", fn.String())
		}
		if fn.TypeParams() != nil && fn.TypeParams().Len() > 0 {
			return unsupportedf(SourcePos{}, "generic function %q is unsupported", fn.String())
		}
		if len(fn.TypeArgs()) > 0 {
			return unsupportedf(SourcePos{}, "generic instantiation %q is unsupported", fn.String())
		}
		if fn.Pkg == nil || fn.Pkg.Pkg == nil || fn.Pkg.Pkg.Path() != pkgPath {
			return unsupportedf(SourcePos{}, "helper %q is not in package %q", fn.String(), pkgPath)
		}
		id, name, recvType, rptr, err := functionIdentity(pkgPath, obj, sig, recvPtrMatch(fn, recvPtr, isEntry))
		if err != nil {
			return err
		}
		pos := sourcePosOf(pkg.Fset, fn.Pos())
		if pos.File == "" || pos.Line == 0 {
			return unsupportedf(SourcePos{}, "function %q has no usable source position", fn.String())
		}
		info := &funcInfo{fn: fn, obj: obj, id: id, name: name, recvType: recvType, recvPtr: rptr, entry: isEntry, source: pos}
		if isEntry && recvPtr != rptr {
			return unsupportedf(pos, "entry receiver does not match method declaration")
		}
		if prev, exists := infos[fn]; exists {
			return unsupportedf(pos, "duplicate function identity %q for %q and %q", id, prev.fn.String(), fn.String())
		}
		infos[fn] = info
		order = append(order, fn)
		queue = append(queue, fn)
		return nil
	}
	// Validate entry object identity and receiver pointer kind.
	if _, ok := funcObj.Type().(*types.Signature); !ok {
		return nil, unsupportedf(SourcePos{}, "entry %q is not a function", entry.Name)
	}
	if err := add(ssaFn, true); err != nil {
		return nil, err
	}
	for len(queue) > 0 {
		fn := queue[0]
		queue = queue[1:]
		for _, block := range fn.Blocks {
			for _, instr := range block.Instrs {
				call, ok := instr.(*ssa.Call)
				if !ok {
					continue
				}
				common := call.Common()
				if common == nil {
					return nil, unsupportedf(sourcePosOf(pkg.Fset, instr.Pos()), "malformed call instruction in %q", fn.String())
				}
				if common.IsInvoke() {
					return nil, unsupportedf(sourcePosOf(pkg.Fset, instr.Pos()), "interface method invocation is unsupported")
				}
				if _, ok := common.Value.(*ssa.Builtin); ok {
					if err := validateBuiltinCall(common.Value.(*ssa.Builtin), common); err != nil {
						return nil, err
					}
					continue
				}
				callee := common.StaticCallee()
				if callee == nil {
					return nil, unsupportedf(sourcePosOf(pkg.Fset, instr.Pos()), "dynamic function call is unsupported")
				}
				origin := callee.Origin()
				if origin == nil {
					origin = callee
				}
				if origin.Pkg != nil && origin.Pkg.Pkg != nil && origin.Pkg.Pkg.Path() != pkgPath {
					if err := validateStdlibCall(origin); err != nil {
						return nil, err
					}
					continue
				}
				// Local call: reject method wrappers and closures explicitly.
				if origin.Synthetic != "" || origin.Object() == nil {
					return nil, unsupportedf(sourcePosOf(pkg.Fset, instr.Pos()), "call to synthetic wrapper %q is unsupported", callee.String())
				}
				if err := add(callee, false); err != nil {
					return nil, err
				}
			}
		}
	}

	// Reject mutual call cycles; only direct self-recursion is considered
	// (and only if later proven structurally decreasing).
	callGraph := make(map[string]map[string]bool, len(infos))
	for fn, info := range infos {
		edges := map[string]bool{}
		for _, block := range fn.Blocks {
			for _, instr := range block.Instrs {
				call, ok := instr.(*ssa.Call)
				if !ok {
					continue
				}
				callee := call.Common().StaticCallee()
				if callee == nil {
					continue
				}
				if ci, ok := infos[callee]; ok {
					edges[ci.id] = true
				}
			}
		}
		callGraph[info.id] = edges
	}
	if err := checkAcyclicExceptSelf(callGraph); err != nil {
		return nil, err
	}

	// Sort functions by ID for deterministic module structure, then translate.
	ids := make([]string, 0, len(infos))
	byID := make(map[string]*funcInfo, len(infos))
	for _, info := range infos {
		ids = append(ids, info.id)
		byID[info.id] = info
	}
	sort.Strings(ids)
	functions := make([]Function, 0, len(ids))
	funcIDs := make(map[string]bool, len(ids))
	for _, id := range ids {
		funcIDs[id] = true
	}
	for _, id := range ids {
		info := byID[id]
		tr := newTranslator(pkg, reg, info, infos, byID, funcIDs)
		fn, err := tr.translate()
		if err != nil {
			return nil, err
		}
		if err := analyzeFunction(fn, reg); err != nil {
			return nil, err
		}
		functions = append(functions, *fn)
	}
	if err := reg.checkCycles(); err != nil {
		return nil, err
	}
	sources, err := hashSources(pkg)
	if err != nil {
		return nil, err
	}
	mod := &Module{
		Schema:    Schema,
		Package:   PackageInfo{Path: pkgPath, Name: pkg.Types.Name()},
		Sources:   sources,
		Types:     reg.sortedDefs(),
		Entry:     infos[ssaFn].id,
		Functions: functions,
	}
	if err := mod.Validate(); err != nil {
		return nil, err
	}
	return mod, nil
}

func recvPtrMatch(fn *ssa.Function, want bool, isEntry bool) bool {
	// For helper methods no explicit receiver spec is asserted; return the
	// actual declaration's pointer-ness through functionIdentity. The isEntry
	// check below compares against the resolved entry receiver kind.
	if !isEntry {
		return want
	}
	return want
}

func resolveEntryObject(pkg *packages.Package, entry EntrySpec) (*types.Func, bool, error) {
	scope := pkg.Types.Scope()
	if entry.Receiver == "" {
		obj := scope.Lookup(entry.Name)
		if obj == nil {
			return nil, false, unsupportedf(SourcePos{}, "function %q not found in package %q", entry.Name, pkg.PkgPath)
		}
		fn, ok := obj.(*types.Func)
		if !ok {
			return nil, false, unsupportedf(SourcePos{}, "%q is not a function", entry.Name)
		}
		sig, ok := fn.Type().(*types.Signature)
		if !ok || sig.Recv() != nil {
			return nil, false, unsupportedf(SourcePos{}, "%q is not a package-level function", entry.Name)
		}
		return fn, false, nil
	}
	recv := entry.Receiver
	wantPtr := false
	if strings.HasPrefix(recv, "*") {
		wantPtr = true
		recv = strings.TrimPrefix(recv, "*")
	}
	obj := scope.Lookup(recv)
	if obj == nil {
		return nil, false, unsupportedf(SourcePos{}, "receiver type %q not found in package %q", recv, pkg.PkgPath)
	}
	tn, ok := obj.(*types.TypeName)
	if !ok {
		return nil, false, unsupportedf(SourcePos{}, "%q is not a type", recv)
	}
	named, ok := types.Unalias(tn.Type()).(*types.Named)
	if !ok {
		return nil, false, unsupportedf(SourcePos{}, "receiver type %q is not a named type", recv)
	}
	for i := 0; i < named.NumMethods(); i++ {
		m := named.Method(i)
		if m.Name() != entry.Name {
			continue
		}
		if m.Pkg() != pkg.Types {
			continue
		}
		sig, ok := m.Type().(*types.Signature)
		if !ok || sig.Recv() == nil {
			continue
		}
		_, isPtr := sig.Recv().Type().(*types.Pointer)
		if isPtr != wantPtr {
			return nil, false, unsupportedf(SourcePos{}, "method %s.%s has receiver %s, not %q", recv, entry.Name, types.TypeString(sig.Recv().Type(), nil), entry.Receiver)
		}
		return m, wantPtr, nil
	}
	return nil, false, unsupportedf(SourcePos{}, "method %s.%s not found in package %q", entry.Receiver, entry.Name, pkg.PkgPath)
}

func functionIdentity(pkgPath string, obj *types.Func, sig *types.Signature, _ bool) (id, name, recvType string, recvPtr bool, err error) {
	name = obj.Name()
	if sig.Recv() == nil {
		return pkgPath + "." + name, name, "", false, nil
	}
	rt := types.Unalias(sig.Recv().Type())
	if ptr, ok := rt.(*types.Pointer); ok {
		recvPtr = true
		rt = types.Unalias(ptr.Elem())
	}
	named, ok := rt.(*types.Named)
	if !ok || named.Obj() == nil {
		return "", "", "", false, unsupportedf(SourcePos{}, "method %s has unsupported receiver type", name)
	}
	base := named.Obj().Name()
	recvType = base
	if recvPtr {
		recvType = "*" + base
	}
	return pkgPath + "." + base + "." + name, name, recvType, recvPtr, nil
}

func checkPackageErrors(pkg *packages.Package, visited map[*packages.Package]bool) error {
	if pkg == nil || visited[pkg] {
		return nil
	}
	visited[pkg] = true
	if len(pkg.Errors) > 0 {
		return unsupportedf(SourcePos{}, "package %q has load/type errors: %s", pkg.PkgPath, pkg.Errors[0].Error())
	}
	for _, imp := range pkg.Imports {
		if err := checkPackageErrors(imp, visited); err != nil {
			return err
		}
	}
	return nil
}

func validateBuiltinCall(b *ssa.Builtin, common *ssa.CallCommon) error {
	switch b.Name() {
	case "len", "append", "delete", "panic":
		return nil
	case "make", "new":
		// Lowered to MakeSlice/MakeMap/Alloc by go/ssa; a residual call is
		// unusual but harmless to accept only if it never reaches translation.
		return unsupportedf(sourcePosOf(nil, common.Pos()), "builtin %q call is unsupported", b.Name())
	default:
		return unsupportedf(sourcePosOf(nil, common.Pos()), "builtin %q is unsupported", b.Name())
	}
}

func validateStdlibCall(callee *ssa.Function) error {
	obj, ok := callee.Object().(*types.Func)
	if !ok || obj.Pkg() == nil {
		return unsupportedf(SourcePos{}, "external call %q is unsupported", callee.String())
	}
	path := obj.Pkg().Path()
	name := obj.Name()
	switch path {
	case "strings":
		switch name {
		case "TrimSpace", "EqualFold", "HasPrefix", "ToLower", "Contains":
			return nil
		}
	case "slices":
		if name == "Clone" {
			return nil
		}
	}
	return unsupportedf(SourcePos{}, "external/stdlib call %s.%s is unsupported", path, name)
}

func checkAcyclicExceptSelf(graph map[string]map[string]bool) error {
	const (
		white = 0
		gray  = 1
		black = 2
	)
	color := map[string]int{}
	var visit func(string, []string) error
	visit = func(node string, stack []string) error {
		color[node] = gray
		stack = append(stack, node)
		edges := graph[node]
		next := make([]string, 0, len(edges))
		for e := range edges {
			next = append(next, e)
		}
		sort.Strings(next)
		for _, e := range next {
			if e == node {
				continue // direct self recursion handled later
			}
			if color[e] == gray {
				return unsupportedf(SourcePos{}, "mutual recursion cycle %s -> %s is unsupported", strings.Join(stack, " -> "), e)
			}
			if color[e] == white {
				if err := visit(e, stack); err != nil {
					return err
				}
			}
		}
		color[node] = black
		return nil
	}
	nodes := make([]string, 0, len(graph))
	for n := range graph {
		nodes = append(nodes, n)
	}
	sort.Strings(nodes)
	for _, n := range nodes {
		if color[n] == white {
			if err := visit(n, nil); err != nil {
				return err
			}
		}
	}
	return nil
}

func hashSources(pkg *packages.Package) ([]SourceFile, error) {
	seen := map[string]bool{}
	files := make([]string, 0, len(pkg.GoFiles)+len(pkg.CompiledGoFiles))
	for _, f := range pkg.GoFiles {
		if f != "" && !seen[f] {
			seen[f] = true
			files = append(files, f)
		}
	}
	for _, f := range pkg.CompiledGoFiles {
		if f != "" && !seen[f] {
			seen[f] = true
			files = append(files, f)
		}
	}
	sort.Slice(files, func(i, j int) bool {
		bi, bj := filepath.Base(files[i]), filepath.Base(files[j])
		if bi != bj {
			return bi < bj
		}
		return files[i] < files[j]
	})
	if len(files) == 0 {
		return nil, unsupportedf(SourcePos{}, "package %q has no source files", pkg.PkgPath)
	}
	out := make([]SourceFile, 0, len(files))
	seenBase := map[string]bool{}
	for _, f := range files {
		data, err := os.ReadFile(f)
		if err != nil {
			return nil, fmt.Errorf("gosem: read source %q: %w", f, err)
		}
		base := filepath.Base(f)
		if seenBase[base] {
			return nil, unsupportedf(SourcePos{}, "duplicate source base name %q", base)
		}
		seenBase[base] = true
		sum := sha256.Sum256(data)
		out = append(out, SourceFile{Name: base, SHA256: hex.EncodeToString(sum[:]), Path: f})
	}
	return out, nil
}

func sourcePosOf(fset *token.FileSet, pos token.Pos) SourcePos {
	if fset == nil || !pos.IsValid() {
		return SourcePos{}
	}
	p := fset.Position(pos)
	return SourcePos{File: filepath.Base(p.Filename), Line: p.Line, Column: p.Column}
}
