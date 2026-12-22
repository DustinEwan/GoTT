package gosem

import (
	"fmt"
	"go/token"
	"go/types"
	"sort"
	"strings"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
)

type memKeyKind int

const (
	keyAlloc memKeyKind = iota
	keyContainer
)

type memKey struct {
	kind     memKeyKind
	alloc    *ssa.Alloc
	val      ssa.Value // container SSA value
	typeID   TypeID    // pointee type for alloc, container type otherwise
	defBlock *ssa.BasicBlock
}

type pendingControlPhi struct {
	block  *ssa.BasicBlock
	phi    *ssa.Phi
	semID  ValueID
	semBlk *Block
}

type pendingVersionPhi struct {
	keyIdx int
	block  *ssa.BasicBlock
	semID  ValueID
	semBlk *Block
}

type translator struct {
	pkg      *packages.Package
	fset     *token.FileSet
	reg      *typeRegistry
	info     *funcInfo
	fn       *ssa.Function
	allInfos map[*ssa.Function]*funcInfo
	byID     map[string]*funcInfo
	funcIDs  map[string]bool
	sem      *Function

	blockIDs map[*ssa.BasicBlock]BlockID
	ssaByID  map[BlockID]*ssa.BasicBlock
	semBlock map[*ssa.BasicBlock]*Block

	// SSA values mapped to semantic value IDs. Tuple-producing calls/lookups
	// map to their component value IDs in result order.
	semVals map[ssa.Value][]ValueID
	consts  map[string]ValueID
	nextVal int
	nextCst int

	// Compiler-generated array literal allocations used by slice literals and
	// variadic append packing.
	internalArray map[*ssa.Alloc]bool
	arrayLen      map[*ssa.Alloc]int
	arrayAddrs    map[*ssa.IndexAddr]arrayElem
	arrayElems    map[*ssa.Alloc]map[int]ValueID

	// Memory versioning.
	keys           []memKey
	allocKey       map[*ssa.Alloc]int
	containerKey   map[ssa.Value]int
	mutationBlocks map[int]map[*ssa.BasicBlock]bool
	versionPhis    map[int]map[*ssa.BasicBlock]ValueID
	stacks         map[int][]ValueID
	outVersions    map[*ssa.BasicBlock]map[int]ValueID
	fresh          map[ssa.Value]bool
	aliased        map[ssa.Value]bool

	// Current traversal state.
	curBlock  *ssa.BasicBlock
	curSem    *Block
	curPushes map[int]int

	pendingControl  []pendingControlPhi
	pendingVersions []pendingVersionPhi
}

type arrayElem struct {
	alloc *ssa.Alloc
	index int
}

func newTranslator(pkg *packages.Package, reg *typeRegistry, info *funcInfo, all map[*ssa.Function]*funcInfo, byID map[string]*funcInfo, funcIDs map[string]bool) *translator {
	return &translator{
		pkg:            pkg,
		fset:           pkg.Fset,
		reg:            reg,
		info:           info,
		fn:             info.fn,
		allInfos:       all,
		byID:           byID,
		funcIDs:        funcIDs,
		blockIDs:       make(map[*ssa.BasicBlock]BlockID),
		ssaByID:        make(map[BlockID]*ssa.BasicBlock),
		semBlock:       make(map[*ssa.BasicBlock]*Block),
		semVals:        make(map[ssa.Value][]ValueID),
		consts:         make(map[string]ValueID),
		internalArray:  make(map[*ssa.Alloc]bool),
		arrayLen:       make(map[*ssa.Alloc]int),
		arrayAddrs:     make(map[*ssa.IndexAddr]arrayElem),
		arrayElems:     make(map[*ssa.Alloc]map[int]ValueID),
		allocKey:       make(map[*ssa.Alloc]int),
		containerKey:   make(map[ssa.Value]int),
		mutationBlocks: make(map[int]map[*ssa.BasicBlock]bool),
		versionPhis:    make(map[int]map[*ssa.BasicBlock]ValueID),
		stacks:         make(map[int][]ValueID),
		outVersions:    make(map[*ssa.BasicBlock]map[int]ValueID),
		fresh:          make(map[ssa.Value]bool),
		aliased:        make(map[ssa.Value]bool),
	}
}

func (t *translator) pos(p token.Pos) SourcePos {
	return sourcePosOf(t.fset, p)
}

func (t *translator) unsup(p token.Pos, format string, args ...any) error {
	return unsupportedf(t.pos(p), format, args...)
}

func (t *translator) translate() (*Function, error) {
	if len(t.fn.Blocks) == 0 {
		return nil, t.unsup(t.fn.Pos(), "function %s has no blocks", t.fn.String())
	}
	sem := &Function{
		ID:           t.info.id,
		PackagePath:  t.pkg.PkgPath,
		Name:         t.info.name,
		ReceiverType: t.info.recvType,
		Entry:        "b0",
		Source:       t.info.source,
	}
	t.sem = sem

	// Parameters (including explicit receiver for methods).
	usedNames := map[string]bool{}
	ssaParams := t.fn.Params
	for i, p := range ssaParams {
		typeID, err := t.reg.register(p.Type())
		if err != nil {
			return nil, t.wrapTypeErr(p.Pos(), p.Type(), err)
		}
		name := p.Name()
		if name == "" || name == "_" {
			if i == 0 && t.info.recvType != "" {
				name = "recv"
			} else {
				name = fmt.Sprintf("arg%d", i)
			}
		}
		if usedNames[name] {
			name = fmt.Sprintf("%s_%d", name, i)
		}
		usedNames[name] = true
		recv := i == 0 && t.info.recvType != ""
		sem.Params = append(sem.Params, Param{Name: name, Type: typeID, Receiver: recv})
		id := ValueID(fmt.Sprintf("p%d", i))
		sem.Values = append(sem.Values, Value{ID: id, Type: typeID, Kind: ValueParam, ParamIndex: i})
		t.semVals[p] = []ValueID{id}
	}
	sig, ok := t.fn.Signature.Results(), true
	_ = ok
	for i := 0; i < sig.Len(); i++ {
		rt := sig.At(i).Type()
		typeID, err := t.reg.register(rt)
		if err != nil {
			return nil, t.wrapTypeErr(t.fn.Pos(), rt, err)
		}
		sem.Results = append(sem.Results, typeID)
	}

	// Blocks in SSA order.
	for i, b := range t.fn.Blocks {
		id := BlockID(fmt.Sprintf("b%d", i))
		t.blockIDs[b] = id
		t.ssaByID[id] = b
		sb := &Block{ID: id, Source: t.pos(blockPos(b))}
		t.semBlock[b] = sb
		sem.Blocks = append(sem.Blocks, *sb)
	}
	// Rebuild pointers into sem.Blocks after slicing is stable.
	for _, b := range t.fn.Blocks {
		id := t.blockIDs[b]
		sb := &sem.Blocks[indexOfBlock(sem, id)]
		t.semBlock[b] = sb
	}

	// Pre-scan compiler-generated array literals and reject unsupported arrays.
	for _, b := range t.fn.Blocks {
		for _, instr := range b.Instrs {
			alloc, ok := instr.(*ssa.Alloc)
			if !ok {
				continue
			}
			ptr, ok := types.Unalias(alloc.Type()).(*types.Pointer)
			if !ok {
				continue
			}
			arr, ok := types.Unalias(ptr.Elem()).(*types.Array)
			if !ok {
				continue
			}
			switch alloc.Comment {
			case "slicelit", "varargs", "makeslice":
				t.internalArray[alloc] = true
				t.arrayLen[alloc] = int(arr.Len())
				t.arrayElems[alloc] = make(map[int]ValueID)
			default:
				return nil, t.unsup(alloc.Pos(), "array allocation is unsupported except slice/varargs composite literals and constant make")
			}
		}
	}

	if err := t.buildKeys(); err != nil {
		return nil, err
	}
	if err := t.computeFreshnessAndAliases(); err != nil {
		return nil, err
	}
	if err := t.buildControlPhis(); err != nil {
		return nil, err
	}
	if err := t.buildVersionPhis(); err != nil {
		return nil, err
	}

	// Introduce container param versions.
	for i := range t.fn.Params {
		p := t.fn.Params[i]
		if idx, ok := t.containerKey[p]; ok {
			t.stacks[idx] = append(t.stacks[idx], t.semVals[p][0])
		}
	}

	translated := 0
	if err := t.translateBlock(t.fn.Blocks[0], &translated); err != nil {
		return nil, err
	}
	if translated != len(t.fn.Blocks) {
		return nil, t.unsup(t.fn.Pos(), "unreachable SSA blocks are unsupported")
	}
	if err := t.fillPhiInputs(); err != nil {
		return nil, err
	}
	// Refresh sem.Blocks copy and ensure block content is in sem.
	for i := range sem.Blocks {
		id := sem.Blocks[i].ID
		b := t.ssaByID[id]
		if b != nil {
			sem.Blocks[i] = *t.semBlock[b]
		}
	}
	return sem, nil
}

func blockPos(b *ssa.BasicBlock) token.Pos {
	if b == nil {
		return token.NoPos
	}
	for _, ins := range b.Instrs {
		if p := ins.Pos(); p.IsValid() {
			return p
		}
	}
	return token.NoPos
}

func indexOfBlock(m *Function, id BlockID) int {
	for i := range m.Blocks {
		if m.Blocks[i].ID == id {
			return i
		}
	}
	return -1
}

func (t *translator) wrapTypeErr(p token.Pos, typ types.Type, err error) error {
	if err == nil {
		return nil
	}
	return unsupportedf(t.pos(p), "%v (Go type %s)", err, types.TypeString(typ, nil))
}

func (t *translator) typeIDOf(typ types.Type, p token.Pos) (TypeID, error) {
	id, err := t.reg.register(typ)
	if err != nil {
		return "", t.wrapTypeErr(p, typ, err)
	}
	return id, nil
}

func (t *translator) newValue(typeID TypeID, kind ValueKind) ValueID {
	id := ValueID(fmt.Sprintf("v%d", t.nextVal))
	t.nextVal++
	t.sem.Values = append(t.sem.Values, Value{ID: id, Type: typeID, Kind: kind})
	return id
}

func (t *translator) newResult(typeID TypeID) ValueID {
	return t.newValue(typeID, ValueResult)
}

func (t *translator) newPhi(typeID TypeID) ValueID {
	return t.newValue(typeID, ValuePhi)
}

func (t *translator) emit(sb *Block, ins Instr) {
	sb.Instrs = append(sb.Instrs, ins)
}

func (t *translator) pushVersion(keyIdx int, value ValueID) {
	t.stacks[keyIdx] = append(t.stacks[keyIdx], value)
	if t.curPushes != nil {
		t.curPushes[keyIdx]++
	}
}

func (t *translator) currentVersion(keyIdx int, pos token.Pos) (ValueID, error) {
	st := t.stacks[keyIdx]
	if len(st) == 0 {
		return "", t.unsup(pos, "internal: memory key %d has no active version", keyIdx)
	}
	return st[len(st)-1], nil
}

func (t *translator) buildKeys() error {
	// Parameter container keys.
	for _, p := range t.fn.Params {
		if t.isContainerType(p.Type()) {
			typeID, err := t.typeIDOf(p.Type(), p.Pos())
			if err != nil {
				return err
			}
			idx := len(t.keys)
			t.keys = append(t.keys, memKey{kind: keyContainer, val: p, typeID: typeID, defBlock: t.fn.Blocks[0]})
			t.containerKey[p] = idx
		}
	}
	// Alloc keys and value container keys in deterministic block/instruction order.
	for _, b := range t.fn.Blocks {
		for _, instr := range b.Instrs {
			if alloc, ok := instr.(*ssa.Alloc); ok {
				if t.internalArray[alloc] {
					continue
				}
				ptr, ok := types.Unalias(alloc.Type()).(*types.Pointer)
				if !ok {
					return t.unsup(alloc.Pos(), "allocation of non-pointer type is unsupported")
				}
				elem := types.Unalias(ptr.Elem())
				if _, isArr := elem.(*types.Array); isArr {
					return t.unsup(alloc.Pos(), "array values are unsupported")
				}
				if _, isPtr := elem.(*types.Pointer); isPtr {
					return t.unsup(alloc.Pos(), "pointer-valued local variables / pointer aliasing are unsupported")
				}
				typeID, err := t.typeIDOf(elem, alloc.Pos())
				if err != nil {
					return err
				}
				idx := len(t.keys)
				t.keys = append(t.keys, memKey{kind: keyAlloc, alloc: alloc, typeID: typeID, defBlock: b})
				t.allocKey[alloc] = idx
			}
			if v, ok := instr.(ssa.Value); ok && v.Type() != nil && t.isContainerType(v.Type()) {
				if _, dup := t.containerKey[v]; dup {
					continue
				}
				typeID, err := t.typeIDOf(v.Type(), instr.Pos())
				if err != nil {
					return err
				}
				idx := len(t.keys)
				t.keys = append(t.keys, memKey{kind: keyContainer, val: v, typeID: typeID, defBlock: b})
				t.containerKey[v] = idx
			}
		}
	}
	return nil
}

func (t *translator) isContainerType(typ types.Type) bool {
	if typ == nil {
		return false
	}
	u := types.Unalias(typ).Underlying()
	switch u.(type) {
	case *types.Slice, *types.Map:
		return true
	default:
		return false
	}
}

func (t *translator) addMutation(keyIdx int, b *ssa.BasicBlock) {
	if keyIdx < 0 {
		return
	}
	m := t.mutationBlocks[keyIdx]
	if m == nil {
		m = make(map[*ssa.BasicBlock]bool)
		t.mutationBlocks[keyIdx] = m
	}
	m[b] = true
}

func (t *translator) computeFreshnessAndAliases() error {
	// Alias scan: storing a container value into memory/another container can
	// create aliasing that our functional versioning cannot safely mutate.
	for _, b := range t.fn.Blocks {
		for _, instr := range b.Instrs {
			switch ins := instr.(type) {
			case *ssa.Store:
				if ins.Val != nil && t.isContainerType(ins.Val.Type()) {
					t.aliased[ins.Val] = true
				}
				// Record mutation of alloc or slice roots.
				root, ok := t.storeRoot(ins.Addr)
				if !ok {
					continue
				}
				switch root.kind {
				case rootAlloc:
					if idx, ok := t.allocKey[root.alloc]; ok {
						t.addMutation(idx, b)
					}
				case rootSlice:
					if idx, ok := t.containerKey[root.slice]; ok {
						t.addMutation(idx, b)
					}
				case rootInternalArray:
					// literal initialization, not a memory mutation
				}
			case *ssa.MapUpdate:
				if ins.Map != nil {
					if idx, ok := t.containerKey[ins.Map]; ok {
						t.addMutation(idx, b)
					}
				}
				if ins.Value != nil && t.isContainerType(ins.Value.Type()) {
					t.aliased[ins.Value] = true
				}
			case *ssa.Call:
				if builtin, ok := ins.Call.Value.(*ssa.Builtin); ok && builtin.Name() == "delete" && len(ins.Call.Args) >= 1 {
					if idx, ok := t.containerKey[ins.Call.Args[0]]; ok {
						t.addMutation(idx, b)
					}
				}
			}
		}
	}

	// Freshness fixpoint for container-typed SSA values.
	fresh := make(map[ssa.Value]bool)
	for v := range t.containerKey {
		// Greatest fixpoint starts true for phis/append cycles and is refined
		// monotonically downward below.
		fresh[v] = true
	}
	eval := func(v ssa.Value) bool {
		if v == nil {
			return false
		}
		switch x := v.(type) {
		case *ssa.Const:
			return x.IsNil()
		case *ssa.Parameter:
			return false
		case *ssa.MakeMap, *ssa.MakeSlice:
			return true
		case *ssa.Slice:
			if alloc, ok := x.X.(*ssa.Alloc); ok && t.internalArray[alloc] {
				return true
			}
			return false
		case *ssa.Phi:
			val, ok := fresh[x]
			return ok && val
		case *ssa.Call:
			if builtin, ok := x.Call.Value.(*ssa.Builtin); ok {
				// Append may retain/alias the base storage, so it is never a
				// fresh mutation target; clones are fresh copies.
				_ = builtin
				return false
			}
			callee := x.Call.StaticCallee()
			if callee != nil {
				if obj, ok := callee.Object().(*types.Func); ok && obj.Pkg() != nil {
					if obj.Pkg().Path() == "slices" && obj.Name() == "Clone" {
						return true
					}
				}
			}
			return false
		case *ssa.Convert:
			// A conversion preserves storage/aliasing, so it is not a fresh copy.
			return false
		case *ssa.UnOp:
			// Dereference/load can alias input storage; do not treat as fresh.
			return false
		case *ssa.Extract:
			return false
		default:
			return false
		}
	}
	changed := true
	iters := 0
	for changed && iters < 10000 {
		changed = false
		iters++
		for v := range t.containerKey {
			nv := eval(v)
			if fresh[v] != nv {
				fresh[v] = nv
				changed = true
			}
		}
	}
	t.fresh = fresh
	return nil
}

func evalFreshArg(v ssa.Value, fresh map[ssa.Value]bool) bool {
	if c, ok := v.(*ssa.Const); ok {
		return c.IsNil()
	}
	val, ok := fresh[v]
	return ok && val
}

type storeRootKind int

const (
	rootUnknown storeRootKind = iota
	rootAlloc
	rootSlice
	rootInternalArray
	rootPointer
)

type storeRootInfo struct {
	kind  storeRootKind
	alloc *ssa.Alloc
	slice ssa.Value
}

func (t *translator) storeRoot(addr ssa.Value) (storeRootInfo, bool) {
	if addr == nil {
		return storeRootInfo{}, false
	}
	switch a := addr.(type) {
	case *ssa.Alloc:
		if t.internalArray[a] {
			return storeRootInfo{kind: rootInternalArray, alloc: a}, true
		}
		return storeRootInfo{kind: rootAlloc, alloc: a}, true
	case *ssa.FieldAddr:
		switch base := a.X.(type) {
		case *ssa.Alloc:
			if t.internalArray[base] {
				return storeRootInfo{kind: rootInternalArray, alloc: base}, true
			}
			return storeRootInfo{kind: rootAlloc, alloc: base}, true
		}
		if _, ok := t.storeRoot(a.X); ok {
			r, _ := t.storeRoot(a.X)
			return r, true
		}
		return storeRootInfo{kind: rootPointer}, true
	case *ssa.IndexAddr:
		if alloc, ok := a.X.(*ssa.Alloc); ok && t.internalArray[alloc] {
			return storeRootInfo{kind: rootInternalArray, alloc: alloc}, true
		}
		if t.isContainerType(a.X.Type()) && t.underlyingKind(a.X.Type()) == KindSlice {
			return storeRootInfo{kind: rootSlice, slice: a.X}, true
		}
		return storeRootInfo{kind: rootPointer}, true
	case *ssa.Parameter:
		return storeRootInfo{kind: rootPointer}, true
	case *ssa.UnOp:
		return storeRootInfo{kind: rootPointer}, true
	case *ssa.Phi:
		return storeRootInfo{kind: rootPointer}, true
	case *ssa.Call:
		return storeRootInfo{kind: rootPointer}, true
	case *ssa.Convert:
		return t.storeRoot(a.X)
	default:
		return storeRootInfo{kind: rootPointer}, true
	}
}

func (t *translator) underlyingKind(typ types.Type) TypeKind {
	if typ == nil {
		return ""
	}
	u := types.Unalias(typ).Underlying()
	switch u.(type) {
	case *types.Basic:
		b := u.(*types.Basic)
		switch b.Kind() {
		case types.Bool:
			return KindBool
		case types.String:
			return KindString
		case types.Int, types.Int64:
			return KindInt
		default:
			return ""
		}
	case *types.Struct:
		return KindStruct
	case *types.Pointer:
		return KindPointer
	case *types.Slice:
		return KindSlice
	case *types.Map:
		return KindMap
	default:
		return ""
	}
}

func (t *translator) buildControlPhis() error {
	for _, b := range t.fn.Blocks {
		for _, instr := range b.Instrs {
			phi, ok := instr.(*ssa.Phi)
			if !ok {
				continue
			}
			typeID, err := t.typeIDOf(phi.Type(), phi.Pos())
			if err != nil {
				return err
			}
			id := t.newPhi(typeID)
			semID := id
			sb := t.semBlock[b]
			sb.Phis = append(sb.Phis, Instr{Kind: OpPhi, Results: []ValueID{id}, Source: t.pos(phi.Pos())})
			t.semVals[phi] = []ValueID{id}
			t.pendingControl = append(t.pendingControl, pendingControlPhi{block: b, phi: phi, semID: semID, semBlk: sb})
		}
	}
	return nil
}

func (t *translator) dominanceFrontier() map[*ssa.BasicBlock]map[*ssa.BasicBlock]bool {
	df := make(map[*ssa.BasicBlock]map[*ssa.BasicBlock]bool)
	for _, b := range t.fn.Blocks {
		if len(b.Preds) < 2 {
			continue
		}
		idom := b.Idom()
		for _, p := range b.Preds {
			for runner := p; runner != nil && runner != idom; runner = runner.Idom() {
				m := df[runner]
				if m == nil {
					m = make(map[*ssa.BasicBlock]bool)
					df[runner] = m
				}
				m[b] = true
			}
		}
	}
	return df
}

func (t *translator) buildVersionPhis() error {
	df := t.dominanceFrontier()
	for idx := range t.keys {
		key := &t.keys[idx]
		muts := t.mutationBlocks[idx]
		if len(muts) == 0 {
			continue
		}
		if key.defBlock == nil {
			return t.unsup(t.fn.Pos(), "internal: memory key has no defining block")
		}
		// Standard iterated dominance frontier with liveness restriction to
		// blocks dominated by the key's definition.
		phiBlocks := make(map[*ssa.BasicBlock]bool)
		inWork := make(map[*ssa.BasicBlock]bool)
		work := make([]*ssa.BasicBlock, 0, len(muts))
		mutList := make([]*ssa.BasicBlock, 0, len(muts))
		for b := range muts {
			mutList = append(mutList, b)
		}
		sort.Slice(mutList, func(i, j int) bool { return mutList[i].Index < mutList[j].Index })
		for _, b := range mutList {
			work = append(work, b)
			inWork[b] = true
		}
		for len(work) > 0 {
			b := work[0]
			work = work[1:]
			for d := range df[b] {
				if !key.defBlock.Dominates(d) {
					continue
				}
				if d == key.defBlock {
					return t.unsup(t.fn.Pos(), "mutation of loop-header container value is unsupported")
				}
				if !phiBlocks[d] {
					phiBlocks[d] = true
					if !inWork[d] {
						inWork[d] = true
						work = append(work, d)
					}
				}
			}
		}
		blocks := make([]*ssa.BasicBlock, 0, len(phiBlocks))
		for b := range phiBlocks {
			blocks = append(blocks, b)
		}
		sort.Slice(blocks, func(i, j int) bool { return blocks[i].Index < blocks[j].Index })
		for _, b := range blocks {
			if key.kind == keyContainer {
				// A control phi result is the initial version defined at block
				// entry; versioning that same block is ambiguous.
				for _, instr := range b.Instrs {
					if phi, ok := instr.(*ssa.Phi); ok && phi == key.val {
						return t.unsup(phi.Pos(), "mutation of loop-carried container phi is unsupported")
					}
				}
			}
			id := t.newPhi(key.typeID)
			sb := t.semBlock[b]
			sb.Phis = append(sb.Phis, Instr{Kind: OpPhi, Results: []ValueID{id}, Source: t.pos(blockPos(b))})
			if t.versionPhis[idx] == nil {
				t.versionPhis[idx] = make(map[*ssa.BasicBlock]ValueID)
			}
			t.versionPhis[idx][b] = id
			t.pendingVersions = append(t.pendingVersions, pendingVersionPhi{keyIdx: idx, block: b, semID: id, semBlk: sb})
		}
	}
	return nil
}

func (t *translator) translateBlock(b *ssa.BasicBlock, translated *int) error {
	*translated++
	t.curBlock = b
	t.curSem = t.semBlock[b]
	parentPushes := t.curPushes
	pushes := make(map[int]int)
	t.curPushes = pushes

	// Push version phis at block entry in key order.
	keyIdxs := make([]int, 0, len(t.versionPhis))
	for idx := range t.versionPhis {
		if _, ok := t.versionPhis[idx][b]; ok {
			keyIdxs = append(keyIdxs, idx)
		}
	}
	sort.Ints(keyIdxs)
	for _, idx := range keyIdxs {
		t.pushVersion(idx, t.versionPhis[idx][b])
	}
	// Push initial versions for container-typed control phis defined here.
	for _, instr := range b.Instrs {
		phi, ok := instr.(*ssa.Phi)
		if !ok {
			break
		}
		if idx, ok := t.containerKey[phi]; ok {
			t.pushVersion(idx, t.semVals[phi][0])
		}
	}

	limit := len(b.Instrs)
	if limit > 0 {
		limit-- // last instruction is the terminator
	}
	for _, instr := range b.Instrs[:limit] {
		if _, ok := instr.(*ssa.Phi); ok {
			continue
		}
		if _, ok := instr.(*ssa.DebugRef); ok {
			continue
		}
		if err := t.translateInstr(b, t.curSem, instr); err != nil {
			return err
		}
	}
	if err := t.translateTerminator(b, t.curSem); err != nil {
		return err
	}
	// Record current version of every active key at block exit.
	out := make(map[int]ValueID)
	for idx, st := range t.stacks {
		if len(st) > 0 {
			out[idx] = st[len(st)-1]
		}
	}
	t.outVersions[b] = out

	children := append([]*ssa.BasicBlock(nil), b.Dominees()...)
	sort.Slice(children, func(i, j int) bool { return children[i].Index < children[j].Index })
	for _, child := range children {
		if err := t.translateBlock(child, translated); err != nil {
			return err
		}
	}

	// Pop definitions/mutations made in this block after all dominated
	// children have been processed.
	for idx, count := range pushes {
		st := t.stacks[idx]
		if count > len(st) {
			return t.unsup(blockPos(b), "internal: version stack underflow")
		}
		t.stacks[idx] = st[:len(st)-count]
	}
	t.curBlock = nil
	t.curSem = nil
	t.curPushes = parentPushes
	return nil
}

func (t *translator) fillPhiInputs() error {
	// Control phis.
	for _, pc := range t.pendingControl {
		if t.semVals[pc.phi] == nil || len(t.semVals[pc.phi]) != 1 {
			return t.unsup(pc.phi.Pos(), "internal: missing phi value")
		}
		inputs := make([]PhiInput, 0, len(pc.block.Preds))
		seen := map[BlockID]bool{}
		for i, pred := range pc.block.Preds {
			if i >= len(pc.phi.Edges) {
				return t.unsup(pc.phi.Pos(), "internal: malformed phi edge list")
			}
			pbID := t.blockIDs[pred]
			if seen[pbID] {
				return t.unsup(pc.phi.Pos(), "duplicate predecessor edge for phi is unsupported")
			}
			seen[pbID] = true
			valID, err := t.phiEdgeValue(pred, pc.phi.Edges[i], pc.phi.Pos())
			if err != nil {
				return err
			}
			inputs = append(inputs, PhiInput{Block: pbID, Value: valID})
		}
		sort.Slice(inputs, func(i, j int) bool { return inputs[i].Block < inputs[j].Block })
		blk := t.semBlock[pc.block]
		// Find the phi instruction placeholder.
		found := false
		for i := range blk.Phis {
			if len(blk.Phis[i].Results) == 1 && blk.Phis[i].Results[0] == pc.semID {
				blk.Phis[i].PhiInputs = inputs
				found = true
				break
			}
		}
		if !found {
			return t.unsup(pc.phi.Pos(), "internal: phi placeholder missing")
		}
	}
	// Version phis.
	for _, pv := range t.pendingVersions {
		inputs := make([]PhiInput, 0, len(pv.block.Preds))
		seen := map[BlockID]bool{}
		for _, pred := range pv.block.Preds {
			pbID := t.blockIDs[pred]
			if seen[pbID] {
				return t.unsup(blockPos(pv.block), "duplicate predecessor edge for version phi is unsupported")
			}
			seen[pbID] = true
			out := t.outVersions[pred]
			valID, ok := out[pv.keyIdx]
			if !ok {
				return t.unsup(blockPos(pv.block), "internal: key %d is not active at predecessor %s of version phi", pv.keyIdx, pbID)
			}
			inputs = append(inputs, PhiInput{Block: pbID, Value: valID})
		}
		sort.Slice(inputs, func(i, j int) bool { return inputs[i].Block < inputs[j].Block })
		blk := t.semBlock[pv.block]
		found := false
		for i := range blk.Phis {
			if len(blk.Phis[i].Results) == 1 && blk.Phis[i].Results[0] == pv.semID {
				blk.Phis[i].PhiInputs = inputs
				found = true
				break
			}
		}
		if !found {
			return t.unsup(blockPos(pv.block), "internal: version phi placeholder missing")
		}
	}
	return nil
}

func (t *translator) phiEdgeValue(pred *ssa.BasicBlock, v ssa.Value, p token.Pos) (ValueID, error) {
	if c, ok := v.(*ssa.Const); ok {
		return t.constValue(c, p)
	}
	if idx, ok := t.containerKey[v]; ok {
		out := t.outVersions[pred]
		val, ok := out[idx]
		if !ok {
			return "", t.unsup(p, "container phi operand is not active on predecessor %s", t.blockIDs[pred])
		}
		return val, nil
	}
	if alloc, ok := v.(*ssa.Alloc); ok {
		if t.internalArray[alloc] {
			return "", t.unsup(p, "array literal pointer cannot be a phi operand")
		}
		idx, ok := t.allocKey[alloc]
		if !ok {
			return "", t.unsup(p, "unknown allocation in phi operand")
		}
		out := t.outVersions[pred]
		cur, ok := out[idx]
		if !ok {
			return "", t.unsup(p, "allocation is not active on predecessor %s", t.blockIDs[pred])
		}
		ptrType, err := t.typeIDOf(alloc.Type(), p)
		if err != nil {
			return "", err
		}
		res := t.newResult(ptrType)
		predBlk := t.semBlock[pred]
		ptrInstr := Instr{Kind: OpPointer, Args: []ValueID{cur}, Results: []ValueID{res}, Source: t.pos(p)}
		// Insert before the predecessor terminator: semantic Instrs are stored
		// before Term, so appending to Instrs is still before the terminator.
		predBlk.Instrs = append(predBlk.Instrs, ptrInstr)
		return res, nil
	}
	vals, ok := t.semVals[v]
	if !ok || len(vals) != 1 {
		return "", t.unsup(p, "phi operand %s is not a supported single semantic value", v.String())
	}
	return vals[0], nil
}

func constKey(typeID TypeID, c *Const) string {
	return fmt.Sprintf("%s|%s|%t|%d|%s", typeID, c.Kind, c.Bool, c.Int, c.String)
}

func (t *translator) constValue(c *ssa.Const, p token.Pos) (ValueID, error) {
	if c == nil {
		return "", t.unsup(p, "nil constant")
	}
	typ := c.Type()
	var typeID TypeID
	var err error
	if typ == nil {
		return "", t.unsup(p, "untyped nil constant without context")
	}
	// Untyped basic constants receive their default builtin type.
	if b, ok := types.Unalias(typ).(*types.Basic); ok {
		switch b.Kind() {
		case types.UntypedBool:
			typeID = TypeBool
		case types.UntypedString:
			typeID = TypeString
		case types.UntypedInt, types.UntypedRune:
			typeID = TypeInt64
		default:
			typeID, err = t.typeIDOf(typ, p)
			if err != nil {
				return "", err
			}
		}
	} else {
		typeID, err = t.typeIDOf(typ, p)
		if err != nil {
			return "", err
		}
	}
	def := t.reg.def(typeID)
	if def == nil {
		return "", t.unsup(p, "unknown constant type %s", typeID)
	}
	var payload Const
	if c.IsNil() {
		u, err := t.reg.underlying(typeID)
		if err != nil {
			return "", t.unsup(p, "%v", err)
		}
		switch u.Kind {
		case KindPointer, KindSlice, KindMap:
		default:
			return "", t.unsup(p, "nil constant has unsupported type %s", typeID)
		}
		payload.Kind = ConstNil
	} else if c.Value == nil {
		// go/ssa represents the zero value of a (named) struct as a nil
		// constant payload that is not the nil pointer/slice/map marker.
		u, err := t.reg.underlying(typeID)
		if err != nil {
			return "", t.unsup(p, "%v", err)
		}
		if u.Kind != KindStruct {
			return "", t.unsup(p, "zero constant has unsupported type %s", typeID)
		}
		payload.Kind = ConstZero
	} else {
		u, err := t.reg.underlying(typeID)
		if err != nil {
			return "", t.unsup(p, "%v", err)
		}
		switch u.Kind {
		case KindBool:
			if c.Value == nil {
				return "", t.unsup(p, "malformed bool constant")
			}
			payload.Kind = ConstBool
			payload.Bool = c.Value.String() == "true"
		case KindString:
			if c.Value == nil {
				return "", t.unsup(p, "malformed string constant")
			}
			payload.Kind = ConstString
			payload.String = constStringVal(c)
		case KindInt:
			iv, ok := constInt64Val(c)
			if !ok {
				return "", t.unsup(p, "integer constant does not fit signed 64-bit range")
			}
			payload.Kind = ConstInt
			payload.Int = iv
		default:
			return "", t.unsup(p, "non-nil constant of type %s is unsupported", typeID)
		}
	}
	key := constKey(typeID, &payload)
	if id, ok := t.consts[key]; ok {
		return id, nil
	}
	id := ValueID(fmt.Sprintf("c%d", t.nextCst))
	t.nextCst++
	cp := payload
	t.sem.Values = append(t.sem.Values, Value{ID: id, Type: typeID, Kind: ValueConst, Const: &cp})
	t.consts[key] = id
	return id, nil
}

func (t *translator) valueForUse(v ssa.Value, p token.Pos) (ValueID, error) {
	if v == nil {
		return "", t.unsup(p, "nil operand")
	}
	if c, ok := v.(*ssa.Const); ok {
		return t.constValue(c, p)
	}
	if idx, ok := t.containerKey[v]; ok {
		return t.currentVersion(idx, p)
	}
	if alloc, ok := v.(*ssa.Alloc); ok {
		if t.internalArray[alloc] {
			return "", t.unsup(p, "raw array literal pointer is unsupported as a value")
		}
		idx, ok := t.allocKey[alloc]
		if !ok {
			return "", t.unsup(p, "unknown allocation")
		}
		cur, err := t.currentVersion(idx, p)
		if err != nil {
			return "", err
		}
		ptrType, err := t.typeIDOf(alloc.Type(), p)
		if err != nil {
			return "", err
		}
		res := t.newResult(ptrType)
		t.emit(t.curSem, Instr{Kind: OpPointer, Args: []ValueID{cur}, Results: []ValueID{res}, Source: t.pos(p)})
		return res, nil
	}
	switch v.(type) {
	case *ssa.Global:
		return "", t.unsup(p, "package-level global variables are unsupported")
	case *ssa.Function, *ssa.Builtin, *ssa.MakeClosure, *ssa.FreeVar:
		return "", t.unsup(p, "function values and closures are unsupported")
	case *ssa.FieldAddr, *ssa.IndexAddr:
		return "", t.unsup(p, "address values may only be used for supported loads/stores; pointer escaping/aliasing is unsupported")
	}
	vals, ok := t.semVals[v]
	if !ok {
		return "", t.unsup(p, "unsupported or unlowered SSA value %s", v.String())
	}
	if len(vals) != 1 {
		return "", t.unsup(p, "multi-result value used as a single operand")
	}
	return vals[0], nil
}

func (t *translator) mapValueForUse(v ssa.Value, p token.Pos) (ValueID, error) {
	if c, ok := v.(*ssa.Const); ok {
		if !c.IsNil() {
			return "", t.unsup(p, "non-nil constant of map type")
		}
		return t.constValue(c, p)
	}
	if idx, ok := t.containerKey[v]; ok {
		return t.currentVersion(idx, p)
	}
	return t.valueForUse(v, p)
}

func (t *translator) sliceValueForUse(v ssa.Value, p token.Pos) (ValueID, error) {
	return t.mapValueForUse(v, p)
}

func (t *translator) requireFresh(v ssa.Value, p token.Pos) error {
	if v == nil {
		return t.unsup(p, "mutation of nil target")
	}
	if _, isConst := v.(*ssa.Const); isConst {
		return nil
	}
	if _, ok := v.(*ssa.Parameter); ok {
		return t.unsup(p, "mutation of caller-owned parameter aliases input storage")
	}
	if t.aliased[v] {
		return t.unsup(p, "mutation of an aliased/stored container value is unsupported")
	}
	if !t.fresh[v] {
		return t.unsup(p, "mutation requires a fresh local value (make, composite literal, or slices.Clone)")
	}
	return nil
}

func (t *translator) sourceText(v ssa.Value) string {
	if v == nil {
		return "<nil>"
	}
	return v.String()
}

func (t *translator) translateInstr(b *ssa.BasicBlock, sb *Block, instr ssa.Instruction) error {
	if err := t.translateInstrImpl(b, sb, instr); err != nil {
		return err
	}
	// Any container-typed SSA value result defines the initial version of its
	// container memory key (mutations push later versions explicitly).
	if v, ok := instr.(ssa.Value); ok && v.Type() != nil && t.isContainerType(v.Type()) {
		if idx, ok := t.containerKey[v]; ok {
			if vals := t.semVals[v]; len(vals) == 1 {
				t.pushVersion(idx, vals[0])
			}
		}
	}
	return nil
}

func (t *translator) translateTerminator(b *ssa.BasicBlock, sb *Block) error {
	term := b.Instrs[len(b.Instrs)-1]
	switch ins := term.(type) {
	case *ssa.If:
		cond, err := t.valueForUse(ins.Cond, ins.Pos())
		if err != nil {
			return err
		}
		if condType, ok := t.semValueType(cond); !ok || !t.reg.isBool(condType) {
			return t.unsup(ins.Pos(), "branch condition is not bool")
		}
		if len(b.Succs) != 2 {
			return t.unsup(ins.Pos(), "malformed If terminator")
		}
		sb.Term = Terminator{
			Kind:    TermBranch,
			Cond:    cond,
			IfTrue:  t.blockIDs[b.Succs[0]],
			IfFalse: t.blockIDs[b.Succs[1]],
			Source:  t.pos(ins.Pos()),
		}
	case *ssa.Jump:
		if len(b.Succs) != 1 {
			return t.unsup(ins.Pos(), "malformed Jump terminator")
		}
		sb.Term = Terminator{Kind: TermJump, Target: t.blockIDs[b.Succs[0]], Source: t.pos(ins.Pos())}
	case *ssa.Return:
		if len(ins.Results) != len(t.sem.Results) {
			return t.unsup(ins.Pos(), "return arity mismatch")
		}
		res := make([]ValueID, 0, len(ins.Results))
		for _, r := range ins.Results {
			id, err := t.valueForUse(r, ins.Pos())
			if err != nil {
				return err
			}
			tid, _ := t.semValueType(id)
			if len(t.sem.Results) > 0 && tid != "" {
				// Types must be identical because semantic IR is explicitly typed.
				expected := t.sem.Results[len(res)]
				if tid != expected {
					// Named/basic identities are exact TypeIDs; conversion is required in Go.
					return t.unsup(ins.Pos(), "return value type %s does not match declared result type %s", tid, expected)
				}
			}
			res = append(res, id)
		}
		sb.Term = Terminator{Kind: TermReturn, Results: res, Source: t.pos(ins.Pos())}
	case *ssa.Panic:
		sb.Term = Terminator{Kind: TermPanic, Source: t.pos(ins.Pos())}
	default:
		return t.unsup(term.Pos(), "unsupported terminator %T", term)
	}
	return nil
}

func (t *translator) semValueType(id ValueID) (TypeID, bool) {
	for i := range t.sem.Values {
		if t.sem.Values[i].ID == id {
			return t.sem.Values[i].Type, true
		}
	}
	return "", false
}

func constStringVal(c *ssa.Const) string {
	if c.Value == nil {
		return ""
	}
	s := c.Value.ExactString()
	// exactString for string constants is quoted; use the go/constant value
	// string payload through c.Value.String() fallback is not byte-faithful.
	// Callers use go/constant.StringVal below via helper to avoid this path.
	_ = s
	return rawStringConst(c)
}

func constInt64Val(c *ssa.Const) (int64, bool) {
	if c == nil || c.Value == nil {
		return 0, false
	}
	v, ok := constantInt64(c)
	return v, ok
}

func functionSourceName(f *funcInfo) string {
	if f == nil {
		return ""
	}
	var b strings.Builder
	b.WriteString(f.name)
	if f.recvType != "" {
		return strings.TrimPrefix(f.recvType, "*") + "." + f.name
	}
	return b.String()
}
