package leanlower

import (
	"sort"
	"strings"

	"github.com/DustinEwan/GoTT/internal/gosem"
)

type instrWrap struct {
	bind   bool
	expr   string
	binder string
}

type loopCtx struct {
	header   gosem.BlockID
	fuelName string
}

type funcGen struct {
	g           *generator
	fn          *gosem.Function
	isEntry     bool
	resultType  string
	valIndex    map[gosem.ValueID]int
	valByIndex  []gosem.Value
	valTypes    map[gosem.ValueID]gosem.TypeID
	consts      map[gosem.ValueID]*gosem.Const
	blocks      map[gosem.BlockID]*gosem.Block
	blockOrder  map[gosem.BlockID]int
	blockList   []gosem.BlockID
	succs       map[gosem.BlockID][]gosem.BlockID
	preds       map[gosem.BlockID][]gosem.BlockID
	loops       map[gosem.BlockID]*gosem.LoopInfo
	loopOwner   map[gosem.BlockID]gosem.BlockID
	reachable   map[gosem.BlockID]bool
	liveIn      map[gosem.BlockID]map[gosem.ValueID]bool
	liveInList  map[gosem.BlockID][]gosem.ValueID
	recName     string
	wrapperName string
	fuelName    string
	tempCounter int
}

func (g *generator) newFuncGen(fn *gosem.Function) (*funcGen, error) {
	rt, err := g.resultType(fn.Results)
	if err != nil {
		return nil, err
	}
	fg := &funcGen{
		g:          g,
		fn:         fn,
		resultType: rt,
		valIndex:   make(map[gosem.ValueID]int, len(fn.Values)),
		valTypes:   make(map[gosem.ValueID]gosem.TypeID, len(fn.Values)),
		consts:     make(map[gosem.ValueID]*gosem.Const),
		blocks:     make(map[gosem.BlockID]*gosem.Block, len(fn.Blocks)),
		blockOrder: make(map[gosem.BlockID]int, len(fn.Blocks)),
		succs:      make(map[gosem.BlockID][]gosem.BlockID, len(fn.Blocks)),
		preds:      make(map[gosem.BlockID][]gosem.BlockID, len(fn.Blocks)),
		loops:      make(map[gosem.BlockID]*gosem.LoopInfo),
		loopOwner:  make(map[gosem.BlockID]gosem.BlockID),
		liveIn:     make(map[gosem.BlockID]map[gosem.ValueID]bool, len(fn.Blocks)),
		liveInList: make(map[gosem.BlockID][]gosem.ValueID, len(fn.Blocks)),
		fuelName:   "_fuel",
	}
	fg.isEntry = fn.ID == g.mod.Entry
	fg.wrapperName = g.fnNames[fn.ID]
	fg.recName = g.fnRecNames[fn.ID]
	for i := range fn.Values {
		v := &fn.Values[i]
		if _, dup := fg.valIndex[v.ID]; dup {
			return nil, unsupportedf("duplicate value %q in %s", v.ID, fn.ID)
		}
		fg.valIndex[v.ID] = i
		fg.valByIndex = append(fg.valByIndex, *v)
		fg.valTypes[v.ID] = v.Type
		if v.Const != nil {
			fg.consts[v.ID] = v.Const
		}
	}
	for i := range fn.Blocks {
		b := &fn.Blocks[i]
		if _, dup := fg.blocks[b.ID]; dup {
			return nil, unsupportedf("duplicate block %q in %s", b.ID, fn.ID)
		}
		fg.blocks[b.ID] = b
		fg.blockOrder[b.ID] = i
		fg.blockList = append(fg.blockList, b.ID)
	}
	for _, id := range fg.blockList {
		b := fg.blocks[id]
		ss, err := fg.blockSuccs(b)
		if err != nil {
			return nil, err
		}
		fg.succs[id] = ss
		for _, s := range ss {
			fg.preds[s] = append(fg.preds[s], id)
		}
	}
	// Loop ownership: each loop header owns the natural loop body. Overlapping
	// loops are rejected (gosem already rejects nested loops, but fail closed
	// on malformed hand-built IR too).
	for i := range fn.Loops {
		li := &fn.Loops[i]
		if fg.blocks[li.Header] == nil {
			return nil, unsupportedf("loop header %q missing in %s", li.Header, fn.ID)
		}
		if _, dup := fg.loops[li.Header]; dup {
			return nil, unsupportedf("duplicate loop header %q in %s", li.Header, fn.ID)
		}
		fg.loops[li.Header] = li
		nodes := map[gosem.BlockID]bool{li.Header: true}
		latches := li.Latches
		if len(latches) == 0 && li.Latch != "" {
			latches = []gosem.BlockID{li.Latch}
		}
		if len(latches) == 0 {
			return nil, unsupportedf("loop at %s has no latch", li.Header)
		}
		stack := make([]gosem.BlockID, 0, len(latches))
		for _, latch := range latches {
			if fg.blocks[latch] == nil {
				return nil, unsupportedf("loop latch %q missing in %s", latch, fn.ID)
			}
			if !nodes[latch] {
				nodes[latch] = true
			}
			stack = append(stack, latch)
		}
		for len(stack) > 0 {
			cur := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			for _, p := range fg.preds[cur] {
				if nodes[p] {
					continue
				}
				nodes[p] = true
				stack = append(stack, p)
			}
		}
		if !nodes[li.BodyEntry] {
			return nil, unsupportedf("loop body entry %q not in loop at %s", li.BodyEntry, li.Header)
		}
		for n := range nodes {
			if prev, ok := fg.loopOwner[n]; ok && prev != li.Header {
				return nil, unsupportedf("overlapping loops at %s and %s in %s", prev, li.Header, fn.ID)
			}
			fg.loopOwner[n] = li.Header
		}
	}
	// Reachability from the function entry.
	fg.reachable = map[gosem.BlockID]bool{fn.Entry: true}
	stack := []gosem.BlockID{fn.Entry}
	for len(stack) > 0 {
		cur := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, s := range fg.succs[cur] {
			if !fg.reachable[s] {
				fg.reachable[s] = true
				stack = append(stack, s)
			}
		}
	}
	for h := range fg.loops {
		if !fg.reachable[h] {
			return nil, unsupportedf("unreachable loop header %q in %s", h, fn.ID)
		}
	}
	if err := fg.computeLiveness(); err != nil {
		return nil, err
	}
	return fg, nil
}

func (fg *funcGen) blockSuccs(b *gosem.Block) ([]gosem.BlockID, error) {
	var out []gosem.BlockID
	add := func(id gosem.BlockID) error {
		if fg.blocks[id] == nil {
			return unsupportedf("block %s in %s targets missing block %q", b.ID, fg.fn.ID, id)
		}
		for _, x := range out {
			if x == id {
				return nil
			}
		}
		out = append(out, id)
		return nil
	}
	switch b.Term.Kind {
	case gosem.TermJump:
		if err := add(b.Term.Target); err != nil {
			return nil, err
		}
	case gosem.TermBranch:
		if err := add(b.Term.IfTrue); err != nil {
			return nil, err
		}
		if err := add(b.Term.IfFalse); err != nil {
			return nil, err
		}
	case gosem.TermReturn, gosem.TermPanic:
	default:
		return nil, unsupportedf("unknown terminator %q in %s", b.Term.Kind, fg.fn.ID)
	}
	return out, nil
}

func (fg *funcGen) computeLiveness() error {
	uses := make(map[gosem.BlockID]map[gosem.ValueID]bool, len(fg.blocks))
	defs := make(map[gosem.BlockID]map[gosem.ValueID]bool, len(fg.blocks))
	addUse := func(b gosem.BlockID, v gosem.ValueID) error {
		if _, ok := fg.valIndex[v]; !ok {
			return unsupportedf("unknown value %q used in block %s of %s", v, b, fg.fn.ID)
		}
		if uses[b] == nil {
			uses[b] = map[gosem.ValueID]bool{}
		}
		uses[b][v] = true
		return nil
	}
	addDef := func(b gosem.BlockID, v gosem.ValueID) error {
		if _, ok := fg.valIndex[v]; !ok {
			return unsupportedf("unknown result value %q in block %s of %s", v, b, fg.fn.ID)
		}
		if defs[b] == nil {
			defs[b] = map[gosem.ValueID]bool{}
		}
		defs[b][v] = true
		return nil
	}
	for _, id := range fg.blockList {
		uses[id] = map[gosem.ValueID]bool{}
		defs[id] = map[gosem.ValueID]bool{}
	}
	for _, id := range fg.blockList {
		b := fg.blocks[id]
		for pi := range b.Phis {
			phi := &b.Phis[pi]
			if len(phi.Results) != 1 {
				return unsupportedf("phi in block %s of %s must have exactly one result", id, fg.fn.ID)
			}
			if err := addDef(id, phi.Results[0]); err != nil {
				return err
			}
			for _, in := range phi.PhiInputs {
				pb := in.Block
				if fg.blocks[pb] == nil {
					return unsupportedf("phi in block %s references missing predecessor %q", id, pb)
				}
				if err := addUse(pb, in.Value); err != nil {
					return err
				}
			}
		}
		for ii := range b.Instrs {
			ins := &b.Instrs[ii]
			for _, a := range ins.Args {
				if err := addUse(id, a); err != nil {
					return err
				}
			}
			for _, r := range ins.Results {
				if err := addDef(id, r); err != nil {
					return err
				}
			}
		}
		if b.Term.Cond != "" {
			if err := addUse(id, b.Term.Cond); err != nil {
				return err
			}
		}
		for _, r := range b.Term.Results {
			if err := addUse(id, r); err != nil {
				return err
			}
		}
	}
	liveIn := make(map[gosem.BlockID]map[gosem.ValueID]bool, len(fg.blocks))
	liveOut := make(map[gosem.BlockID]map[gosem.ValueID]bool, len(fg.blocks))
	for _, id := range fg.blockList {
		liveIn[id] = map[gosem.ValueID]bool{}
		liveOut[id] = map[gosem.ValueID]bool{}
	}
	changed := true
	for changed {
		changed = false
		for i := len(fg.blockList) - 1; i >= 0; i-- {
			id := fg.blockList[i]
			newOut := map[gosem.ValueID]bool{}
			for _, s := range fg.succs[id] {
				for v := range liveIn[s] {
					newOut[v] = true
				}
			}
			newIn := map[gosem.ValueID]bool{}
			for v := range uses[id] {
				if !defs[id][v] {
					newIn[v] = true
				}
			}
			for v := range newOut {
				if !defs[id][v] {
					newIn[v] = true
				}
			}
			if !sameValueSet(liveOut[id], newOut) {
				liveOut[id] = newOut
				changed = true
			}
			if !sameValueSet(liveIn[id], newIn) {
				liveIn[id] = newIn
				changed = true
			}
		}
	}
	fg.liveIn = liveIn
	for _, id := range fg.blockList {
		var vals []gosem.ValueID
		for v := range liveIn[id] {
			vals = append(vals, v)
		}
		sort.Slice(vals, func(i, j int) bool { return fg.valIndex[vals[i]] < fg.valIndex[vals[j]] })
		fg.liveInList[id] = vals
	}
	return nil
}

func sameValueSet(a, b map[gosem.ValueID]bool) bool {
	if len(a) != len(b) {
		return false
	}
	for k := range a {
		if !b[k] {
			return false
		}
	}
	return true
}

func (fg *funcGen) blockName(id gosem.BlockID) string {
	return "block_b" + itoa(fg.blockOrder[id])
}

func (fg *funcGen) loopName(id gosem.BlockID) string {
	return "loop_b" + itoa(fg.blockOrder[id])
}

func (fg *funcGen) valueVar(id gosem.ValueID) string {
	idx, ok := fg.valIndex[id]
	if !ok {
		return "_missing"
	}
	return "_x" + itoa(idx)
}

func (fg *funcGen) fresh(prefix string) string {
	fg.tempCounter++
	return "_" + prefix + itoa(fg.tempCounter)
}

func (fg *funcGen) paramVar(i int) string {
	return "_arg" + itoa(i)
}

func (fg *funcGen) blockParams(id gosem.BlockID) ([]gosem.ValueID, error) {
	b := fg.blocks[id]
	if b == nil {
		return nil, unsupportedf("missing block %q", id)
	}
	var out []gosem.ValueID
	seen := map[gosem.ValueID]bool{}
	for pi := range b.Phis {
		phi := &b.Phis[pi]
		if len(phi.Results) != 1 {
			return nil, unsupportedf("phi in block %s does not have one result", id)
		}
		v := phi.Results[0]
		if seen[v] {
			return nil, unsupportedf("duplicate phi result %q in block %s", v, id)
		}
		seen[v] = true
		out = append(out, v)
	}
	for _, v := range fg.liveInList[id] {
		if fg.consts[v] != nil {
			continue
		}
		if seen[v] {
			continue
		}
		seen[v] = true
		out = append(out, v)
	}
	return out, nil
}

func (fg *funcGen) paramDecls(values []gosem.ValueID, includeFuel bool) (string, error) {
	var parts []string
	if includeFuel {
		parts = append(parts, "(_fuel : Nat)")
	}
	for _, v := range values {
		typID := fg.valTypes[v]
		typ, err := fg.g.tg.typeExpr(typID)
		if err != nil {
			return "", err
		}
		parts = append(parts, "("+fg.valueVar(v)+" : "+typ+")")
	}
	if len(parts) == 0 {
		return "", nil
	}
	return " " + strings.Join(parts, " "), nil
}

// lower generates the implementation source for one gosem function, including
// a recursive helper and wrapper when needed. It returns one or two top-level
// Lean definition strings in dependency order.
func (fg *funcGen) lower() ([]string, error) {
	rec := fg.fn.Recursion != nil
	if rec {
		if fg.recName == "" {
			return nil, unsupportedf("recursive function %s has no helper name", fg.fn.ID)
		}
		recCode, err := fg.lowerRecHelper()
		if err != nil {
			return nil, err
		}
		wrapper, err := fg.lowerWrapper(true)
		if err != nil {
			return nil, err
		}
		return []string{recCode, wrapper}, nil
	}
	wrapper, err := fg.lowerWrapper(false)
	if err != nil {
		return nil, err
	}
	return []string{wrapper}, nil
}

func (fg *funcGen) outerParamEnv() (map[gosem.ValueID]string, []string, error) {
	env := make(map[gosem.ValueID]string)
	var decls []string
	for i, p := range fg.fn.Params {
		typ, err := fg.g.tg.typeExpr(p.Type)
		if err != nil {
			return nil, nil, err
		}
		name := fg.paramVar(i)
		decls = append(decls, "("+name+" : "+typ+")")
	}
	// Values for parameters are the first values in order (validated by gosem).
	for i := 0; i < len(fg.fn.Params); i++ {
		if i >= len(fg.valByIndex) || fg.valByIndex[i].Kind != gosem.ValueParam || fg.valByIndex[i].ParamIndex != i {
			return nil, nil, unsupportedf("function %s param %d has no matching param value", fg.fn.ID, i)
		}
		env[fg.valByIndex[i].ID] = fg.paramVar(i)
	}
	return env, decls, nil
}

func (fg *funcGen) lowerRecHelper() (string, error) {
	env, decls, err := fg.outerParamEnv()
	if err != nil {
		return "", err
	}
	body, err := fg.buildFunctionBody(env)
	if err != nil {
		return "", err
	}
	header := "def " + fg.recName + " (_fuel : Nat)"
	if len(decls) > 0 {
		header += " " + strings.Join(decls, " ")
	}
	if len(fg.fn.Params) == 0 {
		return "", unsupportedf("recursive function %s has no parameters", fg.fn.ID)
	}
	header += " : GoTT.Runtime.Outcome " + fg.resultType + " :=\n"
	return header + indentText(body, "  "), nil
}

func (fg *funcGen) lowerWrapper(recursive bool) (string, error) {
	var b strings.Builder
	if fg.isEntry {
		inputFull := TypesNamespace + "." + fg.g.inputShortName
		b.WriteString("def " + fg.wrapperName + " (_inputs : " + inputFull + ") : GoTT.Runtime.Outcome " + fg.resultType + " :=\n")
		var prelude []string
		env := make(map[gosem.ValueID]string)
		for i, p := range fg.fn.Params {
			fieldName := fg.g.inputFields[i].FieldName
			name := fg.paramVar(i)
			prelude = append(prelude, "let "+name+" := _inputs."+fieldName)
			// find param value
			v := fg.paramValue(i)
			if v == "" {
				return "", unsupportedf("entry %s missing param value %d", fg.fn.ID, i)
			}
			env[v] = name
			_ = p
		}
		var tail string
		var err error
		if recursive {
			tail = fg.recursiveInitialCall(env)
		} else {
			tail, err = fg.buildFunctionBody(env)
			if err != nil {
				return "", err
			}
		}
		parts := prelude
		if tail != "" {
			parts = append(parts, tail)
		}
		b.WriteString(indentText(strings.Join(parts, "\n"), "  "))
		b.WriteString("\n")
		return b.String(), nil
	}
	env, decls, err := fg.outerParamEnv()
	if err != nil {
		return "", err
	}
	b.WriteString("def " + fg.wrapperName)
	if len(decls) > 0 {
		b.WriteString(" " + strings.Join(decls, " "))
	}
	b.WriteString(" : GoTT.Runtime.Outcome " + fg.resultType + " :=\n")
	var body string
	if recursive {
		body = fg.recursiveInitialCall(env)
	} else {
		body, err = fg.buildFunctionBody(env)
		if err != nil {
			return "", err
		}
	}
	b.WriteString(indentText(body, "  "))
	b.WriteString("\n")
	return b.String(), nil
}

func (fg *funcGen) paramValue(i int) gosem.ValueID {
	if i < len(fg.valByIndex) && fg.valByIndex[i].Kind == gosem.ValueParam && fg.valByIndex[i].ParamIndex == i {
		return fg.valByIndex[i].ID
	}
	return ""
}

func (fg *funcGen) recursiveInitialCall(env map[gosem.ValueID]string) string {
	decIdx := 0
	if fg.fn.Recursion != nil {
		decIdx = fg.fn.Recursion.DecreasingParam
	}
	decVal := fg.paramValue(decIdx)
	var args []string
	args = append(args, fg.g.initialRecFuel(env[decVal]))
	for i := 0; i < len(fg.fn.Params); i++ {
		args = append(args, fg.paramVar(i))
	}
	return "(" + fg.recName + " " + strings.Join(args, " ") + ")"
}

// buildFunctionBody emits local block definitions followed by the call to the
// entry block. env maps SSA values to outer Lean binders (function params or
// entry input projections).
func (fg *funcGen) buildFunctionBody(env map[gosem.ValueID]string) (string, error) {
	entry := fg.fn.Entry
	if fg.loops[entry] != nil {
		return "", unsupportedf("function %s entry block cannot be a loop header", fg.fn.ID)
	}
	if len(fg.blocks[entry].Phis) != 0 {
		return "", unsupportedf("function %s entry block has phis", fg.fn.ID)
	}
	comps, order, err := fg.componentOrder()
	if err != nil {
		return "", err
	}
	var lines []string
	for _, compID := range order {
		if fg.loops[compID] != nil {
			def, err := fg.emitLoopDef(compID)
			if err != nil {
				return "", err
			}
			lines = append(lines, def)
		} else {
			def, err := fg.emitBlockDef(compID, nil)
			if err != nil {
				return "", err
			}
			lines = append(lines, def)
		}
	}
	_ = comps
	call, err := fg.targetCall(entry, "", env, nil)
	if err != nil {
		return "", err
	}
	lines = append(lines, call)
	return strings.Join(lines, "\n"), nil
}

// componentOrder returns SCC/component mapping collapsed by natural loops and a
// dependency-first postorder of components reachable from the entry block.
func (fg *funcGen) componentOrder() (map[gosem.BlockID]gosem.BlockID, []gosem.BlockID, error) {
	compOf := map[gosem.BlockID]gosem.BlockID{}
	var comps []gosem.BlockID
	seenComp := map[gosem.BlockID]bool{}
	for _, id := range fg.blockList {
		if !fg.reachable[id] {
			continue
		}
		c := id
		if owner := fg.loopOwner[id]; owner != "" {
			c = owner
		}
		compOf[id] = c
		if !seenComp[c] {
			seenComp[c] = true
			comps = append(comps, c)
		}
	}
	sort.Slice(comps, func(i, j int) bool { return fg.blockOrder[comps[i]] < fg.blockOrder[comps[j]] })
	edges := map[gosem.BlockID]map[gosem.BlockID]bool{}
	for _, comp := range comps {
		edges[comp] = map[gosem.BlockID]bool{}
	}
	for _, id := range fg.blockList {
		if !fg.reachable[id] {
			continue
		}
		u := compOf[id]
		for _, s := range fg.succs[id] {
			if !fg.reachable[s] {
				continue
			}
			v := compOf[s]
			if u != v {
				edges[u][v] = true
			}
		}
	}
	state := map[gosem.BlockID]int{}
	var order []gosem.BlockID
	var visit func(gosem.BlockID) error
	visit = func(c gosem.BlockID) error {
		switch state[c] {
		case 1:
			return unsupportedf("irreducible/multi-entry loop cycle among blocks in %s", fg.fn.ID)
		case 2:
			return nil
		}
		state[c] = 1
		next := make([]gosem.BlockID, 0, len(edges[c]))
		for n := range edges[c] {
			next = append(next, n)
		}
		sort.Slice(next, func(i, j int) bool { return fg.blockOrder[next[i]] < fg.blockOrder[next[j]] })
		for _, n := range next {
			if err := visit(n); err != nil {
				return err
			}
		}
		state[c] = 2
		order = append(order, c)
		return nil
	}
	start := fg.fn.Entry
	if owner := fg.loopOwner[start]; owner != "" {
		start = owner
	}
	if err := visit(start); err != nil {
		return nil, nil, err
	}
	if len(order) != len(comps) {
		return nil, nil, unsupportedf("unreachable component in %s", fg.fn.ID)
	}
	return compOf, order, nil
}

func (fg *funcGen) blockParamEnv(id gosem.BlockID) (map[gosem.ValueID]string, error) {
	vals, err := fg.blockParams(id)
	if err != nil {
		return nil, err
	}
	env := map[gosem.ValueID]string{}
	for _, v := range vals {
		env[v] = fg.valueVar(v)
	}
	return env, nil
}

func (fg *funcGen) emitBlockDef(id gosem.BlockID, loop *loopCtx) (string, error) {
	b := fg.blocks[id]
	if b == nil {
		return "", unsupportedf("missing block %q in %s", id, fg.fn.ID)
	}
	vals, err := fg.blockParams(id)
	if err != nil {
		return "", err
	}
	decls, err := fg.paramDecls(vals, false)
	if err != nil {
		return "", err
	}
	env, err := fg.blockParamEnv(id)
	if err != nil {
		return "", err
	}
	body, err := fg.lowerBlock(b, env, loop)
	if err != nil {
		return "", err
	}
	header := "let " + fg.blockName(id) + decls + " : GoTT.Runtime.Outcome " + fg.resultType + " :=\n"
	return header + indentText(body, "  "), nil
}

func (fg *funcGen) emitLoopDef(headerID gosem.BlockID) (string, error) {
	li := fg.loops[headerID]
	hb := fg.blocks[headerID]
	if li == nil || hb == nil {
		return "", unsupportedf("malformed loop at %q in %s", headerID, fg.fn.ID)
	}
	if hb.Term.Kind != gosem.TermBranch || hb.Term.IfTrue != li.BodyEntry || hb.Term.IfFalse != li.Exit {
		return "", unsupportedf("loop header %q has unexpected branch in %s", headerID, fg.fn.ID)
	}
	vals, err := fg.blockParams(headerID)
	if err != nil {
		return "", err
	}
	decls, err := fg.paramDecls(vals, true)
	if err != nil {
		return "", err
	}
	env, err := fg.blockParamEnv(headerID)
	if err != nil {
		return "", err
	}
	wraps, err := fg.evalInstrs(hb.Instrs, env)
	if err != nil {
		return "", err
	}
	condExpr, err := fg.exprOfValue(hb.Term.Cond, env)
	if err != nil {
		return "", err
	}
	// Build loop body component definitions inside the fuel-success arm.
	bodyCtx := &loopCtx{header: headerID, fuelName: fg.fresh("fuelNext")}
	bodyOrder, err := fg.loopBodyOrder(headerID, li)
	if err != nil {
		return "", err
	}
	var bodyDefs []string
	for _, bid := range bodyOrder {
		def, err := fg.emitBlockDef(bid, bodyCtx)
		if err != nil {
			return "", err
		}
		bodyDefs = append(bodyDefs, def)
	}
	bodyCall, err := fg.targetCall(li.BodyEntry, headerID, env, bodyCtx)
	if err != nil {
		return "", err
	}
	bodyExpr := append(bodyDefs, bodyCall)
	exitCall, err := fg.targetCall(li.Exit, headerID, env, nil)
	if err != nil {
		return "", err
	}
	branch := "if " + condExpr + " then\n"
	branch += "  match " + fg.fuelName + " with\n"
	branch += "  | 0 => GoTT.Runtime.Outcome.panic\n"
	branch += "  | Nat.succ " + bodyCtx.fuelName + " =>\n"
	branch += indentText(strings.Join(bodyExpr, "\n"), "    ") + "\n"
	branch += "else\n"
	branch += indentText(exitCall, "  ")
	term, err := fg.wrapInstrs(wraps, branch)
	if err != nil {
		return "", err
	}
	header := "let rec " + fg.loopName(headerID) + decls + " : GoTT.Runtime.Outcome " + fg.resultType + " :=\n"
	return header + indentText(term, "  "), nil
}

// loopBodyOrder returns a dependency-first postorder of loop body blocks
// (excluding the header), starting from the body entry.
func (fg *funcGen) loopBodyOrder(headerID gosem.BlockID, li *gosem.LoopInfo) ([]gosem.BlockID, error) {
	// Collect all blocks owned by this loop except the header.
	bodySet := map[gosem.BlockID]bool{}
	for _, id := range fg.blockList {
		if !fg.reachable[id] {
			continue
		}
		if fg.loopOwner[id] == headerID && id != headerID {
			bodySet[id] = true
		}
	}
	if !bodySet[li.BodyEntry] {
		return nil, unsupportedf("loop body entry %q not owned by loop in %s", li.BodyEntry, fg.fn.ID)
	}
	visited := map[gosem.BlockID]bool{}
	var order []gosem.BlockID
	var dfs func(gosem.BlockID) error
	dfs = func(id gosem.BlockID) error {
		if visited[id] {
			return nil
		}
		if id == headerID {
			return nil
		}
		if !bodySet[id] {
			return unsupportedf("loop body block %q escapes loop in %s", id, fg.fn.ID)
		}
		visited[id] = true
		for _, s := range fg.succs[id] {
			if s == headerID {
				continue
			}
			if !fg.reachable[s] {
				continue
			}
			if !bodySet[s] {
				if fg.loops[s] != nil || fg.loopOwner[s] != "" {
					return unsupportedf("loop body block %q exits into another loop at %q in %s", id, s, fg.fn.ID)
				}
				// External exit blocks are emitted before the loop component and
				// called directly, carrying their phi/live arguments.
				continue
			}
			if err := dfs(s); err != nil {
				return err
			}
		}
		order = append(order, id)
		return nil
	}
	if err := dfs(li.BodyEntry); err != nil {
		return nil, err
	}
	if len(order) != len(bodySet) {
		return nil, unsupportedf("unreachable loop body blocks in %s", fg.fn.ID)
	}
	return order, nil
}

func (fg *funcGen) lowerBlock(b *gosem.Block, env map[gosem.ValueID]string, loop *loopCtx) (string, error) {
	wraps, err := fg.evalInstrs(b.Instrs, env)
	if err != nil {
		return "", err
	}
	var term string
	switch b.Term.Kind {
	case gosem.TermReturn:
		val, err := fg.returnValueExpr(b.Term.Results, env)
		if err != nil {
			return "", err
		}
		term = "GoTT.Runtime.Outcome.ok (" + val + ")"
	case gosem.TermPanic:
		term = "GoTT.Runtime.Outcome.panic"
	case gosem.TermJump:
		term, err = fg.targetCall(b.Term.Target, b.ID, env, loop)
		if err != nil {
			return "", err
		}
	case gosem.TermBranch:
		cond, err := fg.exprOfValue(b.Term.Cond, env)
		if err != nil {
			return "", err
		}
		trueCall, err := fg.targetCall(b.Term.IfTrue, b.ID, env, loop)
		if err != nil {
			return "", err
		}
		falseCall, err := fg.targetCall(b.Term.IfFalse, b.ID, env, loop)
		if err != nil {
			return "", err
		}
		term = "if " + cond + " then\n" + indentText(trueCall, "  ") + "\nelse\n" + indentText(falseCall, "  ")
	default:
		return "", unsupportedf("unsupported terminator %q in %s", b.Term.Kind, fg.fn.ID)
	}
	return fg.wrapInstrs(wraps, term)
}

func (fg *funcGen) returnValueExpr(results []gosem.ValueID, env map[gosem.ValueID]string) (string, error) {
	if len(results) != len(fg.fn.Results) {
		return "", unsupportedf("return arity %d does not match function results %d in %s", len(results), len(fg.fn.Results), fg.fn.ID)
	}
	if len(results) == 0 {
		return "()", nil
	}
	parts := make([]string, len(results))
	for i, id := range results {
		e, err := fg.exprOfValue(id, env)
		if err != nil {
			return "", err
		}
		parts[i] = e
	}
	if len(parts) == 1 {
		return parts[0], nil
	}
	prod := parts[len(parts)-1]
	for i := len(parts) - 2; i >= 0; i-- {
		prod = "(Prod.mk (" + parts[i] + ") " + prod + ")"
	}
	return "(" + prod + " : " + fg.resultType + ")", nil
}

func (fg *funcGen) targetCall(target gosem.BlockID, pred gosem.BlockID, env map[gosem.ValueID]string, loop *loopCtx) (string, error) {
	tb := fg.blocks[target]
	if tb == nil {
		return "", unsupportedf("target block %q missing in %s", target, fg.fn.ID)
	}
	if !fg.reachable[target] {
		return "", unsupportedf("target block %q unreachable in %s", target, fg.fn.ID)
	}
	phiArgs, err := fg.phiEdgeArgs(tb, pred, env)
	if err != nil {
		return "", err
	}
	liveArgs, err := fg.liveArgs(target, env)
	if err != nil {
		return "", err
	}
	args := append(phiArgs, liveArgs...)
	if li := fg.loops[target]; li != nil {
		if loop != nil {
			if loop.header != target {
				return "", unsupportedf("control enters loop %q from inside loop %q in %s", target, loop.header, fg.fn.ID)
			}
			// Recursive call inside the same loop.
			all := append([]string{loop.fuelName}, args...)
			return "(" + fg.loopName(target) + " " + strings.Join(all, " ") + ")", nil
		}
		// Enter loop from a preheader: initialize structural Nat fuel.
		boundExpr, err := fg.exprOfValue(li.Bound, env)
		if err != nil {
			return "", err
		}
		indVal, err := fg.edgePhiInput(tb, li.InductionPhi, pred)
		if err != nil {
			return "", err
		}
		indExpr, err := fg.exprOfValue(indVal, env)
		if err != nil {
			return "", err
		}
		fuel, err := fg.g.loopInitialFuel(li, boundExpr, indExpr)
		if err != nil {
			return "", err
		}
		all := append([]string{fuel}, args...)
		return "(" + fg.loopName(target) + " " + strings.Join(all, " ") + ")", nil
	}
	if owner := fg.loopOwner[target]; owner != "" {
		if loop == nil || loop.header != owner {
			return "", unsupportedf("control enters loop body %q from outside loop in %s", target, fg.fn.ID)
		}
	} else if loop != nil {
		// Loop exits to acyclic blocks outside the loop are lowered as direct
		// calls; component ordering guarantees those block definitions precede
		// the loop helper.
	}
	return "(" + fg.blockName(target) + " " + strings.Join(args, " ") + ")", nil
}

func (fg *funcGen) edgePhiInput(tb *gosem.Block, phiValue gosem.ValueID, pred gosem.BlockID) (gosem.ValueID, error) {
	for pi := range tb.Phis {
		phi := &tb.Phis[pi]
		if len(phi.Results) != 1 || phi.Results[0] != phiValue {
			continue
		}
		for _, in := range phi.PhiInputs {
			if in.Block == pred {
				return in.Value, nil
			}
		}
		return "", unsupportedf("phi %q in block %s lacks input from predecessor %q", phiValue, tb.ID, pred)
	}
	return "", unsupportedf("loop induction phi %q not found in block %s", phiValue, tb.ID)
}

func (fg *funcGen) phiEdgeArgs(tb *gosem.Block, pred gosem.BlockID, env map[gosem.ValueID]string) ([]string, error) {
	args := make([]string, 0, len(tb.Phis))
	for pi := range tb.Phis {
		phi := &tb.Phis[pi]
		if len(phi.Results) != 1 {
			return nil, unsupportedf("phi in block %s lacks single result", tb.ID)
		}
		found := false
		for _, in := range phi.PhiInputs {
			if in.Block == pred {
				e, err := fg.exprOfValue(in.Value, env)
				if err != nil {
					return nil, err
				}
				args = append(args, e)
				found = true
				break
			}
		}
		if !found {
			return nil, unsupportedf("phi %q in block %s lacks input from predecessor %q", phi.Results[0], tb.ID, pred)
		}
	}
	return args, nil
}

func (fg *funcGen) liveArgs(target gosem.BlockID, env map[gosem.ValueID]string) ([]string, error) {
	b := fg.blocks[target]
	if b == nil {
		return nil, unsupportedf("missing target block %q", target)
	}
	var args []string
	for _, v := range fg.liveInList[target] {
		if fg.consts[v] != nil {
			continue
		}
		e, err := fg.exprOfValue(v, env)
		if err != nil {
			return nil, err
		}
		args = append(args, e)
	}
	return args, nil
}
