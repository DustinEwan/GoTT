package gosem

import (
	"sort"
)

type cfgInfo struct {
	f         *Function
	blocks    map[BlockID]*Block
	order     map[BlockID]int
	preds     map[BlockID][]BlockID
	succs     map[BlockID][]BlockID
	reachable map[BlockID]bool
	dom       map[BlockID]map[BlockID]bool
	idom      map[BlockID]BlockID
}

func buildCFG(f *Function) *cfgInfo {
	c := &cfgInfo{
		f:         f,
		blocks:    make(map[BlockID]*Block, len(f.Blocks)),
		order:     make(map[BlockID]int, len(f.Blocks)),
		preds:     make(map[BlockID][]BlockID, len(f.Blocks)),
		succs:     make(map[BlockID][]BlockID, len(f.Blocks)),
		reachable: make(map[BlockID]bool),
		dom:       make(map[BlockID]map[BlockID]bool),
		idom:      make(map[BlockID]BlockID),
	}
	for i := range f.Blocks {
		b := &f.Blocks[i]
		c.blocks[b.ID] = b
		c.order[b.ID] = i
	}
	// Successors (each branch edge kept; duplicate edges are avoided for
	// predecessor/dominance sets).
	seenSucc := make(map[BlockID]map[BlockID]bool)
	addSucc := func(from, to BlockID) {
		if seenSucc[from] == nil {
			seenSucc[from] = make(map[BlockID]bool)
		}
		if seenSucc[from][to] {
			return
		}
		seenSucc[from][to] = true
		c.succs[from] = append(c.succs[from], to)
	}
	for _, b := range f.Blocks {
		switch b.Term.Kind {
		case TermJump:
			addSucc(b.ID, b.Term.Target)
		case TermBranch:
			addSucc(b.ID, b.Term.IfTrue)
			addSucc(b.ID, b.Term.IfFalse)
		}
	}
	// Deterministic successor order by block order.
	for from := range c.succs {
		sort.Slice(c.succs[from], func(i, j int) bool {
			return c.order[c.succs[from][i]] < c.order[c.succs[from][j]]
		})
		for _, to := range c.succs[from] {
			c.preds[to] = append(c.preds[to], from)
		}
	}
	for to := range c.preds {
		sort.Slice(c.preds[to], func(i, j int) bool {
			return c.order[c.preds[to][i]] < c.order[c.preds[to][j]]
		})
	}
	// Reachability.
	queue := []BlockID{f.Entry}
	c.reachable[f.Entry] = true
	for len(queue) > 0 {
		n := queue[0]
		queue = queue[1:]
		for _, s := range c.succs[n] {
			if !c.reachable[s] {
				c.reachable[s] = true
				queue = append(queue, s)
			}
		}
	}
	// Dominator sets.
	allReach := make([]BlockID, 0, len(f.Blocks))
	for _, b := range f.Blocks {
		if c.reachable[b.ID] {
			allReach = append(allReach, b.ID)
		}
	}
	for _, id := range allReach {
		set := make(map[BlockID]bool)
		if id == f.Entry {
			set[id] = true
		} else {
			for _, o := range allReach {
				set[o] = true
			}
		}
		c.dom[id] = set
	}
	changed := true
	for changed {
		changed = false
		for _, id := range allReach {
			if id == f.Entry {
				continue
			}
			var inter map[BlockID]bool
			for _, p := range c.preds[id] {
				if !c.reachable[p] {
					continue
				}
				if inter == nil {
					inter = make(map[BlockID]bool)
					for d := range c.dom[p] {
						inter[d] = true
					}
				} else {
					for d := range inter {
						if !c.dom[p][d] {
							delete(inter, d)
						}
					}
				}
			}
			if inter == nil {
				inter = make(map[BlockID]bool)
			}
			inter[id] = true
			if len(inter) != len(c.dom[id]) {
				c.dom[id] = inter
				changed = true
			} else {
				same := true
				for d := range inter {
					if !c.dom[id][d] {
						same = false
						break
					}
				}
				if !same {
					c.dom[id] = inter
					changed = true
				}
			}
		}
	}
	for _, id := range allReach {
		if id == f.Entry {
			continue
		}
		best := BlockID("")
		bestSize := -1
		for d := range c.dom[id] {
			if d == id {
				continue
			}
			sz := len(c.dom[d])
			if sz > bestSize || (sz == bestSize && (best == "" || c.order[d] < c.order[best])) {
				best = d
				bestSize = sz
			}
		}
		c.idom[id] = best
	}
	return c
}

func (c *cfgInfo) dominates(a, b BlockID) bool {
	if a == b {
		return true
	}
	return c.dom[b] != nil && c.dom[b][a]
}

func (c *cfgInfo) reachableFrom(start BlockID, blocked map[BlockID]bool) map[BlockID]bool {
	seen := map[BlockID]bool{}
	if start == "" || c.blocks[start] == nil || blocked[start] {
		return seen
	}
	stack := []BlockID{start}
	seen[start] = true
	for len(stack) > 0 {
		n := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, s := range c.succs[n] {
			if blocked[s] || seen[s] || c.blocks[s] == nil {
				continue
			}
			seen[s] = true
			stack = append(stack, s)
		}
	}
	return seen
}

type valueLoc struct {
	block BlockID
	phi   bool
	index int
}

type analyzer struct {
	reg    *typeRegistry
	f      *Function
	cfg    *cfgInfo
	vals   map[ValueID]Value
	defs   map[ValueID]valueLoc
	blocks map[BlockID]*Block
}

func analyzeFunction(f *Function, reg *typeRegistry) error {
	a := &analyzer{
		reg:    reg,
		f:      f,
		cfg:    buildCFG(f),
		vals:   make(map[ValueID]Value, len(f.Values)),
		defs:   make(map[ValueID]valueLoc),
		blocks: make(map[BlockID]*Block, len(f.Blocks)),
	}
	for _, v := range f.Values {
		a.vals[v.ID] = v
	}
	for i := range f.Blocks {
		b := &f.Blocks[i]
		a.blocks[b.ID] = b
		for j := range b.Phis {
			for _, r := range b.Phis[j].Results {
				a.defs[r] = valueLoc{block: b.ID, phi: true, index: j}
			}
		}
		for j := range b.Instrs {
			for _, r := range b.Instrs[j].Results {
				a.defs[r] = valueLoc{block: b.ID, index: j}
			}
		}
	}
	// Parameters and constants are considered defined at entry.
	for _, v := range f.Values {
		if v.Kind == ValueParam || v.Kind == ValueConst {
			a.defs[v.ID] = valueLoc{block: f.Entry}
		}
	}
	if err := a.analyzeLoops(); err != nil {
		return err
	}
	if err := a.analyzeRecursion(); err != nil {
		return err
	}
	return nil
}

func (a *analyzer) valueType(id ValueID) TypeID {
	return a.vals[id].Type
}

func (a *analyzer) producer(id ValueID) (*Instr, bool) {
	loc, ok := a.defs[id]
	if !ok || loc.phi {
		return nil, false
	}
	b := a.blocks[loc.block]
	if b == nil || loc.index < 0 || loc.index >= len(b.Instrs) {
		return nil, false
	}
	return &b.Instrs[loc.index], true
}

func (a *analyzer) constInt(id ValueID) (int64, bool) {
	v, ok := a.vals[id]
	if !ok || v.Kind != ValueConst || v.Const == nil || v.Const.Kind != ConstInt {
		return 0, false
	}
	return v.Const.Int, true
}

func (a *analyzer) isIntValue(id ValueID) bool {
	return a.reg.isInteger(a.valueType(id))
}

func (a *analyzer) analyzeLoops() error {
	type backedge struct {
		latches []BlockID
	}
	headerEdges := map[BlockID][]backedge{}
	for _, b := range a.f.Blocks {
		for _, succ := range a.cfg.succs[b.ID] {
			if a.cfg.dominates(succ, b.ID) {
				headerEdges[succ] = append(headerEdges[succ], backedge{latches: []BlockID{b.ID}})
			}
		}
	}
	if len(headerEdges) == 0 {
		return nil
	}
	loopByHeader := map[BlockID]map[BlockID]bool{}
	for _, b := range a.f.Blocks {
		edges := headerEdges[b.ID]
		if len(edges) == 0 {
			continue
		}
		if b.ID == a.f.Entry {
			return unsupportedf(b.Source, "loop header cannot be the function entry block")
		}
		latches := make([]BlockID, 0, len(edges))
		for _, e := range edges {
			latches = append(latches, e.latches...)
		}
		sort.Slice(latches, func(i, j int) bool { return a.cfg.order[latches[i]] < a.cfg.order[latches[j]] })
		// Natural loop node set.
		nodes := map[BlockID]bool{b.ID: true}
		stack := make([]BlockID, 0, len(latches))
		for _, latch := range latches {
			nodes[latch] = true
			stack = append(stack, latch)
		}
		for len(stack) > 0 {
			n := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			if n == b.ID {
				continue
			}
			for _, p := range a.cfg.preds[n] {
				if !nodes[p] {
					nodes[p] = true
					stack = append(stack, p)
				}
			}
		}
		for n := range nodes {
			if !a.cfg.dominates(b.ID, n) {
				return unsupportedf(b.Source, "irreducible loop involving block %s is unsupported", n)
			}
		}
		loopByHeader[b.ID] = nodes
	}
	// Reject nested loops.
	headers := make([]BlockID, 0, len(loopByHeader))
	for h := range loopByHeader {
		headers = append(headers, h)
	}
	sort.Slice(headers, func(i, j int) bool { return a.cfg.order[headers[i]] < a.cfg.order[headers[j]] })
	for i := 0; i < len(headers); i++ {
		for j := i + 1; j < len(headers); j++ {
			ni, nj := loopByHeader[headers[i]], loopByHeader[headers[j]]
			for n := range ni {
				if nj[n] {
					return unsupportedf(a.blocks[headers[i]].Source, "nested loops are unsupported")
				}
			}
		}
	}
	headerSet := make(map[BlockID]bool, len(headers))
	for _, h := range headers {
		headerSet[h] = true
	}
	for _, h := range headers {
		var latches []BlockID
		for _, e := range headerEdges[h] {
			latches = append(latches, e.latches...)
		}
		sort.Slice(latches, func(i, j int) bool { return a.cfg.order[latches[i]] < a.cfg.order[latches[j]] })
		info, err := a.validateLoop(h, loopByHeader[h], latches, headerSet)
		if err != nil {
			return err
		}
		a.f.Loops = append(a.f.Loops, info)
	}
	return nil
}

func (a *analyzer) validateLoop(header BlockID, nodes map[BlockID]bool, latches []BlockID, loopHeaders map[BlockID]bool) (LoopInfo, error) {
	hb := a.blocks[header]
	if hb == nil {
		return LoopInfo{}, unsupportedf(SourcePos{}, "missing loop header")
	}
	if hb.Term.Kind != TermBranch {
		return LoopInfo{}, unsupportedf(hb.Source, "loop header must branch on a counted condition")
	}
	if hb.Term.IfTrue == hb.Term.IfFalse {
		return LoopInfo{}, unsupportedf(hb.Source, "degenerate loop branch is unsupported")
	}
	// Header must have exactly one outside predecessor (preheader) and at
	// least one back-edge predecessor from inside the loop.
	latchesSet := make(map[BlockID]bool, len(latches))
	for _, l := range latches {
		latchesSet[l] = true
	}
	if len(latches) == 0 {
		return LoopInfo{}, unsupportedf(hb.Source, "counted loop requires a back edge")
	}
	var outside []BlockID
	seenLatch := false
	for _, p := range a.cfg.preds[header] {
		if latchesSet[p] {
			seenLatch = true
			continue
		}
		if nodes[p] {
			return LoopInfo{}, unsupportedf(hb.Source, "loop header has unexpected internal predecessor %s", p)
		}
		outside = append(outside, p)
	}
	if !seenLatch || len(outside) != 1 {
		return LoopInfo{}, unsupportedf(hb.Source, "counted loop requires exactly one preheader and a back edge")
	}
	bodyEntry := hb.Term.IfTrue
	exit := hb.Term.IfFalse
	if !nodes[bodyEntry] {
		return LoopInfo{}, unsupportedf(hb.Source, "loop true branch does not enter the loop body")
	}
	if nodes[exit] {
		return LoopInfo{}, unsupportedf(hb.Source, "loop has no acyclic exit condition")
	}
	// Every latch must have an edge back to the header (checked via the
	// discovered back-edge predecessors above). Exits to acyclic continuation
	// or return blocks are allowed and lowered as direct calls outside the
	// loop helper; exits into another loop header remain unsupported.
	for n := range nodes {
		if n == header {
			continue
		}
		b := a.blocks[n]
		for _, s := range a.cfg.succs[n] {
			if nodes[s] {
				continue
			}
			if loopHeaders[s] {
				return LoopInfo{}, unsupportedf(b.Source, "loop exit into another loop header is unsupported")
			}
		}
	}
	condIns, ok := a.producer(hb.Term.Cond)
	if !ok || condIns.Kind != OpLt && condIns.Kind != OpGt {
		return LoopInfo{}, unsupportedf(hb.Source, "loop condition must be a strict integer comparison (< or >)")
	}
	if loc, ok := a.defs[hb.Term.Cond]; !ok || loc.block != header {
		return LoopInfo{}, unsupportedf(hb.Source, "loop condition must be computed in the loop header")
	}
	if len(condIns.Args) != 2 {
		return LoopInfo{}, unsupportedf(hb.Source, "malformed loop comparison")
	}
	condValue, bound := condIns.Args[0], condIns.Args[1]
	if !a.isIntValue(condValue) || !a.isIntValue(bound) {
		return LoopInfo{}, unsupportedf(hb.Source, "loop condition must compare signed 64-bit integers")
	}
	boundLoc, ok := a.defs[bound]
	if !ok {
		return LoopInfo{}, unsupportedf(hb.Source, "loop bound has no definition")
	}
	if nodes[boundLoc.block] || !a.cfg.dominates(boundLoc.block, header) {
		return LoopInfo{}, unsupportedf(hb.Source, "loop bound must be loop-invariant and defined before the loop")
	}
	step := 1
	if condIns.Kind == OpGt {
		step = -1
	}
	// Find the induction header phi.
	var induction ValueID
	condDelta := 0
	for _, phi := range hb.Phis {
		if len(phi.Results) != 1 {
			continue
		}
		p := phi.Results[0]
		if !a.isIntValue(p) {
			continue
		}
		if condValue == p {
			induction = p
			condDelta = 0
			break
		}
		if ins, ok := a.producer(condValue); ok {
			if loc, ok := a.defs[condValue]; ok && loc.block == header {
				if delta, ok := a.advanceDelta(ins, p); ok && delta == step {
					induction = p
					condDelta = delta
					break
				}
			}
		}
	}
	if induction == "" {
		return LoopInfo{}, unsupportedf(hb.Source, "loop induction variable shape is unsupported")
	}
	// Validate the back-edge value of the induction phi on every latch edge.
	for _, latch := range latches {
		backVal, ok := phiInputFor(&hb.Phis, induction, latch)
		if !ok {
			return LoopInfo{}, unsupportedf(hb.Source, "induction phi lacks latch input from %s", latch)
		}
		advOK := false
		if condDelta == step && backVal == condValue {
			advOK = true
		}
		if !advOK {
			if ins, ok := a.producer(backVal); ok {
				if delta, ok := a.advanceDelta(ins, induction); ok && delta == step {
					advOK = true
				}
			}
		}
		if !advOK {
			return LoopInfo{}, unsupportedf(hb.Source, "loop induction variable is not advanced by %d on latch edge from %s", step, latch)
		}
	}
	// Validate induction phi has an initial input from the preheader.
	if _, ok := phiInputFor(&hb.Phis, induction, outside[0]); !ok {
		return LoopInfo{}, unsupportedf(hb.Source, "induction phi lacks preheader input")
	}
	return LoopInfo{
		Header:         header,
		Latch:          latches[0],
		Latches:        append([]BlockID(nil), latches...),
		BodyEntry:      bodyEntry,
		Exit:           exit,
		InductionPhi:   induction,
		ConditionValue: condValue,
		Bound:          bound,
		Compare:        condIns.Kind,
		Step:           step,
		ConditionDelta: condDelta,
	}, nil
}

func (a *analyzer) advanceDelta(ins *Instr, p ValueID) (int, bool) {
	if ins == nil || len(ins.Args) != 2 {
		return 0, false
	}
	switch ins.Kind {
	case OpAdd:
		if ins.Args[0] == p {
			if k, ok := a.constInt(ins.Args[1]); ok {
				return int(k), true
			}
		}
		if ins.Args[1] == p {
			if k, ok := a.constInt(ins.Args[0]); ok {
				return int(k), true
			}
		}
	case OpSub:
		if ins.Args[0] == p {
			if k, ok := a.constInt(ins.Args[1]); ok {
				return int(-k), true
			}
		}
	}
	return 0, false
}

func phiInputFor(phis *[]Instr, result ValueID, pred BlockID) (ValueID, bool) {
	for i := range *phis {
		phi := &(*phis)[i]
		if len(phi.Results) != 1 || phi.Results[0] != result {
			continue
		}
		for _, in := range phi.PhiInputs {
			if in.Block == pred {
				return in.Value, true
			}
		}
	}
	return "", false
}

func (a *analyzer) analyzeRecursion() error {
	type selfCall struct {
		block BlockID
		ins   *Instr
	}
	var calls []selfCall
	for i := range a.f.Blocks {
		b := &a.f.Blocks[i]
		for j := range b.Instrs {
			ins := &b.Instrs[j]
			if ins.Kind == OpCall && ins.Callee == a.f.ID {
				calls = append(calls, selfCall{block: b.ID, ins: ins})
			}
		}
	}
	if len(calls) == 0 {
		return nil
	}
	if len(a.f.Params) == 0 {
		return unsupportedf(a.f.Source, "recursive function has no parameters")
	}
	// Find a parameter strictly decreased by every self call.
	decIdx := -1
	for i := range a.f.Params {
		if !a.reg.isInteger(a.f.Params[i].Type) {
			continue
		}
		paramID := ValueID("")
		for _, v := range a.f.Values {
			if v.Kind == ValueParam && v.ParamIndex == i {
				paramID = v.ID
				break
			}
		}
		if paramID == "" {
			continue
		}
		allDec := true
		for _, call := range calls {
			if len(call.ins.Args) != len(a.f.Params) {
				allDec = false
				break
			}
			if !a.isStrictDecrease(paramID, call.ins.Args[i]) {
				allDec = false
				break
			}
		}
		if allDec {
			decIdx = i
			break
		}
	}
	if decIdx < 0 {
		return unsupportedf(a.f.Source, "recursion does not strictly decrease any signed 64-bit integer parameter")
	}
	paramID := ValueID("")
	for _, v := range a.f.Values {
		if v.Kind == ValueParam && v.ParamIndex == decIdx {
			paramID = v.ID
			break
		}
	}
	// Require an entry guard that sends non-positive values to a base path
	// containing no self calls.
	entry := a.blocks[a.f.Entry]
	if entry == nil || entry.Term.Kind != TermBranch {
		return unsupportedf(a.f.Source, "recursion requires an entry guard on the decreasing parameter")
	}
	condIns, ok := a.producer(entry.Term.Cond)
	if !ok {
		return unsupportedf(a.f.Source, "recursion entry guard is malformed")
	}
	if loc, ok := a.defs[entry.Term.Cond]; !ok || loc.block != a.f.Entry {
		return unsupportedf(a.f.Source, "recursion entry guard must be computed in the entry block")
	}
	baseIsTrue, ok := a.guardPolarity(condIns, paramID)
	if !ok {
		return unsupportedf(a.f.Source, "unsupported recursion base guard; expected comparison of the decreasing parameter with 0 or 1")
	}
	baseSucc := entry.Term.IfFalse
	recSucc := entry.Term.IfTrue
	if baseIsTrue {
		baseSucc, recSucc = entry.Term.IfTrue, entry.Term.IfFalse
	}
	// Base path must not reach any self call (and must terminate without
	// re-entering the guard).
	baseBlocks := a.cfg.reachableFrom(baseSucc, map[BlockID]bool{a.f.Entry: true})
	for _, call := range calls {
		if baseBlocks[call.block] {
			return unsupportedf(a.f.Source, "recursive self-call is reachable from the base-case branch")
		}
	}
	recBlocks := a.cfg.reachableFrom(recSucc, map[BlockID]bool{a.f.Entry: true})
	for _, call := range calls {
		if !recBlocks[call.block] {
			return unsupportedf(a.f.Source, "recursive self-call is not dominated by the entry guard")
		}
	}
	a.f.Recursion = &Recursion{DecreasingParam: decIdx, SelfCalls: len(calls)}
	return nil
}

func (a *analyzer) isStrictDecrease(paramID, argID ValueID) bool {
	ins, ok := a.producer(argID)
	if !ok {
		return false
	}
	_, ok = decreaseK(ins, paramID, a)
	return ok
}

func decreaseK(ins *Instr, p ValueID, a *analyzer) (int64, bool) {
	if ins == nil || len(ins.Args) != 2 {
		return 0, false
	}
	switch ins.Kind {
	case OpSub:
		if ins.Args[0] == p {
			if k, ok := a.constInt(ins.Args[1]); ok && k >= 1 {
				return k, true
			}
		}
	case OpAdd:
		if ins.Args[0] == p {
			if k, ok := a.constInt(ins.Args[1]); ok && k <= -1 {
				return -k, true
			}
		}
		if ins.Args[1] == p {
			if k, ok := a.constInt(ins.Args[0]); ok && k <= -1 {
				return -k, true
			}
		}
	}
	return 0, false
}

// guardPolarity recognizes a comparison of param d with 0 or 1 that sends
// non-positive values to one branch. It returns whether the true branch is the
// base branch.
func (a *analyzer) guardPolarity(ins *Instr, p ValueID) (bool, bool) {
	if ins == nil || len(ins.Args) != 2 {
		return false, false
	}
	x, y := ins.Args[0], ins.Args[1]
	is := func(id ValueID, want int64) bool {
		k, ok := a.constInt(id)
		return ok && k == want
	}
	switch ins.Kind {
	case OpLe:
		if x == p && is(y, 0) {
			return true, true // d <= 0 -> base
		}
	case OpLt:
		if x == p && is(y, 1) {
			return true, true // d < 1 -> base
		}
		if is(x, 1) && y == p {
			return false, true // 1 < d -> recursive; d <= 1 -> base (recursive implies d>0)
		}
	case OpGe:
		if is(x, 0) && y == p {
			return true, true // 0 >= d -> base
		}
		if x == p && is(y, 1) {
			return false, true // d >= 1 -> recursive; d <= 0 -> base
		}
	case OpGt:
		if is(x, 1) && y == p {
			return true, true // 1 > d -> base
		}
		if x == p && is(y, 0) {
			return false, true // d > 0 -> recursive; d <= 0 -> base
		}
	}
	return false, false
}
