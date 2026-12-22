package gosem

import (
	"errors"
	"testing"
)

func blockByID(t *testing.T, fn *Function, id BlockID) *Block {
	t.Helper()
	for i := range fn.Blocks {
		if fn.Blocks[i].ID == id {
			return &fn.Blocks[i]
		}
	}
	t.Fatalf("block %q not found in %v", id, blockIDs(fn))
	return nil
}

func blockIDs(fn *Function) []BlockID {
	out := make([]BlockID, 0, len(fn.Blocks))
	for i := range fn.Blocks {
		out = append(out, fn.Blocks[i].ID)
	}
	return out
}

func phiByResult(t *testing.T, b *Block, result ValueID) *Instr {
	t.Helper()
	found := 0
	var match *Instr
	for i := range b.Phis {
		if len(b.Phis[i].Results) == 1 && b.Phis[i].Results[0] == result {
			found++
			match = &b.Phis[i]
		}
	}
	if found != 1 {
		t.Fatalf("block %s has %d phis for %q, want 1", b.ID, found, result)
	}
	return match
}

func TestNestedContainerMutationVersionIsolation(t *testing.T) {
	src := `package p

func NestedSlice(flag bool) int {
	xs := []int{0, 1}
	xs[0] = 1
	if flag {
		xs[1] = 2
	}
	return xs[0]
}

func NestedMap(flag bool) int {
	m := make(map[string]int)
	m["a"] = 1
	if flag {
		m["b"] = 2
	}
	return len(m)
}
`
	_, pkg := writeTempPackage(t, map[string]string{"main.go": src})

	sliceMod, err := Extract(pkg, EntrySpec{Name: "NestedSlice"})
	if err != nil {
		t.Fatalf("extract NestedSlice: %v", err)
	}
	if err := sliceMod.Validate(); err != nil {
		t.Fatalf("validate NestedSlice: %v", err)
	}
	sfn := moduleFunc(t, sliceMod, sliceMod.Entry)
	b0 := blockByID(t, sfn, BlockID("b0"))
	b1 := blockByID(t, sfn, BlockID("b1"))
	b2 := blockByID(t, sfn, BlockID("b2"))
	if len(b0.Instrs) != 2 || b0.Instrs[1].Kind != OpSliceSet || len(b0.Instrs[1].Results) != 1 {
		t.Fatalf("b0 instrs = %+v, want sliceLit + sliceSet", b0.Instrs)
	}
	initialVersion := b0.Instrs[1].Results[0]
	if len(b1.Instrs) != 1 || b1.Instrs[0].Kind != OpSliceSet || len(b1.Instrs[0].Args) != 3 || b1.Instrs[0].Args[0] != initialVersion {
		t.Fatalf("b1 sliceSet = %+v, want base arg %s", b1.Instrs, initialVersion)
	}
	if len(b1.Instrs[0].Results) != 1 {
		t.Fatalf("b1 sliceSet results = %v", b1.Instrs[0].Results)
	}
	branchVersion := b1.Instrs[0].Results[0]
	if len(b2.Phis) != 1 || len(b2.Phis[0].Results) != 1 {
		t.Fatalf("b2 phis = %+v, want one version phi", b2.Phis)
	}
	phi := phiByResult(t, b2, b2.Phis[0].Results[0])
	if len(phi.PhiInputs) != 2 ||
		phi.PhiInputs[0].Block != BlockID("b0") || phi.PhiInputs[0].Value != initialVersion ||
		phi.PhiInputs[1].Block != BlockID("b1") || phi.PhiInputs[1].Value != branchVersion {
		t.Fatalf("b2 phi inputs = %+v, want b0:%s and b1:%s", phi.PhiInputs, initialVersion, branchVersion)
	}
	if len(b2.Instrs) != 1 || b2.Instrs[0].Kind != OpSliceGet || b2.Instrs[0].Args[0] != phi.Results[0] {
		t.Fatalf("b2 sliceGet = %+v, want phi result %s", b2.Instrs, phi.Results[0])
	}

	mapMod, err := Extract(pkg, EntrySpec{Name: "NestedMap"})
	if err != nil {
		t.Fatalf("extract NestedMap: %v", err)
	}
	if err := mapMod.Validate(); err != nil {
		t.Fatalf("validate NestedMap: %v", err)
	}
	mfn := moduleFunc(t, mapMod, mapMod.Entry)
	mb0 := blockByID(t, mfn, BlockID("b0"))
	mb1 := blockByID(t, mfn, BlockID("b1"))
	mb2 := blockByID(t, mfn, BlockID("b2"))
	if len(mb0.Instrs) != 2 || mb0.Instrs[1].Kind != OpMapInsert || len(mb0.Instrs[1].Results) != 1 {
		t.Fatalf("mb0 instrs = %+v, want mapMake + mapInsert", mb0.Instrs)
	}
	mapBase := mb0.Instrs[1].Results[0]
	if len(mb1.Instrs) != 1 || mb1.Instrs[0].Kind != OpMapInsert || len(mb1.Instrs[0].Args) != 3 || mb1.Instrs[0].Args[0] != mapBase {
		t.Fatalf("mb1 mapInsert = %+v, want base arg %s", mb1.Instrs, mapBase)
	}
	if len(mb1.Instrs[0].Results) != 1 {
		t.Fatalf("mb1 mapInsert results = %v", mb1.Instrs[0].Results)
	}
	mapBranch := mb1.Instrs[0].Results[0]
	if len(mb2.Phis) != 1 || len(mb2.Phis[0].Results) != 1 {
		t.Fatalf("mb2 phis = %+v, want one version phi", mb2.Phis)
	}
	mapPhi := phiByResult(t, mb2, mb2.Phis[0].Results[0])
	if len(mapPhi.PhiInputs) != 2 ||
		mapPhi.PhiInputs[0].Block != BlockID("b0") || mapPhi.PhiInputs[0].Value != mapBase ||
		mapPhi.PhiInputs[1].Block != BlockID("b1") || mapPhi.PhiInputs[1].Value != mapBranch {
		t.Fatalf("mb2 phi inputs = %+v, want b0:%s and b1:%s", mapPhi.PhiInputs, mapBase, mapBranch)
	}
	if len(mb2.Instrs) != 1 || mb2.Instrs[0].Kind != OpMapLen || mb2.Instrs[0].Args[0] != mapPhi.Results[0] {
		t.Fatalf("mb2 mapLen = %+v, want phi result %s", mb2.Instrs, mapPhi.Results[0])
	}
}

func TestLoopExitUsesLoopHeaderVersionPhi(t *testing.T) {
	src := `package p

func LoopMut(n int) int {
	ys := []int{0, 1}
	for i := 0; i < n; i++ {
		ys[0] = i
	}
	return ys[0]
}
`
	_, pkg := writeTempPackage(t, map[string]string{"main.go": src})
	mod, err := Extract(pkg, EntrySpec{Name: "LoopMut"})
	if err != nil {
		t.Fatalf("extract LoopMut: %v", err)
	}
	if err := mod.Validate(); err != nil {
		t.Fatalf("validate LoopMut: %v", err)
	}
	fn := moduleFunc(t, mod, mod.Entry)
	preheader := blockByID(t, fn, BlockID("b0"))
	header := blockByID(t, fn, BlockID("b1"))
	body := blockByID(t, fn, BlockID("b2"))
	exit := blockByID(t, fn, BlockID("b3"))
	if len(preheader.Instrs) != 1 || preheader.Instrs[0].Kind != OpSliceLit || len(preheader.Instrs[0].Results) != 1 {
		t.Fatalf("preheader instrs = %+v, want sliceLit", preheader.Instrs)
	}
	initial := preheader.Instrs[0].Results[0]
	if len(body.Instrs) != 2 || body.Instrs[0].Kind != OpSliceSet || len(body.Instrs[0].Args) != 3 {
		t.Fatalf("body instrs = %+v, want sliceSet + increment", body.Instrs)
	}
	if len(body.Instrs[0].Results) != 1 {
		t.Fatalf("body sliceSet results = %v", body.Instrs[0].Results)
	}
	updated := body.Instrs[0].Results[0]
	var loopVersion ValueID
	found := 0
	for i := range header.Phis {
		phi := &header.Phis[i]
		if len(phi.Results) != 1 {
			continue
		}
		if len(phi.PhiInputs) == 2 && phi.PhiInputs[0].Value == initial && phi.PhiInputs[1].Value == updated {
			found++
			loopVersion = phi.Results[0]
		}
	}
	if found != 1 {
		t.Fatalf("header phis = %+v, want one slice version phi from %s to %s", header.Phis, initial, updated)
	}
	if body.Instrs[0].Args[0] != loopVersion {
		t.Fatalf("body sliceSet base = %s, want loop header version phi %s", body.Instrs[0].Args[0], loopVersion)
	}
	if len(exit.Instrs) != 1 || exit.Instrs[0].Kind != OpSliceGet || len(exit.Instrs[0].Args) != 2 || exit.Instrs[0].Args[0] != loopVersion {
		t.Fatalf("exit sliceGet = %+v, want loop header version phi %s", exit.Instrs, loopVersion)
	}
}

func TestRejectionsIsolatedSemanticFeatures(t *testing.T) {
	cases := map[string]string{
		"param slice mutation": `package p

func F(xs []int, i int) int {
	xs[i] = 1
	return xs[i]
}
`,
		"alias mutation": `package p

func F(xs []int) int {
	ys := xs
	ys[0] = 1
	return ys[0]
}
`,
		"append alias mutation": `package p

func F(xs []int) []int {
	ys := append(xs, 1)
	ys[0] = 2
	return ys
}
`,
		"map iteration": `package p

func F(m map[string]int) int {
	s := 0
	for _, v := range m {
		s += v
	}
	return s
}
`,
		"non-strict loop": `package p

func F(n int) int {
	s := 0
	for i := 0; i <= n; i++ {
		s += i
	}
	return s
}
`,
		"non-shrinking recursion": `package p

func F(n int) int {
	if n <= 0 {
		return 0
	}
	return F(n)
}
`,
		"mutual recursion": `package p

func F(n int) int {
	if n <= 0 {
		return 0
	}
	return G(n - 1)
}

func G(n int) int {
	if n <= 0 {
		return 0
	}
	return F(n - 1)
}
`,
		"pointer parameter write": `package p

func F(p *int) {
	*p = 1
}
`,
		"global mutation": `package p

var Global int

func F() int {
	Global++
	return Global
}
`,
	}
	for name, source := range cases {
		t.Run(name, func(t *testing.T) {
			_, pkg := writeTempPackage(t, map[string]string{"main.go": source})
			mod, err := Extract(pkg, EntrySpec{Name: "F"})
			if err == nil {
				t.Fatalf("expected isolated rejection, got module entry %s", mod.Entry)
			}
			if !errors.Is(err, ErrUnsupported) {
				t.Fatalf("error does not wrap ErrUnsupported: %v", err)
			}
		})
	}
}

func TestSupportedEarlyLoopExitExtraction(t *testing.T) {
	src := `package p

func BreakLoop(n int) int {
	s := 0
	for i := 0; i < n; i++ {
		if i == 2 {
			break
		}
		s += i
	}
	return s
}
`
	_, pkg := writeTempPackage(t, map[string]string{"main.go": src})
	mod, err := Extract(pkg, EntrySpec{Name: "BreakLoop"})
	if err != nil {
		t.Fatalf("extract BreakLoop: %v", err)
	}
	if err := mod.Validate(); err != nil {
		t.Fatalf("validate BreakLoop: %v", err)
	}
	fn := moduleFunc(t, mod, mod.Entry)
	if len(fn.Loops) != 1 || fn.Loops[0].Compare != OpLt || fn.Loops[0].Step != 1 {
		t.Fatalf("BreakLoop loops = %+v, want strict increasing loop", fn.Loops)
	}
	if fn.Loops[0].Exit == "" {
		t.Fatalf("BreakLoop loop exit = %+v, want acyclic exit", fn.Loops[0])
	}
}
