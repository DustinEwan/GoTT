package gosem

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
)

func writeTempPackage(t *testing.T, files map[string]string) (string, *packages.Package) {
	t.Helper()
	t.Setenv("GOPROXY", "off")
	dir := t.TempDir()
	if _, ok := files["go.mod"]; !ok {
		files["go.mod"] = "module example.test/case\n\ngo 1.22\n"
	}
	for name, content := range files {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	pkg, err := Load(dir, ".")
	if err != nil {
		t.Fatalf("Load: %v", err)
	}
	return dir, pkg
}

func extractTemp(t *testing.T, files map[string]string, entry EntrySpec) (*Module, error) {
	t.Helper()
	_, pkg := writeTempPackage(t, files)
	return Extract(pkg, entry)
}

func mustExtract(t *testing.T, dir, entryName string) *Module {
	t.Helper()
	mod, err := LoadAndExtract(dir, ".", EntrySpec{Name: entryName})
	if err != nil {
		t.Fatalf("extract %s: %v", entryName, err)
	}
	if err := mod.Validate(); err != nil {
		t.Fatalf("validate %s: %v", entryName, err)
	}
	return mod
}

const positiveSource = `package sample

import (
	"slices"
	"strings"
)

type Flag bool
type Score int64
type Label string
type Status string
type MySlice []int

type Child struct {
	Value int
}

type Config struct {
	Limit  Score
	Strict bool
	Label  Label
}

type Holder struct {
	Config Config
	Items  []int
}

func Branch(x int, ok bool, s string) int {
	if x < 0 {
		return -x
	}
	if ok && s != "" {
		return x + 1
	}
	switch x {
	case 0:
		return 1
	case 1, 2:
		return 2
	default:
		return x
	}
}

func Loop(n int) int {
	sum := 0
	for i := 0; i < n; i++ {
		sum += i
	}
	return sum
}

func RangeSlice(xs []int) int {
	sum := 0
	for i := range xs {
		if xs[i] > 0 {
			sum += xs[i]
		}
	}
	return sum
}

func RangeSliceValue(xs []int) int {
	sum := 0
	for _, v := range xs {
		sum += v
	}
	return sum
}

func Countdown(n int) int {
	sum := 0
	for i := 10; i > n; i-- {
		sum += i
	}
	return sum
}

func RecSum(n int) int {
	if n <= 0 {
		return 0
	}
	return n + RecSum(n-1)
}

func RecEven(n int) int {
	if n < 1 {
		return 0
	}
	return 1 + RecEven(n-2)
}

func (c Config) Total(extra int) int {
	return int(c.Limit) + extra
}

func (c *Child) Get() int {
	if c == nil {
		return 0
	}
	return c.Value
}

func StructUpdate(c Config, extra int) Config {
	c.Limit += Score(extra)
	c.Strict = !c.Strict
	return c
}

func StructGet(c Config) string {
	if !c.Strict {
		return strings.TrimSpace(string(c.Label))
	}
	return ""
}

func NestedStruct(h Holder, v int) int {
	u := h
	u.Config.Limit += Score(v)
	return int(u.Config.Limit) + len(u.Items)
}

func SliceOps(xs []int, i int) []int {
	zs := make([]int, 0, 4)
	zs = append(zs, 1, 2)
	zs = append(zs, xs...)
	zs = slices.Clone(zs)
	zs[i] = zs[i] + 1
	lit := []int{3, 4, 5}
	lit[1] = 9
	return append(zs, lit...)
}

func DynamicMake(n int) []int {
	s := make([]int, n)
	s = slices.Clone(s)
	return s
}

func SliceLenNil(xs []int) int {
	if xs == nil {
		return 0
	}
	return len(xs)
}

func MapOps(m map[string]int, k string) (int, bool) {
	out := make(map[string]int)
	out[k] = 1
	out[k] += 2
	delete(out, "x")
	v, ok := out[k]
	if len(out) > 0 {
		return v, ok
	}
	return 0, false
}

type MyMap map[string]int

func MapLiteral() map[Label]bool {
	return map[Label]bool{"a": true, "b": false}
}

func MapNamedLiteral() MyMap {
	return MyMap{"k": 3}
}

func MapNilLookup(m map[string]int, k string) (int, bool) {
	v, ok := m[k]
	return v, ok
}

func Parse(s string) (string, bool) {
	t := strings.TrimSpace(s)
	if strings.EqualFold(t, "YES") {
		return strings.ToLower(t), strings.HasPrefix(t, "Y")
	}
	return s, strings.Contains(t, "no")
}

func Ptr(p *int) int {
	if p == nil {
		return -1
	}
	return *p
}

func NewChild(v int) *Child {
	c := &Child{Value: v}
	c.Value = c.Value + 1
	return c
}

func ZeroStruct() Config {
	return Config{}
}

func DivMod(a, b int) (int, int) {
	return a / b, a % b
}

func BoolOps(a, b bool) bool {
	return (a && !b) || (a != b)
}

func StringBytes() string {
	return "hé\x00\xff"
}

func helperAdd(a, b int) int { return a + b }
func helperDouble(a int) int { return a * 2 }

func HelperUse(x int) int {
	return helperAdd(x, 2) + helperDouble(x)
}

func NamedOps(s Score, m MySlice) int {
	m2 := append(MySlice{}, m...)
	return int(s) + len(m2)
}

func LoopNoIterations(n int) int {
	sum := 0
	for i := 0; i < n; i++ {
		sum += i
	}
	return sum
}
`

func TestPositiveExtraction(t *testing.T) {
	dir, pkg := writeTempPackage(t, map[string]string{
		"go.mod":    "module example.test/sample\n\ngo 1.22\n",
		"sample.go": positiveSource,
	})
	entries := []string{
		"Branch", "Loop", "RangeSlice", "RangeSliceValue", "Countdown", "RecSum", "RecEven",
		"Total", "Get", "StructUpdate", "StructGet", "NestedStruct", "SliceOps", "DynamicMake", "SliceLenNil",
		"MapOps", "MapLiteral", "MapNamedLiteral", "MapNilLookup", "Parse", "Ptr", "NewChild",
		"ZeroStruct", "DivMod", "BoolOps", "StringBytes", "HelperUse", "NamedOps",
	}
	for _, name := range entries {
		if name == "Total" {
			mod, err := ExtractMethod(pkg, "Config", "Total")
			if err != nil {
				t.Fatalf("ExtractMethod Config.Total: %v", err)
			}
			if err := mod.Validate(); err != nil {
				t.Fatalf("validate method: %v", err)
			}
			fn := moduleFunc(t, mod, mod.Entry)
			if len(fn.Params) != 2 || !fn.Params[0].Receiver || fn.Params[0].Name == "" {
				t.Fatalf("method receiver not explicit first param: %+v", fn.Params)
			}
			continue
		}
		if name == "Get" {
			mod, err := Extract(pkg, EntrySpec{Name: "Get", Receiver: "*Child"})
			if err != nil {
				t.Fatalf("extract Get: %v", err)
			}
			if err := mod.Validate(); err != nil {
				t.Fatalf("validate Get: %v", err)
			}
			fn := moduleFunc(t, mod, mod.Entry)
			if len(fn.Params) == 0 || !fn.Params[0].Receiver || fn.Params[0].Type != "pointer(named:example.test/sample.Child)" {
				t.Fatalf("pointer receiver param wrong: %+v", fn.Params)
			}
			continue
		}
		mod := mustExtract(t, dir, name)
		if mod.Package.Path != "example.test/sample" || mod.Package.Name != "sample" {
			t.Fatalf("package info wrong: %+v", mod.Package)
		}
		if mod.Schema != Schema {
			t.Fatalf("schema = %q", mod.Schema)
		}
		if len(mod.Sources) != 1 || mod.Sources[0].Name != "sample.go" {
			t.Fatalf("sources = %+v", mod.Sources)
		}
		sum := sha256.Sum256([]byte(positiveSource))
		if mod.Sources[0].SHA256 != hex.EncodeToString(sum[:]) {
			t.Fatalf("source hash mismatch: %s", mod.Sources[0].SHA256)
		}
		if !strings.HasSuffix(mod.Entry, "."+name) {
			t.Fatalf("entry ID = %q", mod.Entry)
		}
	}

	mod := mustExtract(t, dir, "HelperUse")
	if len(mod.Functions) != 3 {
		t.Fatalf("helper closure has %d functions, want 3", len(mod.Functions))
	}
	ops := map[Op]bool{}
	for _, fn := range mod.Functions {
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				ops[ins.Kind] = true
			}
		}
	}
	for _, want := range []Op{OpCall, OpAdd, OpMul} {
		if !ops[want] {
			t.Fatalf("HelperUse missing op %s", want)
		}
	}

	loop := moduleFunc(t, mustExtract(t, dir, "Loop"), mustExtract(t, dir, "Loop").Entry)
	if len(loop.Loops) != 1 {
		t.Fatalf("Loop loops = %+v", loop.Loops)
	}
	li := loop.Loops[0]
	if li.Compare != OpLt || li.Step != 1 || li.ConditionDelta != 0 {
		t.Fatalf("Loop info = %+v", li)
	}
	rangeMod := mustExtract(t, dir, "RangeSlice")
	rfn := moduleFunc(t, rangeMod, rangeMod.Entry)
	if len(rfn.Loops) != 1 {
		t.Fatalf("RangeSlice loops = %+v", rfn.Loops)
	}
	rli := rfn.Loops[0]
	if rli.Compare != OpLt || rli.Step != 1 || rli.ConditionDelta != 1 || rli.ConditionValue == rli.InductionPhi {
		t.Fatalf("RangeSlice loop info = %+v", rli)
	}
	countMod := mustExtract(t, dir, "Countdown")
	cfn := moduleFunc(t, countMod, countMod.Entry)
	if len(cfn.Loops) != 1 || cfn.Loops[0].Compare != OpGt || cfn.Loops[0].Step != -1 {
		t.Fatalf("Countdown loops = %+v", cfn.Loops)
	}
	for _, recName := range []string{"RecSum", "RecEven"} {
		recMod := mustExtract(t, dir, recName)
		rfn := moduleFunc(t, recMod, recMod.Entry)
		if rfn.Recursion == nil || rfn.Recursion.DecreasingParam != 0 || rfn.Recursion.SelfCalls < 1 {
			t.Fatalf("%s recursion = %+v", recName, rfn.Recursion)
		}
	}

	assertHasOp(t, mustExtract(t, dir, "SliceOps"), OpSliceLit)
	assertHasOp(t, mustExtract(t, dir, "DynamicMake"), OpSliceMake)
	assertHasOp(t, mustExtract(t, dir, "SliceOps"), OpSliceAppendSlice)
	assertHasOp(t, mustExtract(t, dir, "SliceOps"), OpSliceClone)
	assertHasOp(t, mustExtract(t, dir, "SliceOps"), OpSliceGet)
	assertHasOp(t, mustExtract(t, dir, "SliceOps"), OpSliceSet)
	assertHasOp(t, mustExtract(t, dir, "SliceLenNil"), OpSliceLen)
	assertHasOp(t, mustExtract(t, dir, "MapOps"), OpMapMake)
	assertHasOp(t, mustExtract(t, dir, "MapOps"), OpMapInsert)
	assertHasOp(t, mustExtract(t, dir, "MapOps"), OpMapLookupZero)
	assertHasOp(t, mustExtract(t, dir, "MapOps"), OpMapContains)
	assertHasOp(t, mustExtract(t, dir, "MapOps"), OpMapDelete)
	assertHasOp(t, mustExtract(t, dir, "MapOps"), OpMapLen)
	assertHasOp(t, mustExtract(t, dir, "Parse"), OpStringTrimSpace)
	assertHasOp(t, mustExtract(t, dir, "Parse"), OpStringEqualFold)
	assertHasOp(t, mustExtract(t, dir, "Parse"), OpStringToLower)
	assertHasOp(t, mustExtract(t, dir, "Parse"), OpStringHasPrefix)
	assertHasOp(t, mustExtract(t, dir, "Parse"), OpStringContains)
	assertHasOp(t, mustExtract(t, dir, "DivMod"), OpDiv)
	assertHasOp(t, mustExtract(t, dir, "DivMod"), OpRem)
	assertHasOp(t, mustExtract(t, dir, "Ptr"), OpIsNil)
	assertHasOp(t, mustExtract(t, dir, "Ptr"), OpDeref)
	assertHasOp(t, mustExtract(t, dir, "NewChild"), OpPointer)
	assertHasOp(t, mustExtract(t, dir, "StructUpdate"), OpStructGet)
	assertHasOp(t, mustExtract(t, dir, "StructUpdate"), OpStructUpdate)
	assertHasOp(t, mustExtract(t, dir, "NestedStruct"), OpStructUpdate)

	stringMod := mustExtract(t, dir, "StringBytes")
	fn := moduleFunc(t, stringMod, stringMod.Entry)
	foundString := false
	for _, v := range fn.Values {
		if v.Kind == ValueConst && v.Const != nil && v.Const.Kind == ConstString {
			foundString = true
			if got, want := []byte(v.Const.String), []byte("hé\x00\xff"); string(got) != string(want) {
				t.Fatalf("string constant bytes = % x, want % x", got, want)
			}
		}
	}
	if !foundString {
		t.Fatal("StringBytes missing string constant")
	}

	zeroMod := mustExtract(t, dir, "ZeroStruct")
	foundZero := false
	for _, v := range moduleFunc(t, zeroMod, zeroMod.Entry).Values {
		if v.Const != nil && v.Const.Kind == ConstZero {
			foundZero = true
		}
	}
	if !foundZero {
		t.Fatal("ZeroStruct missing zero constant")
	}

	divMod := mustExtract(t, dir, "DivMod")
	dfn := moduleFunc(t, divMod, divMod.Entry)
	if len(dfn.Results) != 2 {
		t.Fatalf("DivMod results = %v", dfn.Results)
	}

	// Source positions should point into the base file, never the temp dir.
	for _, fn := range mod.Functions {
		if fn.Source.File != "sample.go" || fn.Source.Line <= 0 {
			t.Fatalf("bad source position: %+v", fn.Source)
		}
	}
}

func moduleFunc(t *testing.T, mod *Module, id string) *Function {
	t.Helper()
	if mod == nil {
		t.Fatal("nil module")
	}
	for i := range mod.Functions {
		if mod.Functions[i].ID == id {
			return &mod.Functions[i]
		}
	}
	t.Fatalf("function %q not found in %v", id, funcIDs(mod))
	return nil
}

func funcIDs(mod *Module) []string {
	out := make([]string, 0, len(mod.Functions))
	for _, fn := range mod.Functions {
		out = append(out, fn.ID)
	}
	return out
}

func assertHasOp(t *testing.T, mod *Module, want Op) {
	t.Helper()
	for _, fn := range mod.Functions {
		for _, b := range fn.Blocks {
			for _, ins := range b.Instrs {
				if ins.Kind == want {
					return
				}
			}
		}
	}
	t.Fatalf("module %s (%s) missing op %s", mod.Entry, funcIDs(mod), want)
}

func TestDeterministicHashingAndTempPathIndependence(t *testing.T) {
	files := map[string]string{"main.go": "package p\n\nfunc F(a int) int {\n\tif a > 0 {\n\t\treturn a\n\t}\n\treturn 0\n}\n"}
	mod1, err := extractTemp(t, files, EntrySpec{Name: "F"})
	if err != nil {
		t.Fatalf("extract 1: %v", err)
	}
	mod2, err := extractTemp(t, files, EntrySpec{Name: "F"})
	if err != nil {
		t.Fatalf("extract 2: %v", err)
	}
	h1, err := mod1.Hash()
	if err != nil {
		t.Fatal(err)
	}
	h2, err := mod2.Hash()
	if err != nil {
		t.Fatal(err)
	}
	if h1 != h2 {
		t.Fatalf("hash depends on temp path or repeat: %s vs %s", h1, h2)
	}
	b1, _ := mod1.CanonicalBytes()
	b2, _ := mod2.CanonicalBytes()
	if string(b1) != string(b2) {
		t.Fatal("canonical bytes differ across temp dirs")
	}
	if mod1.Sources[0].Path == mod2.Sources[0].Path {
		t.Fatal("diagnostic source paths unexpectedly equal")
	}
	var decoded Module
	if err := json.Unmarshal(b1, &decoded); err != nil {
		t.Fatalf("canonical bytes not valid JSON: %v", err)
	}
	if err := decoded.Validate(); err != nil {
		t.Fatalf("decoded module invalid: %v", err)
	}

	// Changing source bytes must change both the source hash and module hash.
	files["main.go"] = strings.Replace(files["main.go"], "return 0", "return 1", 1)
	mod3, err := extractTemp(t, files, EntrySpec{Name: "F"})
	if err != nil {
		t.Fatalf("extract 3: %v", err)
	}
	h3, _ := mod3.Hash()
	if h3 == h1 {
		t.Fatal("module hash did not change with source change")
	}
	if mod3.Sources[0].SHA256 == mod1.Sources[0].SHA256 {
		t.Fatal("source hash did not change")
	}
}

const rejectSource = `package reject

import (
	"strings"
)

var Global = 5

type Child struct {
	Value int
}

type I interface {
	M() int
}

type S struct {
	A []int
}

type MySlice []int

func UseGlobal() int { return Global }

func MutateGlobal() int {
	Global++
	return Global
}

func Closure() int {
	f := func() int { return 1 }
	return f()
}

func ClosureCapture(x int) int {
	f := func() int { return x }
	return f()
}

func UseInterface(x I) int {
	if x == nil {
		return 0
	}
	return x.M()
}

func UseAny(x any) bool { return x == nil }

func Generic[T any](x T) int { return 1 }

func Variadic(xs ...int) int { return len(xs) }

func Goroutine() {
	ch := make(chan int)
	go func() { ch <- 1 }()
	<-ch
}

func SelectChan() {
	ch := make(chan int, 1)
	select {
	case <-ch:
	default:
	}
}

func MapRange(m map[string]int) int {
	s := 0
	for _, v := range m {
		s += v
	}
	return s
}

func StringRange(s string) int {
	n := 0
	for _, r := range s {
		n += int(r)
	}
	return n
}

func SliceParamMut(xs []int, i int) int {
	xs[i] = 1
	return xs[i]
}

func MapParamMut(m map[string]int) {
	m["a"] = 1
}

func MapParamDelete(m map[string]int) {
	delete(m, "a")
}

func PointerParamWrite(p *int) {
	*p = 1
}

func PointerFieldWrite(p *Child) {
	p.Value = 1
}

func PointerEq(a, b *int) bool { return a == b }

func PointerNeq(a, b *int) bool { return a != b }

func SliceParamAliasMut(xs []int) []int {
	ys := xs
	ys[0] = 1
	return ys
}

func AppendMut(xs []int) []int {
	ys := append(xs, 1)
	ys[0] = 2
	return ys
}

func AppendFreshMut() []int {
	a := []int{1}
	b := append(a, 2)
	b[0] = 3
	return b
}

func StoredAlias() ([]int, S) {
	a := []int{1}
	s := S{A: a}
	a[0] = 2
	return a, s
}

func ConvertAlias() []int {
	a := []int{1}
	b := MySlice(a)
	b[0] = 2
	return b
}

func idSlice(xs []int) []int { return xs }

func HelperAliasMut() []int {
	a := []int{1}
	b := idSlice(a)
	b[0] = 2
	return a
}

func UnsupportedInt32(x int32) int32 { return x + 1 }

func UnsupportedUint(x uint) uint { return x + 1 }

func UnsupportedFloat(x float64) float64 { return x + 1 }

func UnsupportedArray(a [3]int) int { return a[0] }

func UnsupportedFunc(f func(int) int) int { return f(1) }

func UnsupportedComplex(z complex128) complex128 { return z }

func ExternalCall(s string) string { return strings.Repeat(s, 2) }

func CopyBuiltin(xs []int) {
	copy(xs, xs)
}

func Infinite() {
	for {
	}
}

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

func NestedLoop(n int) int {
	s := 0
	for i := 0; i < n; i++ {
		for j := 0; j < n; j++ {
			s++
		}
	}
	return s
}

func NonUnitLoop(n int) int {
	s := 0
	for i := 0; i < n; i += 2 {
		s += i
	}
	return s
}

func NonStrictLoop(n int) int {
	s := 0
	for i := 0; i <= n; i++ {
		s += i
	}
	return s
}

func StepParamLoop(n, k int) int {
	s := 0
	for i := 0; i < n; i += k {
		s += i
	}
	return s
}

func BadRec(n int) int {
	if n <= 0 {
		return 0
	}
	return BadRec(n)
}

func BadRecIncrease(n int) int {
	if n <= 0 {
		return 0
	}
	return BadRecIncrease(n + 1)
}

func BadRecNoGuard(n int) int {
	if n > 10 {
		return 0
	}
	return BadRecNoGuard(n - 1)
}

func BadRecNegGuard(n int) int {
	if n < 0 {
		return 0
	}
	return BadRecNegGuard(n - 1)
}

func MutualA(n int) int {
	if n <= 0 {
		return 0
	}
	return MutualB(n - 1)
}

func MutualB(n int) int {
	if n <= 0 {
		return 0
	}
	return MutualA(n - 1)
}
`

func TestRejections(t *testing.T) {
	_, pkg := writeTempPackage(t, map[string]string{
		"go.mod":    "module example.test/reject\n\ngo 1.22\n",
		"reject.go": rejectSource,
	})
	if len(pkg.Errors) != 0 {
		t.Fatalf("reject fixture failed to load: %v", pkg.Errors)
	}
	cases := []struct {
		name string
		recv string
	}{
		{"UseGlobal", ""}, {"MutateGlobal", ""}, {"Closure", ""}, {"ClosureCapture", ""},
		{"UseInterface", ""}, {"UseAny", ""}, {"Generic", ""}, {"Variadic", ""},
		{"Goroutine", ""}, {"SelectChan", ""}, {"MapRange", ""}, {"StringRange", ""},
		{"SliceParamMut", ""}, {"MapParamMut", ""}, {"MapParamDelete", ""},
		{"PointerParamWrite", ""}, {"PointerFieldWrite", ""}, {"PointerEq", ""}, {"PointerNeq", ""},
		{"SliceParamAliasMut", ""}, {"AppendMut", ""}, {"AppendFreshMut", ""}, {"StoredAlias", ""},
		{"ConvertAlias", ""}, {"HelperAliasMut", ""}, {"UnsupportedInt32", ""}, {"UnsupportedUint", ""},
		{"UnsupportedFloat", ""}, {"UnsupportedArray", ""}, {"UnsupportedFunc", ""},
		{"UnsupportedComplex", ""},
		{"ExternalCall", ""}, {"CopyBuiltin", ""}, {"Infinite", ""},
		{"NestedLoop", ""}, {"NonUnitLoop", ""}, {"NonStrictLoop", ""}, {"StepParamLoop", ""},
		{"BadRec", ""}, {"BadRecIncrease", ""}, {"BadRecNoGuard", ""}, {"BadRecNegGuard", ""},
		{"MutualA", ""}, {"MutualB", ""},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			mod, err := Extract(pkg, EntrySpec{Name: tc.name, Receiver: tc.recv})
			if err == nil {
				t.Fatalf("expected rejection, got module entry %s", mod.Entry)
			}
			if !errors.Is(err, ErrUnsupported) {
				t.Fatalf("error does not wrap ErrUnsupported: %v", err)
			}
		})
	}
}

func TestRejectsUnsafeAndReflectImportsInIsolation(t *testing.T) {
	for name, tc := range map[string]struct {
		source string
		want   string
	}{
		"unsafe import": {
			source: "package p\n\nimport \"unsafe\"\n\nfunc F() int { return int(unsafe.Sizeof(0)) }\n",
			want:   "package unsafe is unsupported",
		},
		"reflect import": {
			source: "package p\n\nimport \"reflect\"\n\nfunc F(x int) bool { return reflect.ValueOf(x).IsValid() }\n",
			want:   "package reflect is unsupported",
		},
	} {
		t.Run(name, func(t *testing.T) {
			_, pkg := writeTempPackage(t, map[string]string{"main.go": tc.source})
			_, err := Extract(pkg, EntrySpec{Name: "F"})
			if !errors.Is(err, ErrUnsupported) {
				t.Fatalf("error = %v, want ErrUnsupported", err)
			}
			if !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("error = %v, want substring %q", err, tc.want)
			}
		})
	}
}

func TestExtractionRejectsBadPackagesAndEntries(t *testing.T) {
	t.Setenv("GOPROXY", "off")
	_, pkg := writeTempPackage(t, map[string]string{"main.go": "package p\n\nfunc F() int { return 1 }\n"})
	if _, err := Extract(nil, EntrySpec{Name: "F"}); err == nil {
		t.Fatal("nil package accepted")
	}
	if _, err := Extract(pkg, EntrySpec{}); !errors.Is(err, ErrUnsupported) {
		t.Fatalf("empty entry error = %v", err)
	}
	if _, err := Extract(pkg, EntrySpec{Name: "Missing"}); !errors.Is(err, ErrUnsupported) {
		t.Fatalf("missing entry error = %v", err)
	}
	if _, err := Extract(pkg, EntrySpec{Name: "F", Receiver: "T"}); !errors.Is(err, ErrUnsupported) {
		t.Fatalf("bad receiver error = %v", err)
	}
	if _, err := ExtractFunction(pkg, "F"); err != nil {
		t.Fatalf("ExtractFunction: %v", err)
	}
	// Invalid package syntax/type errors are rejected as unsupported.
	_, bad := writeTempPackage(t, map[string]string{"main.go": "package p\n\nfunc F() int { return \"x\" }\n"})
	if _, err := Extract(bad, EntrySpec{Name: "F"}); !errors.Is(err, ErrUnsupported) {
		t.Fatalf("bad package error = %v", err)
	}
}

func TestValidateRejectsTampering(t *testing.T) {
	mod, err := extractTemp(t, map[string]string{"main.go": "package p\n\nfunc F(x int) int { return x + 1 }\n"}, EntrySpec{Name: "F"})
	if err != nil {
		t.Fatal(err)
	}
	copyMod := *mod
	copyMod.Functions = append([]Function(nil), mod.Functions...)
	copyMod.Functions[0].Blocks = append([]Block(nil), mod.Functions[0].Blocks...)
	copyMod.Functions[0].Blocks[0].Instrs = append([]Instr(nil), mod.Functions[0].Blocks[0].Instrs...)
	copyMod.Functions[0].Blocks[0].Instrs[0].Args = []ValueID{"missing"}
	if err := copyMod.Validate(); err == nil {
		t.Fatal("tampered module validated")
	}
	badSchema := *mod
	badSchema.Schema = "other"
	if err := badSchema.Validate(); err == nil {
		t.Fatal("bad schema validated")
	}
}
