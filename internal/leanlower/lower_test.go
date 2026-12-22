package leanlower

import (
	"bytes"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/internal/gosem"
	"github.com/DustinEwan/GoTT/internal/leanbundle"
	"github.com/DustinEwan/GoTT/internal/leanruntime"
)

const lowerSampleSource = `package sample

import (
	"slices"
	"strings"
)

type Flag bool
type Score int64
type Label string

type Child struct {
	Value int
}

type Config struct {
	Limit  Score
	Strict bool
	Label  Label
}

type Empty struct{}

type Special struct {
	Type  string
	Value int
}

func Scalar(a int, b bool, s string) (int, bool) {
	if b && a < 10 {
		return a + 1, true
	}
	if s == "hé\x00\xff" {
		return a + 2, false
	}
	switch {
	case a == 0:
		return 1, true
	default:
		return a - 2, false
	}
}

func StructOps(c Config) Config {
	c.Limit = c.Limit + 1
	if c.Strict {
		c.Label = "yes"
	}
	return c
}

func StringOps(s string) string {
	if strings.EqualFold(strings.TrimSpace(s), "abc") {
		return s + "!"
	}
	return strings.TrimSpace(s) + s
}

func SliceOps(xs []int, n int) []int {
	ys := []int{n, 0}
	ys = append(ys, 1)
	xs = slices.Clone(xs)
	xs = append(xs, ys...)
	if len(xs) > 0 {
		ys = append(ys, xs[0])
	}
	return ys
}

func MapOps(m map[string]int, k string) (int, bool) {
	if m == nil {
		m = make(map[string]int, 2)
	}
	m[k] = 7
	get := m[k]
	return get + len(m), m != nil
}

func Loop(n int) int {
	sum := 0
	for i := 0; i < n; i++ {
		sum += i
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

func RangeSlice(xs []int) int {
	sum := 0
	for i := range xs {
		if xs[i] > 0 {
			sum += xs[i]
		}
	}
	return sum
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
	return RecEven(n - 2)
}

func Helper(x int) int {
	return x + 2
}

func Calls(x int) int {
	return Helper(x) + Helper(2)
}

func Pointer(x int) *Child {
	return &Child{Value: x}
}

func Deref(p *Child) int {
	if p == nil {
		return 0
	}
	return p.Value
}

func ZeroStruct() Config {
	return Config{}
}

func ZeroResults(x int) {
	_ = x
}

type Counter struct {
	N int
}

func (c Counter) Read(extra int) int {
	return c.N + extra
}

func (c *Counter) Get() int {
	if c == nil {
		return 0
	}
	return c.N
}

func MakeEmpty() Empty {
	return Empty{}
}

func NoInput() int {
	return 5
}

func Triple(a int) (int, bool, string) {
	return a + 1, a > 0, "ok"
}

func CallTriple(a int) (int, bool, string) {
	return Triple(a)
}

func Sink(x int) {
	_ = x
}

func CallSink(x int) int {
	Sink(x)
	return x
}

func NilChecks(xs []int, m map[string]int) bool {
	return xs == nil || m != nil
}

func UseSpecial(s Special) Special {
	s.Type = "changed"
	return s
}
`

func writeLowerPackage(t *testing.T, source string) string {
	t.Helper()
	t.Setenv("GOPROXY", "off")
	dir := t.TempDir()
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module example.test/sample\n\ngo 1.22\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(dir, "sample.go"), []byte(source), 0o644); err != nil {
		t.Fatal(err)
	}
	return dir
}

func loadSampleModule(t *testing.T, dir string, spec gosem.EntrySpec) *gosem.Module {
	t.Helper()
	mod, err := gosem.LoadAndExtract(dir, ".", spec)
	if err != nil {
		t.Fatalf("extract %+v: %v", spec, err)
	}
	return mod
}

func lowerEntry(t *testing.T, dir string, spec gosem.EntrySpec) (*Result, error) {
	t.Helper()
	mod, err := gosem.LoadAndExtract(dir, ".", spec)
	if err != nil {
		return nil, err
	}
	return Lower(mod)
}

func mustLower(t *testing.T, dir string, spec gosem.EntrySpec) *Result {
	t.Helper()
	res, err := lowerEntry(t, dir, spec)
	if err != nil {
		t.Fatalf("Lower %+v: %v", spec, err)
	}
	return res
}

func sha256Hex(s string) string {
	sum := sha256.Sum256([]byte(s))
	return hex.EncodeToString(sum[:])
}

type leanHarness struct {
	toolchain  leanbundle.Toolchain
	runtimeDir string
}

func newLeanHarness(t *testing.T) *leanHarness {
	t.Helper()
	toolchain, err := leanbundle.DiscoverHostToolchain()
	if err != nil {
		t.Fatalf("discover pinned Lean toolchain: %v", err)
	}
	h := &leanHarness{toolchain: toolchain, runtimeDir: t.TempDir()}
	versionCmd := exec.Command(toolchain.LeanPath, "--version")
	versionCmd.Env = toolchain.Environment(h.runtimeDir)
	versionCmd.Dir = h.runtimeDir
	var stdout, stderr bytes.Buffer
	versionCmd.Stdout = &stdout
	versionCmd.Stderr = &stderr
	if err := versionCmd.Run(); err != nil {
		t.Fatalf("verify pinned lean --version: %v (stderr %q)", err, stderr.String())
	}
	if stderr.Len() != 0 {
		t.Fatalf("lean --version wrote stderr %q", stderr.String())
	}
	if !strings.HasPrefix(strings.TrimSpace(stdout.String()), "Lean (version "+leanbundle.PinnedLeanVersion+", ") {
		t.Fatalf("lean --version = %q, want pinned version %s", stdout.String(), leanbundle.PinnedLeanVersion)
	}

	rtPath := filepath.Join(h.runtimeDir, "GoTTRuntime.lean")
	if err := os.WriteFile(rtPath, []byte(leanruntime.SourceString()), 0o644); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command(toolchain.LeanPath, "-R", h.runtimeDir, "-o", strings.TrimSuffix(rtPath, ".lean")+".olean", rtPath)
	cmd.Env = toolchain.Environment(h.runtimeDir)
	cmd.Dir = h.runtimeDir
	if out, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("compile GoTTRuntime.lean: %v\n%s", err, out)
	}
	return h
}

func isolatedLeanEnv(toolchain leanbundle.Toolchain, workspaceRoot string, leanPath string) []string {
	env := toolchain.Environment(workspaceRoot)
	for i, entry := range env {
		if strings.HasPrefix(entry, "LEAN_PATH=") {
			env[i] = "LEAN_PATH=" + leanPath
		}
	}
	return env
}

func (h *leanHarness) compile(t *testing.T, res *Result) {
	t.Helper()
	root := t.TempDir()
	write := func(rel, content string) {
		p := filepath.Join(root, rel)
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(content), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write(filepath.Join("GoTTGenerated", "Types.lean"), res.Types.Source)
	write(filepath.Join("GoTTGenerated", "Implementation.lean"), res.Implementation.Source)
	env := isolatedLeanEnv(h.toolchain, root, root+string(os.PathListSeparator)+h.runtimeDir)
	for _, rel := range []string{filepath.Join("GoTTGenerated", "Types.lean"), filepath.Join("GoTTGenerated", "Implementation.lean")} {
		src := filepath.Join(root, rel)
		olean := strings.TrimSuffix(src, ".lean") + ".olean"
		cmd := exec.Command(h.toolchain.LeanPath, "-R", root, "-o", olean, src)
		cmd.Env = env
		cmd.Dir = root
		out, err := cmd.CombinedOutput()
		if err != nil {
			t.Fatalf("lean compile %s failed: %v\n--- types ---\n%s\n--- implementation ---\n%s\n--- lean output ---\n%s",
				rel, err, res.Types.Source, res.Implementation.Source, out)
		}
	}
}

var sampleSpecs = []gosem.EntrySpec{
	{Name: "Scalar"},
	{Name: "StructOps"},
	{Name: "StringOps"},
	{Name: "SliceOps"},
	{Name: "MapOps"},
	{Name: "Loop"},
	{Name: "Countdown"},
	{Name: "RangeSlice"},
	{Name: "BreakLoop"},
	{Name: "RecSum"},
	{Name: "RecEven"},
	{Name: "Calls"},
	{Name: "Pointer"},
	{Name: "Deref"},
	{Name: "ZeroStruct"},
	{Name: "ZeroResults"},
	{Name: "MakeEmpty"},
	{Name: "NoInput"},
	{Name: "Triple"},
	{Name: "CallTriple"},
	{Name: "CallSink"},
	{Name: "NilChecks"},
	{Name: "UseSpecial"},
	{Receiver: "Counter", Name: "Read"},
	{Receiver: "*Counter", Name: "Get"},
}

func TestLowerStructuralAndMetadata(t *testing.T) {
	dir := writeLowerPackage(t, lowerSampleSource)
	results := map[string]*Result{}
	for _, spec := range sampleSpecs {
		key := spec.Name
		if spec.Receiver != "" {
			key = spec.Receiver + "." + spec.Name
		}
		t.Run(key, func(t *testing.T) {
			mod := loadSampleModule(t, dir, spec)
			res, err := Lower(mod)
			if err != nil {
				t.Fatalf("Lower %+v: %v", spec, err)
			}
			results[key] = res
			if res.Types.Name != TypesModuleName || res.Implementation.Name != ImplementationModule {
				t.Fatalf("module names: %q %q", res.Types.Name, res.Implementation.Name)
			}
			if res.Types.SHA256 != sha256Hex(res.Types.Source) || res.Implementation.SHA256 != sha256Hex(res.Implementation.Source) {
				t.Fatal("module hashes do not match canonical source")
			}
			if !strings.Contains(res.Types.Source, "namespace "+TypesNamespace) || !strings.Contains(res.Types.Source, "end "+TypesNamespace) {
				t.Fatal("types module namespace missing")
			}
			if !strings.Contains(res.Implementation.Source, "namespace "+ImplementationNamespace) || !strings.Contains(res.Implementation.Source, "end "+ImplementationNamespace) {
				t.Fatal("implementation module namespace missing")
			}
			if !strings.Contains(res.Implementation.Source, "import GoTTGenerated.Types") || !strings.Contains(res.Implementation.Source, "import GoTTRuntime") {
				t.Fatal("implementation imports missing")
			}
			if res.Metadata.Entry != res.Entry || res.Metadata.InputType != res.InputType || res.Metadata.Schema != Schema {
				t.Fatal("result and metadata disagree")
			}
			if res.Metadata.SourceModuleHash == "" || len(res.Metadata.SourceModuleHash) != 64 {
				t.Fatal("missing source module hash")
			}
			if len(res.InputFields) == 0 {
				// NoInput is intentionally zero-field; its input structure must still exist.
				if !strings.Contains(res.Types.Source, "structure "+res.InputTypeName+" where") {
					t.Fatal("zero-parameter input structure missing")
				}
			}
			if !strings.Contains(res.Implementation.Source, "def "+res.EntryName+" (_inputs : "+res.InputType+") : GoTT.Runtime.Outcome "+res.ResultType+" :=") {
				t.Fatalf("entry definition signature mismatch for %s", res.EntryName)
			}
			for _, field := range res.InputFields {
				if !strings.Contains(res.Types.Source, "  "+field.FieldName+" : "+field.Type) {
					t.Fatalf("input field %s missing from types source", field.FieldName)
				}
				if !strings.Contains(res.Implementation.Source, "let _arg"+itoa(field.ParamIndex)+" := _inputs."+field.FieldName) {
					t.Fatalf("entry does not destructure field %s", field.FieldName)
				}
			}
			if len(res.Metadata.FunctionNames) == 0 || res.Metadata.FunctionNames[mod.Entry] == "" {
				t.Fatal("metadata function names missing entry")
			}
		})
	}

	t.Run("scalar details", func(t *testing.T) {
		res := results["Scalar"]
		if res.Entry != "GoTTGenerated.Implementation.SampleScalar" || res.EntryName != "SampleScalar" {
			t.Fatalf("entry: %s / %s", res.Entry, res.EntryName)
		}
		if res.InputType != "GoTTGenerated.Types.SampleScalarInput" || res.InputTypeName != "SampleScalarInput" {
			t.Fatalf("input type: %s / %s", res.InputType, res.InputTypeName)
		}
		if res.ResultType != "(Prod GoTT.Runtime.GoInt64 Bool)" {
			t.Fatalf("result type: %s", res.ResultType)
		}
		if len(res.InputFields) != 3 || res.InputFields[0].FieldName != "a" || res.InputFields[1].FieldName != "b" || res.InputFields[2].FieldName != "s" {
			t.Fatalf("input fields: %+v", res.InputFields)
		}
		for _, needle := range []string{
			"let _arg0 := _inputs.a",
			"GoTT.Runtime.GoString.eq",
			"[104, 195, 169, 0, 255]",
			"Prod.mk",
			"GoTT.Runtime.GoInt64.add",
			"GoTT.Runtime.GoInt64.sub",
		} {
			if !strings.Contains(res.Implementation.Source, needle) {
				t.Fatalf("scalar implementation missing %q\n%s", needle, res.Implementation.Source)
			}
		}
	})

	t.Run("struct types and update", func(t *testing.T) {
		res := results["StructOps"]
		if res.ResultType != "GoTTGenerated.Types.SampleConfig" {
			t.Fatalf("result type: %s", res.ResultType)
		}
		src := res.Types.Source
		for _, needle := range []string{
			"abbrev SampleScore := GoTT.Runtime.GoInt64",
			"abbrev SampleLabel := GoTT.Runtime.GoString",
			"structure SampleConfig where",
			"Limit : GoTTGenerated.Types.SampleScore",
			"Strict : Bool",
			"Label : GoTTGenerated.Types.SampleLabel",
		} {
			if !strings.Contains(src, needle) {
				t.Fatalf("types source missing %q\n%s", needle, src)
			}
		}
		if !(strings.Index(src, "abbrev SampleScore") < strings.Index(src, "structure SampleConfig") &&
			strings.Index(src, "abbrev SampleLabel") < strings.Index(src, "structure SampleConfig")) {
			t.Fatalf("type dependency ordering wrong:\n%s", src)
		}
		if !strings.Contains(res.Implementation.Source, "with Limit :=") {
			t.Fatalf("struct update missing:\n%s", res.Implementation.Source)
		}
	})

	t.Run("reserved field sanitized", func(t *testing.T) {
		res := results["UseSpecial"]
		if !strings.Contains(res.Types.Source, "f_Type : GoTT.Runtime.GoString") || !strings.Contains(res.Types.Source, "Value : GoTT.Runtime.GoInt64") {
			t.Fatalf("sanitized struct fields missing:\n%s", res.Types.Source)
		}
		if !strings.Contains(res.Implementation.Source, "with f_Type :=") {
			t.Fatalf("sanitized struct update missing:\n%s", res.Implementation.Source)
		}
	})

	t.Run("strings", func(t *testing.T) {
		res := results["StringOps"]
		for _, needle := range []string{
			"GoTT.Runtime.GoString.trimSpace",
			"GoTT.Runtime.GoString.equalFold",
			"++",
		} {
			if !strings.Contains(res.Implementation.Source, needle) {
				t.Fatalf("StringOps missing %q\n%s", needle, res.Implementation.Source)
			}
		}
	})

	t.Run("slices", func(t *testing.T) {
		res := results["SliceOps"]
		for _, needle := range []string{
			"GoTT.Runtime.GoSlice.mk false",
			"GoTT.Runtime.GoSlice.append",
			"GoTT.Runtime.GoSlice.clone",
			"GoTT.Runtime.GoSlice.get?",
		} {
			if !strings.Contains(res.Implementation.Source, needle) {
				t.Fatalf("SliceOps missing %q\n%s", needle, res.Implementation.Source)
			}
		}
	})

	t.Run("maps", func(t *testing.T) {
		res := results["MapOps"]
		for _, needle := range []string{
			"GoTT.Runtime.GoMap.empty",
			"GoTT.Runtime.GoMap.insert",
			"GoTT.Runtime.GoMap.lookup",
			"GoTT.Runtime.GoMap.len",
		} {
			if !strings.Contains(res.Implementation.Source, needle) {
				t.Fatalf("MapOps missing %q\n%s", needle, res.Implementation.Source)
			}
		}
	})

	t.Run("loops and recursion", func(t *testing.T) {
		for _, key := range []string{"Loop", "Countdown", "RangeSlice", "BreakLoop"} {
			res := results[key]
			if !strings.Contains(res.Implementation.Source, "let rec loop_b") ||
				!strings.Contains(res.Implementation.Source, "Nat.succ ") ||
				!strings.Contains(res.Implementation.Source, "| 0 => GoTT.Runtime.Outcome.panic") {
				t.Fatalf("%s missing structural loop recursion:\n%s", key, res.Implementation.Source)
			}
		}
		res := results["RecSum"]
		for _, needle := range []string{
			"def SampleRecSumRec (_fuel : Nat)",
			"def SampleRecSum (_inputs : GoTTGenerated.Types.SampleRecSumInput)",
			"(SampleRecSumRec _fuelSelf",
		} {
			if !strings.Contains(res.Implementation.Source, needle) {
				t.Fatalf("RecSum missing %q\n%s", needle, res.Implementation.Source)
			}
		}
	})

	t.Run("helpers dependency order", func(t *testing.T) {
		res := results["Calls"]
		src := res.Implementation.Source
		if !(strings.Index(src, "def SampleHelper") >= 0 && strings.Index(src, "def SampleCalls") > strings.Index(src, "def SampleHelper")) {
			t.Fatalf("helper not emitted before caller:\n%s", src)
		}
		fnIDs := res.SortedFunctionIDs()
		if len(fnIDs) != 2 {
			t.Fatalf("function IDs: %v", fnIDs)
		}
	})

	t.Run("pointers and nil", func(t *testing.T) {
		if !strings.Contains(results["Pointer"].Implementation.Source, "(some (") ||
			!strings.Contains(results["Pointer"].Implementation.Source, "Option (GoTTGenerated.Types.SampleChild)") {
			t.Fatalf("Pointer lowering missing Option/some")
		}
		if !strings.Contains(results["Deref"].Implementation.Source, "| none => GoTT.Runtime.Outcome.panic") ||
			!strings.Contains(results["Deref"].Implementation.Source, "| some _deref") {
			t.Fatalf("Deref lowering missing partial deref")
		}
		nilSrc := results["NilChecks"].Implementation.Source
		if !strings.Contains(nilSrc, ".isNil") || !strings.Contains(nilSrc, "!(") {
			t.Fatalf("NilChecks lowering missing isNil/negation:\n%s", nilSrc)
		}
	})

	t.Run("multi results and unit", func(t *testing.T) {
		res := results["Triple"]
		if res.ResultType != "(Prod GoTT.Runtime.GoInt64 (Prod Bool GoTT.Runtime.GoString))" {
			t.Fatalf("Triple result type: %s", res.ResultType)
		}
		if !strings.Contains(res.Implementation.Source, "Prod.mk") {
			t.Fatal("Triple missing Prod.mk")
		}
		callSrc := results["CallTriple"].Implementation.Source
		if !strings.Contains(callSrc, "Prod.fst") || !strings.Contains(callSrc, "Prod.snd") {
			t.Fatalf("CallTriple projections missing:\n%s", callSrc)
		}
		zero := results["ZeroResults"]
		if zero.ResultType != "Unit" || !strings.Contains(zero.Implementation.Source, "GoTT.Runtime.Outcome.ok (())") {
			t.Fatalf("ZeroResults lowering wrong: %s\n%s", zero.ResultType, zero.Implementation.Source)
		}
		sink := results["CallSink"].Implementation.Source
		if !strings.Contains(sink, "GoTT.Runtime.Outcome.bind") || !strings.Contains(sink, "(SampleSink _x0)") {
			t.Fatalf("CallSink missing unit call bind:\n%s", sink)
		}
	})

	t.Run("empty struct and no input", func(t *testing.T) {
		empty := results["MakeEmpty"]
		if !strings.Contains(empty.Types.Source, "structure SampleEmpty where") ||
			!strings.Contains(empty.Implementation.Source, "SampleEmpty.mk") {
			t.Fatalf("empty struct lowering wrong:\n%s\n%s", empty.Types.Source, empty.Implementation.Source)
		}
		noInput := results["NoInput"]
		if len(noInput.InputFields) != 0 || !strings.Contains(noInput.Types.Source, "structure SampleNoInputInput where") {
			t.Fatalf("NoInput lowering wrong:\n%s", noInput.Types.Source)
		}
	})

	t.Run("method input receiver", func(t *testing.T) {
		read := results["Counter.Read"]
		if read.Entry != "GoTTGenerated.Implementation.SampleCounterRead" || read.InputType != "GoTTGenerated.Types.SampleCounterReadInput" {
			t.Fatalf("method entry/input: %s %s", read.Entry, read.InputType)
		}
		if len(read.InputFields) != 2 || !read.InputFields[0].Receiver || read.InputFields[0].ParamName != "c" || read.InputFields[1].FieldName != "extra" {
			t.Fatalf("method input fields: %+v", read.InputFields)
		}
		get := results["*Counter.Get"]
		if get.EntryName != "SampleCounterGet" || !strings.Contains(get.Types.Source, "(Option GoTTGenerated.Types.SampleCounter)") {
			t.Fatalf("pointer receiver lowering wrong:\n%s", get.Types.Source)
		}
	})

	t.Run("metadata canonical hash", func(t *testing.T) {
		res := results["Scalar"]
		bytes1, err := res.Metadata.CanonicalBytes()
		if err != nil {
			t.Fatal(err)
		}
		hash1, err := res.Metadata.Hash()
		if err != nil {
			t.Fatal(err)
		}
		if hash1 != sha256Hex(string(bytes1)) || len(hash1) != 64 {
			t.Fatal("metadata hash mismatch")
		}
		bytes2, _ := res.Metadata.CanonicalBytes()
		hash2, _ := res.Metadata.Hash()
		if string(bytes1) != string(bytes2) || hash1 != hash2 {
			t.Fatal("metadata canonicalization not deterministic")
		}
		if len(res.Modules()) != 2 || res.Modules()[0].Name != TypesModuleName || res.Modules()[1].Name != ImplementationModule {
			t.Fatal("modules list wrong")
		}
	})
}

func TestLowerLeanCompilation(t *testing.T) {
	harness := newLeanHarness(t)
	dir := writeLowerPackage(t, lowerSampleSource)
	for _, spec := range sampleSpecs {
		key := spec.Name
		if spec.Receiver != "" {
			key = spec.Receiver + "." + spec.Name
		}
		t.Run(key, func(t *testing.T) {
			res := mustLower(t, dir, spec)
			harness.compile(t, res)
		})
	}
}

func TestLowerDeterministicAcrossTempDirs(t *testing.T) {
	dir1 := writeLowerPackage(t, lowerSampleSource)
	dir2 := writeLowerPackage(t, lowerSampleSource)
	for _, spec := range []gosem.EntrySpec{{Name: "Scalar"}, {Name: "RangeSlice"}, {Name: "RecSum"}, {Receiver: "*Counter", Name: "Get"}} {
		r1 := mustLower(t, dir1, spec)
		r2 := mustLower(t, dir2, spec)
		if r1.Types.Source != r2.Types.Source || r1.Implementation.Source != r2.Implementation.Source {
			t.Fatalf("%+v lowering differs across temp dirs", spec)
		}
		h1, err := r1.Metadata.Hash()
		if err != nil {
			t.Fatal(err)
		}
		h2, err := r2.Metadata.Hash()
		if err != nil {
			t.Fatal(err)
		}
		if h1 != h2 {
			t.Fatalf("%+v metadata hash differs: %s vs %s", spec, h1, h2)
		}
		if strings.Contains(r1.Types.Source, dir1) || strings.Contains(r1.Implementation.Source, dir1) {
			t.Fatal("lowering leaked temporary directory path")
		}
	}
}

func TestLowerRejectsMalformedAndUnsupported(t *testing.T) {
	if _, err := Lower(nil); !errors.Is(err, ErrUnsupported) {
		t.Fatalf("nil module error = %v, want ErrUnsupported", err)
	}
	if _, err := Lower(&gosem.Module{}); !errors.Is(err, ErrUnsupported) {
		t.Fatalf("empty module error = %v, want ErrUnsupported", err)
	}
	dir := writeLowerPackage(t, lowerSampleSource)
	load := func(name string) *gosem.Module {
		return loadSampleModule(t, dir, gosem.EntrySpec{Name: name})
	}
	cases := []struct {
		name string
		make func() *gosem.Module
	}{
		{
			name: "missing entry",
			make: func() *gosem.Module {
				m := load("Scalar")
				m.Entry = "example.test/sample.Missing"
				return m
			},
		},
		{
			name: "unknown instruction",
			make: func() *gosem.Module {
				m := load("Scalar")
				m.Functions[0].Blocks[1].Instrs[0].Kind = gosem.Op("not-a-real-op")
				return m
			},
		},
		{
			name: "unknown terminator",
			make: func() *gosem.Module {
				m := load("Scalar")
				m.Functions[0].Blocks[0].Term.Kind = gosem.TermKind("bogus")
				return m
			},
		},
		{
			name: "loop metadata removed",
			make: func() *gosem.Module {
				m := load("Loop")
				m.Functions[0].Loops = nil
				return m
			},
		},
		{
			name: "unsupported loop comparison",
			make: func() *gosem.Module {
				m := load("Loop")
				m.Functions[0].Loops[0].Compare = gosem.OpEq
				return m
			},
		},
		{
			name: "malformed field index",
			make: func() *gosem.Module {
				m := load("StructOps")
				for fi := range m.Functions {
					for bi := range m.Functions[fi].Blocks {
						for ii := range m.Functions[fi].Blocks[bi].Instrs {
							ins := &m.Functions[fi].Blocks[bi].Instrs[ii]
							if ins.Kind == gosem.OpStructGet || ins.Kind == gosem.OpStructUpdate {
								ins.FieldIndex = 99
							}
						}
					}
				}
				return m
			},
		},
		{
			name: "unknown callee",
			make: func() *gosem.Module {
				m := load("Calls")
				for fi := range m.Functions {
					for bi := range m.Functions[fi].Blocks {
						for ii := range m.Functions[fi].Blocks[bi].Instrs {
							ins := &m.Functions[fi].Blocks[bi].Instrs[ii]
							if ins.Kind == gosem.OpCall {
								ins.Callee = "example.test/sample.DoesNotExist"
							}
						}
					}
				}
				return m
			},
		},
		{
			name: "bad type declaration",
			make: func() *gosem.Module {
				m := load("StructOps")
				for i := range m.Types {
					if m.Types[i].Kind == gosem.KindStruct {
						m.Types[i].Fields[0].Type = "missing-type"
						break
					}
				}
				return m
			},
		},
	}
	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := Lower(tc.make()); !errors.Is(err, ErrUnsupported) {
				t.Fatalf("Lower error = %v, want ErrUnsupported", err)
			}
		})
	}
}

const unsupportedLowerSource = `package unsupported

import "strings"

func Mul(a, b int) int { return a * b }
func Div(a, b int) int { return a / b }
func Rem(a, b int) int { return a % b }
func Neg(a int) int { return -a }
func StringLT(a, b string) bool { return a < b }
func StringLE(a, b string) bool { return a <= b }
func StringLen(s string) int { return len(s) }
func StringLower(s string) string { return strings.ToLower(s) }
func StringPrefix(s, p string) bool { return strings.HasPrefix(s, p) }
func StringContains(s, sub string) bool { return strings.Contains(s, sub) }
func SliceMake(n int) []int { return make([]int, n) }
func SliceSet(i, v int) []int {
	xs := []int{1, 2, 3}
	xs[i] = v
	return xs
}
func MapContains(m map[string]int, k string) (int, bool) {
	v, ok := m[k]
	return v, ok
}
func MapDelete() map[string]int {
	m := map[string]int{}
	delete(m, "x")
	return m
}
`

func TestLowerRejectsUnsupportedOperations(t *testing.T) {
	dir := writeLowerPackage(t, unsupportedLowerSource)
	for _, name := range []string{
		"Mul", "Div", "Rem", "Neg", "StringLT", "StringLE", "StringLen",
		"StringLower", "StringPrefix", "StringContains", "SliceMake",
		"SliceSet", "MapContains", "MapDelete",
	} {
		t.Run(name, func(t *testing.T) {
			_, err := lowerEntry(t, dir, gosem.EntrySpec{Name: name})
			if !errors.Is(err, ErrUnsupported) {
				t.Fatalf("Lower(%s) error = %v, want ErrUnsupported", name, err)
			}
		})
	}
}
