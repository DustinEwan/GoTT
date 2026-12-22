package leanruntime

import (
	"crypto/sha256"
	"encoding/hex"
	"os"
	"regexp"
	"strings"
	"testing"
	"unicode/utf8"
)

// expectedSourceSHA256 pins the exact embedded runtime bytes. Updating the
// runtime source requires updating this digest intentionally.
const expectedSourceSHA256 = "f5343087b417b16fabdab8b0c941677d4fe18baa31e171c150f30b9fb3091740"

// auditedRuntimeSymbols is the public declaration set checked by the real-Lean
// axiom audit. Every symbol is imported from module GoTTRuntime.
var auditedRuntimeSymbols = []string{
	"GoTT.Runtime.Outcome",
	"GoTT.Runtime.Outcome.ok",
	"GoTT.Runtime.Outcome.panic",
	"GoTT.Runtime.Outcome.bind",
	"GoTT.Runtime.Outcome.bind_ok",
	"GoTT.Runtime.GoInt64",
	"GoTT.Runtime.GoInt64.bits",
	"GoTT.Runtime.GoInt64.ofInt",
	"GoTT.Runtime.GoInt64.toInt",
	"GoTT.Runtime.GoInt64.add",
	"GoTT.Runtime.GoInt64.sub",
	"GoTT.Runtime.GoInt64.eq",
	"GoTT.Runtime.GoInt64.lt",
	"GoTT.Runtime.GoInt64.le",
	"GoTT.Runtime.GoInt64.gt",
	"GoTT.Runtime.GoInt64.ge",
	"GoTT.Runtime.GoInt64.lt_iff",
	"GoTT.Runtime.GoString",
	"GoTT.Runtime.GoString.eq",
	"GoTT.Runtime.GoString.trimSpace",
	"GoTT.Runtime.GoString.equalFold",
	"GoTT.Runtime.GoSlice",
	"GoTT.Runtime.GoSlice.nil",
	"GoTT.Runtime.GoSlice.len",
	"GoTT.Runtime.GoSlice.get?",
	"GoTT.Runtime.GoSlice.append",
	"GoTT.Runtime.GoSlice.clone",
	"GoTT.Runtime.GoSlice.len_nil",
	"GoTT.Runtime.GoSlice.len_mk",
	"GoTT.Runtime.GoSlice.get?_map",
	"GoTT.Runtime.GoSlice.len_map",
	"GoTT.Runtime.GoMap",
	"GoTT.Runtime.GoMap.nil",
	"GoTT.Runtime.GoMap.empty",
	"GoTT.Runtime.GoMap.lookup",
	"GoTT.Runtime.GoMap.insert",
	"GoTT.Runtime.GoMap.len",
	"GoTT.Runtime.GoMap.len_empty",
}

var (
	forbiddenLeanTokens = regexp.MustCompile(`(?m)\b(axiom|sorry|admit|unsafe|native_decide|implemented_by|extern|opaque|partial|set_option)\b`)
	leanImportDirective = regexp.MustCompile(`(?m)^\s*import\b`)
	leanTopCommand      = regexp.MustCompile(`(?m)^\s*#(eval|print|check)\b`)
)

func TestSourceBytesMatchFileAndPinnedHash(t *testing.T) {
	fileBytes, err := os.ReadFile(FileName)
	if err != nil {
		t.Fatalf("read embedded source file %s: %v", FileName, err)
	}
	source := Source()
	if string(fileBytes) != string(source) {
		t.Fatalf("Source() bytes do not match %s exactly", FileName)
	}
	if SourceString() != string(fileBytes) {
		t.Fatal("SourceString() does not match the embedded file bytes")
	}
	if !utf8.Valid(source) {
		t.Fatal("embedded Lean source is not valid UTF-8")
	}
	if len(source) == 0 || source[len(source)-1] != '\n' {
		t.Fatal("embedded Lean source must be nonempty and end with a newline")
	}
	if strings.Contains(string(source), "\r") {
		t.Fatal("embedded Lean source must not contain carriage returns")
	}
	for i, line := range strings.Split(string(source), "\n") {
		if strings.TrimRight(line, " \t") != line {
			t.Fatalf("embedded Lean source line %d has trailing whitespace", i+1)
		}
	}

	digest := sha256.Sum256(source)
	if got, want := hex.EncodeToString(digest[:]), expectedSourceSHA256; got != want {
		t.Fatalf("Source SHA-256 = %s, want pinned %s", got, want)
	}
	if got := SourceSHA256(); got != expectedSourceSHA256 {
		t.Fatalf("SourceSHA256() = %s, want %s", got, expectedSourceSHA256)
	}
	raw := SourceSHA256Bytes()
	if hex.EncodeToString(raw[:]) != expectedSourceSHA256 {
		t.Fatal("SourceSHA256Bytes() does not match SourceSHA256()")
	}
	sourceCopy, digestString := SourceAndSHA256()
	if string(sourceCopy) != string(source) || digestString != expectedSourceSHA256 {
		t.Fatal("SourceAndSHA256() did not return the embedded source and pinned digest")
	}
}

func TestSourceOmitsUnsupportedSpeculativeDeclarations(t *testing.T) {
	source := SourceString()
	removed := []string{
		"minIntValue",
		"def mul (a b : GoInt64)",
		"def neg (a : GoInt64)",
		"def div (a b : GoInt64)",
		"def rem (a b : GoInt64)",
		"utf8EncodeChar",
		"def ofString (s : String)",
		"def lt : GoString",
		"def le (a b : GoString)",
		"def len (s : GoString)",
		"def get? (s : GoString)",
		"hasPrefixAux",
		"def hasPrefix",
		"def toLower",
		"def contains : GoString",
		"def make [Inhabited α]",
		"def set? (s : GoSlice",
		"def erase (m : GoMap",
		"def contains (m : GoMap",
		"protected def map",
		"protected def isOk",
		"abbrev GoBool",
		"abbrev GoUnit",
		"theorem bind_panic",
		"theorem map_ok",
		"theorem map_panic",
		"theorem isOk_ok",
		"theorem isOk_panic",
		"theorem le_iff",
		"theorem gt_iff",
		"theorem ge_iff",
		"theorem trimSpace_nil",
		"theorem clone_eq",
		"theorem append_nil",
		"theorem get?_neg",
		"theorem get?_nil",
		"theorem lookup_nil",
		"theorem lookup_empty",
		"theorem toInt_mk",
		"theorem toInt_ofInt",
		"theorem toInt_zero",
		"theorem eq_iff",
	}
	for _, needle := range removed {
		if strings.Contains(source, needle) {
			t.Fatalf("runtime source unexpectedly contains removed declaration %q", needle)
		}
	}
}

func TestSourceAccessorsReturnIndependentCopies(t *testing.T) {
	original := Source()
	mutated := Source()
	if len(mutated) == 0 {
		t.Fatal("Source() returned empty bytes")
	}
	mutated[0] = mutated[0] ^ 0xff
	if string(Source()) != string(original) {
		t.Fatal("mutating a Source() result changed the embedded source")
	}
	if SourceSHA256() != expectedSourceSHA256 {
		t.Fatal("mutating a Source() result changed the reported digest")
	}
	fromPair, _ := SourceAndSHA256()
	fromPair[len(fromPair)-1] = 'X'
	if string(Source()) != string(original) {
		t.Fatal("mutating a SourceAndSHA256() result changed the embedded source")
	}
}

func TestSourceIdentityConstants(t *testing.T) {
	if ModuleName != "GoTTRuntime" {
		t.Fatalf("ModuleName = %q, want GoTTRuntime", ModuleName)
	}
	if FileName != ModuleName+".lean" {
		t.Fatalf("FileName = %q, want %s", FileName, ModuleName+".lean")
	}
	if Namespace != "GoTT.Runtime" {
		t.Fatalf("Namespace = %q, want GoTT.Runtime", Namespace)
	}
	if PinnedLeanToolchain != "leanprover/lean4:v4.37.0" {
		t.Fatalf("PinnedLeanToolchain = %q, want leanprover/lean4:v4.37.0", PinnedLeanToolchain)
	}
}

func TestSourceContainsRequiredDeclarations(t *testing.T) {
	source := SourceString()
	required := []string{
		"namespace GoTT.Runtime",
		"inductive Outcome (α : Type)",
		"namespace Outcome",
		"protected def bind",
		"structure GoInt64 where",
		"namespace GoInt64",
		"def ofInt (n : Int) : GoInt64",
		"def toInt (x : GoInt64) : Int",
		"def add (a b : GoInt64) : GoInt64",
		"def sub (a b : GoInt64) : GoInt64",
		"def eq (a b : GoInt64) : Bool",
		"def lt (a b : GoInt64) : Bool",
		"def le (a b : GoInt64) : Bool",
		"def gt (a b : GoInt64) : Bool",
		"def ge (a b : GoInt64) : Bool",
		"abbrev GoString := List UInt8",
		"namespace GoString",
		"def eq (a b : GoString) : Bool",
		"def trimSpace (s : GoString) : GoString",
		"def equalFold : GoString → GoString → Bool",
		"structure GoSlice (α : Type) where",
		"namespace GoSlice",
		"def nil : GoSlice α",
		"def len (s : GoSlice α) : Int",
		"def get? (s : GoSlice α) (i : Int) : Option α",
		"def append (s : GoSlice α) (xs : List α) : GoSlice α",
		"def clone (s : GoSlice α) : GoSlice α",
		"structure GoMap (K V : Type) [DecidableEq K] where",
		"namespace GoMap",
		"def nil : GoMap K V",
		"def empty : GoMap K V",
		"def lookup (m : GoMap K V) (k : K) : Option V",
		"def insert (m : GoMap K V) (k : K) (v : V) : GoMap K V",
		"def len (m : GoMap K V) : Int",
	}
	for _, fragment := range required {
		if !strings.Contains(source, fragment) {
			t.Errorf("embedded Lean source is missing required declaration fragment %q", fragment)
		}
	}
}

func TestSourceHasNoForbiddenConstructs(t *testing.T) {
	source := SourceString()
	if loc := forbiddenLeanTokens.FindStringIndex(source); loc != nil {
		t.Fatalf("embedded Lean source contains forbidden token %q", source[loc[0]:loc[1]])
	}
	if loc := leanImportDirective.FindStringIndex(source); loc != nil {
		t.Fatalf("embedded Lean source must not import modules: %q", source[loc[0]:loc[1]])
	}
	if loc := leanTopCommand.FindStringIndex(source); loc != nil {
		t.Fatalf("embedded Lean source must not contain top-level command %q", source[loc[0]:loc[1]])
	}
	if strings.Contains(source, "deriving") {
		// Derived instances are allowed only on the documented structures/types.
		allowed := []string{
			"deriving Repr, DecidableEq",
			"deriving DecidableEq, Repr, Inhabited",
			"deriving Inhabited",
		}
		for _, line := range strings.Split(source, "\n") {
			if !strings.Contains(line, "deriving") {
				continue
			}
			ok := false
			for _, fragment := range allowed {
				if strings.Contains(line, fragment) {
					ok = true
					break
				}
			}
			if !ok {
				t.Fatalf("unexpected deriving clause in embedded Lean source: %q", line)
			}
		}
	}
}
