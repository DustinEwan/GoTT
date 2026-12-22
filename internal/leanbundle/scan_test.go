package leanbundle

import (
	"strings"
	"testing"
)

func TestScannerRejectsForbiddenConstructs(t *testing.T) {
	cases := map[string]string{
		"axiom":               "def A.x := 1\naxiom bad : True\n",
		"sorry":               "theorem A.x : True := by sorry\n",
		"admit":               "theorem A.x : True := by admit\n",
		"sorryAx":             "def A.x := sorryAx\n",
		"unsafe":              "unsafe def A.x := 1\n",
		"native_decide":       "theorem A.x : 1 = 1 := by native_decide\n",
		"skipKernelTC":        "set_option debug.skipKernelTC true in\ntheorem A.x : True := by trivial\n",
		"implemented_by":      "@[implemented_by A.fast] def A.x := 1\n",
		"extern":              "@[extern \"c_fn\"] def A.x := 1\n",
		"partial":             "partial def A.loop : Nat := A.loop\n",
		"#print":              "#print axioms A.x\n",
		"#eval":               "#eval 1\n",
		"#compile":            "#compile A.x\n",
		"#exit":               "#exit\n",
		"plain string":        "def A.x := \"sorry axiom unsafe\"\n",
		"raw string":          "def A.x := r\"\\\"\nset_option debug.skipKernelTC true\ndef closer := \"x\"\n-- \"\n",
		"raw hashes":          "def A.x := r#\"x\"#\n",
		"interpolated":        "def A.x := s!\"value {sorry}\"\n",
		"spaced interpolated": "def A.x := s! \"value {sorry}\"\n",
		"character":           "def A.x := 'a'\n",
		"unterminated cmt":    "def A.x := 1\n/- open\n",
		"hash command hidden": "def junk := 1\n#unknown\n",
		"run_cmd":             "run_cmd pure ()\n",
		"initialize":          "initialize hidden : IO Unit := pure ()\n",
	}
	for name, source := range cases {
		t.Run(name, func(t *testing.T) {
			if _, err := scanLeanModule("A", []byte(source)); err == nil {
				t.Fatalf("scan accepted forbidden source %q", source)
			}
		})
	}
}

func TestScannerAllowsTacticsOptionsAndComments(t *testing.T) {
	source := `-- line comment mentions sorry axiom unsafe native_decide skipKernelTC
import Init
import Init.Data.List
/- nested block
   /- sorry axiom #print -/
   axiom is still a comment
-/
namespace A

def values := [1, 2, 3]

theorem t (x : Nat) (h : x < 5) : x < 6 := by
  have h' := h
  omega

theorem u (x : Nat) : x + 0 = x := by
  simp

set_option maxHeartbeats 400000 in
theorem v (x : Nat) : (if x < 3 then 1 else 2) = (if x < 3 then 1 else 2) := by
  by_cases h : x < 3 <;> simp [h]

end A
`
	imports, err := scanLeanModule("A", []byte(source))
	if err != nil {
		t.Fatalf("scan rejected allowed source: %v", err)
	}
	want := []string{"Init", "Init.Data.List"}
	if strings.Join(imports, ",") != strings.Join(want, ",") {
		t.Fatalf("imports = %v, want %v", imports, want)
	}
}

func TestScannerImportSyntax(t *testing.T) {
	for _, source := range []string{
		"import\n",
		"import Foo/Bar\n",
		"import .Foo\n",
		"import Foo-Bar\n",
	} {
		if _, err := scanLeanModule("A", []byte(source)); err == nil {
			t.Errorf("scan accepted malformed import %q", source)
		}
	}
	imports, err := scanLeanModule("A", []byte("-- import B\nimport A.B' -- trailing\n"))
	if err != nil {
		t.Fatalf("scan valid import: %v", err)
	}
	if len(imports) != 1 || imports[0] != "A.B'" {
		t.Fatalf("imports = %v, want [A.B']", imports)
	}
}
