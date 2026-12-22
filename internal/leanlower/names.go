package leanlower

import (
	"path"
	"strings"
	"unicode"
)

var leanReserved = map[string]bool{
	"abbrev": true, "and": true, "as": true, "assert": true, "at": true,
	"axiom": true, "by": true, "calc": true, "class": true, "def": true,
	"do": true, "else": true, "end": true, "example": true, "exists": true,
	"extends": true, "false": true, "for": true, "from": true, "fun": true,
	"have": true, "if": true, "import": true, "in": true, "inductive": true,
	"instance": true, "let": true, "macro": true, "match": true, "mutual": true,
	"namespace": true, "new": true, "not": true, "obtain": true, "opaque": true,
	"open": true, "partial": true, "private": true, "protected": true,
	"return": true, "section": true, "show": true, "sorry": true, "structure": true,
	"then": true, "theorem": true, "to": true, "true": true, "universe": true,
	"unsafe": true, "variable": true, "where": true, "with": true,
	// Core names that make poor or ambiguous generated field names.
	"Bool": true, "BitVec": true, "Int": true, "List": true, "Nat": true,
	"Option": true, "Prod": true, "Prop": true, "Sort": true, "String": true,
	"Type": true, "UInt8": true, "Unit": true,
}

func isASCIIIdentStart(b byte) bool {
	return b == '_' || (b >= 'A' && b <= 'Z') || (b >= 'a' && b <= 'z')
}

func isASCIIIdentPart(b byte) bool {
	return isASCIIIdentStart(b) || (b >= '0' && b <= '9') || b == '\''
}

func isValidLeanIdent(s string) bool {
	if s == "" || !isASCIIIdentStart(s[0]) {
		return false
	}
	for i := 1; i < len(s); i++ {
		if !isASCIIIdentPart(s[i]) {
			return false
		}
	}
	return true
}

func splitNameWords(s string) []string {
	var out []string
	var cur []rune
	flush := func() {
		if len(cur) > 0 {
			out = append(out, string(cur))
			cur = cur[:0]
		}
	}
	for _, r := range s {
		if unicode.IsLetter(r) || unicode.IsDigit(r) {
			cur = append(cur, r)
		} else {
			flush()
		}
	}
	flush()
	return out
}

func upperFirst(s string) string {
	if s == "" {
		return s
	}
	r := []rune(s)
	r[0] = unicode.ToUpper(r[0])
	return string(r)
}

// pascalIdent converts an arbitrary Go identifier segment into a PascalCase
// ASCII Lean identifier. It is deterministic and never empty.
func pascalIdent(s string) string {
	words := splitNameWords(s)
	if len(words) == 0 {
		return "X"
	}
	var b strings.Builder
	for _, w := range words {
		b.WriteString(upperFirst(w))
	}
	out := b.String()
	// Keep only ASCII identifier characters; Unicode letters are replaced by
	// underscores for predictable generated names.
	var clean strings.Builder
	for i, r := range out {
		switch {
		case r >= 'A' && r <= 'Z', r >= 'a' && r <= 'z':
			clean.WriteRune(r)
		case r >= '0' && r <= '9' && i > 0:
			clean.WriteRune(r)
		case r == '_':
			clean.WriteRune(r)
		default:
			clean.WriteByte('_')
		}
	}
	res := clean.String()
	if res == "" {
		return "X"
	}
	if res[0] < 'A' || res[0] > 'Z' {
		// Generated type/function names are PascalCase.
		if res[0] == '_' || (res[0] >= 'a' && res[0] <= 'z') {
			res = "X" + res
		} else {
			res = "X" + res
		}
	}
	return res
}

func packageBaseFromPath(pkgPath string) string {
	base := path.Base(strings.TrimSpace(pkgPath))
	if base == "." || base == "/" || base == "" {
		return "Pkg"
	}
	return pascalIdent(base)
}

func packageBaseFromName(name string) string {
	if strings.TrimSpace(name) == "" {
		return "Pkg"
	}
	return pascalIdent(name)
}

// sanitizeFieldName produces a Lean field name. It preserves ordinary Go
// exported field names (so metadata and generated specs stay readable) and
// only renames reserved, invalid, or colliding names deterministically.
func sanitizeFieldName(name string, used map[string]bool) string {
	var candidate string
	if isValidLeanIdent(name) && !leanReserved[name] && name != "_" {
		candidate = name
	} else {
		words := splitNameWords(name)
		if len(words) == 0 {
			candidate = "field"
		} else {
			candidate = "f_" + strings.Join(words, "_")
		}
		if !isValidLeanIdent(candidate) {
			candidate = "f_field"
		}
		if leanReserved[candidate] {
			candidate = "f_" + candidate
		}
	}
	if !used[candidate] {
		used[candidate] = true
		return candidate
	}
	for i := 2; ; i++ {
		next := candidate + "_" + itoa(i)
		if !used[next] {
			used[next] = true
			return next
		}
	}
}

func itoa(n int) string {
	if n == 0 {
		return "0"
	}
	neg := n < 0
	if neg {
		n = -n
	}
	var buf [32]byte
	i := len(buf)
	for n > 0 {
		i--
		buf[i] = byte('0' + n%10)
		n /= 10
	}
	if neg {
		i--
		buf[i] = '-'
	}
	return string(buf[i:])
}
