package leanbundle

import (
	"fmt"
	"strings"
	"unicode"
	"unicode/utf8"
)

type leanTokenKind uint8

const (
	leanTokenIdent leanTokenKind = iota
	leanTokenHash
	leanTokenString
	leanTokenSymbol
)

type leanToken struct {
	kind leanTokenKind
	text string
	line int
}

// forbiddenLeanConstructs lists tokens that could introduce trusted axioms,
// compiler-trust evaluation, kernel bypasses, or unaudited #print commands in
// declared app-owned modules. The scanner checks each dot-separated component
// so an option such as debug.skipKernelTC is also rejected.
var forbiddenLeanConstructs = map[string]string{
	"axiom":              "axiom declaration",
	"sorry":              "sorry placeholder",
	"sorryAx":            "sorryAx axiom",
	"admit":              "admit placeholder",
	"unsafe":             "unsafe declaration",
	"native_decide":      "native_decide compiler-trust tactic",
	"skipKernelTC":       "skipKernelTC kernel bypass",
	"implemented_by":     "implemented_by compiler-trust attribute",
	"extern":             "extern compiler-trust attribute",
	"partial":            "partial definition",
	"init":               "initialization attribute/command",
	"initialize":         "initialization command",
	"builtin_initialize": "initialization command",
	"run_cmd":            "compile-time command execution",
	"run_elab":           "compile-time command execution",
	"run_meta":           "compile-time command execution",
	"run_tac":            "compile-time command execution",
	"elab":               "custom elaborator",
	"elab_rules":         "custom elaborator",
	"macro":              "custom macro",
	"macro_rules":        "custom macro",
	"syntax":             "custom syntax",
	"declare_syntax_cat": "custom syntax",
	"command_elab":       "custom elaborator",
	"term_elab":          "custom elaborator",
	"register_option":    "custom option",
}

var forbiddenHashCommands = map[string]string{
	"print":   "#print command",
	"eval":    "#eval command",
	"compile": "#compile command",
	"exit":    "#exit command",
}

func lexLean(moduleName string, source []byte) ([]leanToken, error) {
	var tokens []leanToken
	line := 1
	for i := 0; i < len(source); {
		b := source[i]

		if b == '\n' {
			line++
			i++
			continue
		}
		if b == ' ' || b == '\t' || b == '\r' || b == '\v' || b == '\f' {
			i++
			continue
		}
		if b >= utf8.RuneSelf {
			r, size := utf8.DecodeRune(source[i:])
			if r == utf8.RuneError && size == 1 {
				return nil, fmt.Errorf("module %q line %d is not valid UTF-8", moduleName, line)
			}
			if unicode.IsSpace(r) {
				i += size
				continue
			}
		}

		// Lean line comment.
		if b == '-' && i+1 < len(source) && source[i+1] == '-' {
			i += 2
			for i < len(source) && source[i] != '\n' {
				_, size := utf8.DecodeRune(source[i:])
				i += size
			}
			continue
		}

		// Lean block comments nest.
		if b == '/' && i+1 < len(source) && source[i+1] == '-' {
			startLine := line
			depth := 1
			i += 2
			for i < len(source) && depth > 0 {
				if source[i] == '\n' {
					line++
					i++
					continue
				}
				if i+1 < len(source) && source[i] == '/' && source[i+1] == '-' {
					depth++
					i += 2
					continue
				}
				if i+1 < len(source) && source[i] == '-' && source[i+1] == '/' {
					depth--
					i += 2
					continue
				}
				_, size := utf8.DecodeRune(source[i:])
				if size == 0 {
					size = 1
				}
				i += size
			}
			if depth != 0 {
				return nil, fmt.Errorf("module %q line %d has an unterminated block comment", moduleName, startLine)
			}
			continue
		}

		// String and character literals are rejected outright. App-owned
		// bundles in the supported contract use explicit byte lists and do not
		// need Lean literals; rejecting them avoids all ambiguity between normal
		// strings, raw strings (r"...", r#"..."#), and interpolated strings
		// (s!"...", m!"...", f!"...") whose expressions could otherwise hide
		// forbidden commands from a conservative scanner.
		if b == '"' {
			return nil, fmt.Errorf("module %q line %d contains a string literal, which is unsupported", moduleName, line)
		}
		if b == '\'' {
			return nil, fmt.Errorf("module %q line %d contains a character literal, which is unsupported", moduleName, line)
		}

		if b == '#' {
			tokens = append(tokens, leanToken{kind: leanTokenHash, text: "#", line: line})
			i++
			continue
		}

		r, size := utf8.DecodeRune(source[i:])
		if isLeanIdentStart(r) {
			start := i
			startLine := line
			i += size
			for i < len(source) {
				r2, size2 := utf8.DecodeRune(source[i:])
				if !isLeanIdentContinue(r2) {
					break
				}
				i += size2
			}
			tokens = append(tokens, leanToken{
				kind: leanTokenIdent,
				text: string(source[start:i]),
				line: startLine,
			})
			continue
		}
		if unicode.IsDigit(r) {
			start := i
			i += size
			for i < len(source) {
				r2, size2 := utf8.DecodeRune(source[i:])
				if !isLeanIdentContinue(r2) && r2 != '.' {
					break
				}
				i += size2
			}
			tokens = append(tokens, leanToken{
				kind: leanTokenSymbol,
				text: string(source[start:i]),
				line: line,
			})
			continue
		}

		tokens = append(tokens, leanToken{kind: leanTokenSymbol, text: string(r), line: line})
		i += size
	}
	return tokens, nil
}

func isLeanIdentStart(r rune) bool {
	return r == '_' || unicode.IsLetter(r)
}

func isLeanIdentContinue(r rune) bool {
	return r == '_' || r == '\'' || r == '!' || r == '?' || r == '.' || unicode.IsLetter(r) || unicode.IsDigit(r)
}

// scanLeanModule applies the conservative lexer/scanner and returns the
// module's explicit import names in source order. Comments are ignored;
// string/character literals and # commands are rejected outright.
func scanLeanModule(moduleName string, source []byte) ([]string, error) {
	tokens, err := lexLean(moduleName, source)
	if err != nil {
		return nil, err
	}
	var imports []string
	for index, token := range tokens {
		if token.kind == leanTokenHash {
			if index+1 < len(tokens) && tokens[index+1].kind == leanTokenIdent {
				if reason, forbidden := forbiddenHashCommands[tokens[index+1].text]; forbidden {
					return nil, fmt.Errorf("module %q line %d contains forbidden %s", moduleName, token.line, reason)
				}
			}
			return nil, fmt.Errorf("module %q line %d contains an unsupported # command", moduleName, token.line)
		}
		if token.kind != leanTokenIdent {
			continue
		}
		for _, component := range strings.Split(token.text, ".") {
			if reason, forbidden := forbiddenLeanConstructs[component]; forbidden {
				return nil, fmt.Errorf("module %q line %d contains forbidden %s (%q)", moduleName, token.line, reason, token.text)
			}
		}
		if token.text != "import" {
			continue
		}
		if index+1 >= len(tokens) || tokens[index+1].kind != leanTokenIdent || tokens[index+1].line != token.line {
			return nil, fmt.Errorf("module %q line %d has a malformed import command", moduleName, token.line)
		}
		if index+2 < len(tokens) && tokens[index+2].line == token.line {
			return nil, fmt.Errorf("module %q line %d has trailing tokens on its import line", moduleName, token.line)
		}
		importName := tokens[index+1].text
		if err := ValidateModuleName(importName); err != nil {
			return nil, fmt.Errorf("module %q line %d has an invalid import name %q: %w", moduleName, token.line, importName, err)
		}
		imports = append(imports, importName)
	}
	return imports, nil
}
