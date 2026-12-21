package leanbridge

// This file implements the small, pinned c-sexp grammar used by microPi's
// spec_manifest.csexp. It is deliberately private to the manifest workflow:
// accepting a manifest is not the same as accepting an arbitrary Lean term.

import (
	"fmt"
	"strconv"
	"strings"
	"unicode/utf8"
)

type manifestTerm interface {
	isManifestTerm()
}

type manifestList []manifestTerm
type manifestSymbol string
type manifestKeyword string
type manifestBool bool
type manifestInt int64
type manifestString string

func (manifestList) isManifestTerm()    {}
func (manifestSymbol) isManifestTerm()  {}
func (manifestKeyword) isManifestTerm() {}
func (manifestBool) isManifestTerm()    {}
func (manifestInt) isManifestTerm()     {}
func (manifestString) isManifestTerm()  {}

type manifestSexpParser struct {
	src []byte
	pos int
}

func parseManifestSexp(data []byte) (manifestTerm, error) {
	if !utf8.Valid(data) {
		return nil, fmt.Errorf("manifest c-sexp is not valid UTF-8")
	}
	p := manifestSexpParser{src: data}
	p.skipSpace()
	if p.eof() {
		return nil, p.error("expected a top-level term")
	}
	t, err := p.parseTerm()
	if err != nil {
		return nil, err
	}
	p.skipSpace()
	if !p.eof() {
		return nil, p.error("unexpected data after top-level term")
	}
	return t, nil
}

func (p *manifestSexpParser) eof() bool { return p.pos >= len(p.src) }

func (p *manifestSexpParser) error(format string, args ...any) error {
	offset := p.pos
	if offset > len(p.src) {
		offset = len(p.src)
	}
	line, lineStart := 1, 0
	for i := 0; i < offset; i++ {
		if p.src[i] == '\n' {
			line++
			lineStart = i + 1
		}
	}
	return fmt.Errorf("manifest c-sexp line %d, column %d: %s", line, offset-lineStart+1, fmt.Sprintf(format, args...))
}

func (p *manifestSexpParser) skipSpace() {
	for !p.eof() {
		switch c := p.src[p.pos]; {
		case c == ' ' || c == '\t' || c == '\r' || c == '\n':
			p.pos++
		case c == ';':
			for !p.eof() && p.src[p.pos] != '\n' {
				p.pos++
			}
		default:
			return
		}
	}
}

func (p *manifestSexpParser) parseTerm() (manifestTerm, error) {
	if p.eof() {
		return nil, p.error("unexpected EOF")
	}
	c := p.src[p.pos]
	switch {
	case c == '(':
		return p.parseList()
	case c == ')':
		return nil, p.error("unexpected ')'")
	case c == '"':
		return p.parseString()
	case c == ':':
		return p.parseKeyword()
	case isManifestLetter(c) || c == '_':
		return p.parseSymbol(), nil
	case c == '-' || isManifestDigit(c):
		return p.parseInteger()
	default:
		r, _ := utf8.DecodeRune(p.src[p.pos:])
		return nil, p.error("unexpected character %q", r)
	}
}

func (p *manifestSexpParser) parseList() (manifestTerm, error) {
	p.pos++
	var terms manifestList
	for {
		p.skipSpace()
		if p.eof() {
			return nil, p.error("unterminated list")
		}
		if p.src[p.pos] == ')' {
			p.pos++
			return terms, nil
		}
		t, err := p.parseTerm()
		if err != nil {
			return nil, err
		}
		terms = append(terms, t)
	}
}

func (p *manifestSexpParser) parseString() (manifestTerm, error) {
	start := p.pos
	p.pos++
	var out strings.Builder
	for {
		if p.eof() {
			p.pos = start
			return nil, p.error("unterminated string")
		}
		c := p.src[p.pos]
		switch c {
		case '"':
			p.pos++
			return manifestString(out.String()), nil
		case '\\':
			if p.pos+1 >= len(p.src) {
				return nil, p.error("unterminated escape sequence")
			}
			n := p.src[p.pos+1]
			if n != '\\' && n != '"' {
				return nil, p.error("invalid string escape %q; only \\\\ and \\\" are allowed", n)
			}
			out.WriteByte(n)
			p.pos += 2
		default:
			out.WriteByte(c)
			p.pos++
		}
	}
}

func (p *manifestSexpParser) parseKeyword() (manifestTerm, error) {
	p.pos++
	start := p.pos
	for !p.eof() && isManifestIdentChar(p.src[p.pos]) {
		p.pos++
	}
	if start == p.pos {
		return nil, p.error("expected identifier after ':'")
	}
	return manifestKeyword(string(p.src[start:p.pos])), nil
}

func (p *manifestSexpParser) parseSymbol() manifestTerm {
	start := p.pos
	for !p.eof() && isManifestIdentChar(p.src[p.pos]) {
		p.pos++
	}
	name := string(p.src[start:p.pos])
	switch name {
	case "true":
		return manifestBool(true)
	case "false":
		return manifestBool(false)
	default:
		return manifestSymbol(name)
	}
}

func (p *manifestSexpParser) parseInteger() (manifestTerm, error) {
	start := p.pos
	if p.src[p.pos] == '-' {
		p.pos++
	}
	digitsStart := p.pos
	for !p.eof() && isManifestDigit(p.src[p.pos]) {
		p.pos++
	}
	if digitsStart == p.pos {
		return nil, p.error("expected digits in integer")
	}
	digits := string(p.src[digitsStart:p.pos])
	if len(digits) > 1 && digits[0] == '0' {
		return nil, p.error("leading zero in integer")
	}
	if !p.eof() && isManifestIdentChar(p.src[p.pos]) {
		return nil, p.error("invalid character after integer")
	}
	n, err := strconv.ParseInt(string(p.src[start:p.pos]), 10, 64)
	if err != nil {
		return nil, p.error("integer out of range for int64")
	}
	return manifestInt(n), nil
}

func isManifestLetter(c byte) bool {
	return c >= 'a' && c <= 'z' || c >= 'A' && c <= 'Z'
}

func isManifestDigit(c byte) bool { return c >= '0' && c <= '9' }

func isManifestIdentChar(c byte) bool {
	return isManifestLetter(c) || isManifestDigit(c) || c == '_' || c == '-'
}

// manifestFieldMap decodes an alternating keyword/value list and rejects
// unknown, duplicate, and incomplete fields. The returned map is only used
// while decoding; no map iteration is allowed to affect validation errors.
func manifestFieldMap(terms []manifestTerm, context string, allowed map[string]bool) (map[string]manifestTerm, error) {
	fields := make(map[string]manifestTerm, len(terms)/2)
	for i := 0; i < len(terms); i += 2 {
		kw, ok := terms[i].(manifestKeyword)
		if !ok {
			return nil, fmt.Errorf("%s field %d must be a keyword", context, i/2+1)
		}
		name := string(kw)
		if name == "" {
			return nil, fmt.Errorf("%s has an empty field keyword", context)
		}
		if !allowed[name] {
			return nil, fmt.Errorf("%s has unknown field :%s", context, name)
		}
		if _, exists := fields[name]; exists {
			return nil, fmt.Errorf("%s has duplicate field :%s", context, name)
		}
		if i+1 >= len(terms) {
			return nil, fmt.Errorf("%s field :%s has no value", context, name)
		}
		fields[name] = terms[i+1]
	}
	return fields, nil
}

func manifestRequiredString(fields map[string]manifestTerm, name, context string) (string, error) {
	term, ok := fields[name]
	if !ok {
		return "", fmt.Errorf("%s is missing required field :%s", context, name)
	}
	s, ok := term.(manifestString)
	if !ok {
		return "", fmt.Errorf("%s field :%s must be a string", context, name)
	}
	return string(s), nil
}
