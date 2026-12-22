package leanbundle

import (
	"fmt"
	"strings"
	"unicode"
	"unicode/utf8"
)

// AxiomReport is the parsed and allowlist-checked result of a Lean
// #print axioms audit. Axioms maps each closure declaration to the axioms Lean
// reported for it. ObservedStandardAxioms is a deterministic subset of the
// standard allowlist observed across the closure.
type AxiomReport struct {
	Axioms                 map[string][]string
	ObservedStandardAxioms []string
}

var standardAxiomsOrdered = []string{"propext", "Classical.choice", "Quot.sound"}

// StandardAxiomAllowlist returns a copy of the exact allowed standard Lean
// axioms: propext, Classical.choice, and Quot.sound.
func StandardAxiomAllowlist() []string {
	return append([]string(nil), standardAxiomsOrdered...)
}

func isAllowedStandardAxiom(name string) bool {
	for _, allowed := range standardAxiomsOrdered {
		if name == allowed {
			return true
		}
	}
	return false
}

func validateLeanName(name string) error {
	if name == "" || len(name) > 1024 || !utf8.ValidString(name) {
		return fmt.Errorf("invalid Lean declaration name %q", name)
	}
	for _, r := range name {
		if unicode.IsSpace(r) || unicode.IsControl(r) || r == utf8.RuneError {
			return fmt.Errorf("invalid Lean declaration name %q", name)
		}
	}
	for _, component := range strings.Split(name, ".") {
		if component == "" || component == "_" {
			return fmt.Errorf("invalid Lean declaration name %q", name)
		}
		for index, r := range component {
			if index == 0 {
				if r != '_' && !unicode.IsLetter(r) {
					return fmt.Errorf("invalid Lean declaration name %q", name)
				}
				continue
			}
			if r == '_' || r == '\'' || r == '!' || r == '?' || unicode.IsLetter(r) || unicode.IsDigit(r) {
				continue
			}
			return fmt.Errorf("invalid Lean declaration name %q", name)
		}
	}
	return nil
}

func validateLeanNames(names []string) error {
	if len(names) == 0 {
		return fmt.Errorf("declaration closure is empty")
	}
	seen := make(map[string]struct{}, len(names))
	for _, name := range names {
		if err := validateLeanName(name); err != nil {
			return err
		}
		if _, duplicate := seen[name]; duplicate {
			return fmt.Errorf("declaration closure contains duplicate declaration %q", name)
		}
		seen[name] = struct{}{}
	}
	return nil
}

// ParseAxiomReport parses only Lean's exact #print axioms report forms for the
// requested closure order. It rejects malformed lines, missing, extra,
// duplicate, or reordered declarations, sorryAx, duplicate axioms, and every
// axiom outside StandardAxiomAllowlist. It returns a zero report on error.
func ParseAxiomReport(output []byte, closure []string) (AxiomReport, error) {
	if err := validateLeanNames(closure); err != nil {
		return AxiomReport{}, err
	}
	if !utf8.Valid(output) {
		return AxiomReport{}, fmt.Errorf("axiom report is not valid UTF-8")
	}
	if len(output) == 0 {
		return AxiomReport{}, fmt.Errorf("axiom report is empty")
	}
	for _, b := range output {
		if b == 0 || b == '\r' {
			return AxiomReport{}, fmt.Errorf("axiom report contains NUL or carriage return")
		}
	}
	text := string(output)
	if !strings.HasSuffix(text, "\n") {
		return AxiomReport{}, fmt.Errorf("axiom report is missing its final newline")
	}
	if strings.HasSuffix(text, "\n\n") {
		return AxiomReport{}, fmt.Errorf("axiom report contains a trailing blank line")
	}
	lines := strings.Split(strings.TrimSuffix(text, "\n"), "\n")
	if len(lines) != len(closure) {
		return AxiomReport{}, fmt.Errorf("axiom report has %d lines, want exactly %d", len(lines), len(closure))
	}
	report := make(map[string][]string, len(closure))
	for index, line := range lines {
		name, axioms, err := parseAxiomReportLine(line)
		if err != nil {
			return AxiomReport{}, fmt.Errorf("malformed axiom report line %d: %w", index+1, err)
		}
		expected := closure[index]
		if name != expected {
			return AxiomReport{}, fmt.Errorf("axiom report line %d is for %q, want %q in closure order", index+1, name, expected)
		}
		report[name] = axioms
	}
	var observed []string
	for _, allowed := range standardAxiomsOrdered {
		found := false
		for _, axioms := range report {
			for _, axiom := range axioms {
				if axiom == allowed {
					found = true
					break
				}
			}
			if found {
				break
			}
		}
		if found {
			observed = append(observed, allowed)
		}
	}
	return AxiomReport{Axioms: report, ObservedStandardAxioms: observed}, nil
}

func parseAxiomReportLine(line string) (string, []string, error) {
	if line == "" || !strings.HasPrefix(line, "'") {
		return "", nil, fmt.Errorf("report must start with a quoted declaration")
	}
	const independentSuffix = "' does not depend on any axioms"
	if strings.HasSuffix(line, independentSuffix) {
		name := strings.TrimSuffix(strings.TrimPrefix(line, "'"), independentSuffix)
		if err := validateLeanName(name); err != nil {
			return "", nil, err
		}
		return name, []string{}, nil
	}
	const marker = "' depends on axioms: ["
	if !strings.HasSuffix(line, "]") {
		return "", nil, fmt.Errorf("report has no complete axioms list")
	}
	markerIndex := strings.Index(line, marker)
	if markerIndex <= 1 {
		return "", nil, fmt.Errorf("report is not a recognized #print axioms form")
	}
	name := line[1:markerIndex]
	if err := validateLeanName(name); err != nil {
		return "", nil, err
	}
	body := line[markerIndex+len(marker) : len(line)-1]
	if body == "" {
		return "", nil, fmt.Errorf("axiom list is empty")
	}
	parts := strings.Split(body, ", ")
	seen := make(map[string]struct{}, len(parts))
	axioms := make([]string, 0, len(parts))
	for _, axiom := range parts {
		if err := validateLeanName(axiom); err != nil {
			return "", nil, fmt.Errorf("invalid axiom name in list: %w", err)
		}
		if _, duplicate := seen[axiom]; duplicate {
			return "", nil, fmt.Errorf("duplicate axiom %q", axiom)
		}
		seen[axiom] = struct{}{}
		if axiom == "sorryAx" {
			return "", nil, fmt.Errorf("sorryAx is forbidden")
		}
		if !isAllowedStandardAxiom(axiom) {
			return "", nil, fmt.Errorf("axiom %q is not in the standard allowlist %v", axiom, standardAxiomsOrdered)
		}
		axioms = append(axioms, axiom)
	}
	return name, axioms, nil
}
