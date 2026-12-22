// Package leanbridge provides standalone GoTT verification primitives.
package leanbridge

import (
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
)

const (
	testManifestID          = "TEST-ONE"
	testManifestLean        = "Teamwork.Model.One"
	testManifestHash        = "0123456789abcdef"
	testManifestRef         = "TEST-ONE:0123456789ab"
	testManifestTool        = PinnedLeanToolchain
	testManifestDomain      = "Teamwork.Model.State"
	testManifestDomainHash  = "fedcba9876543210"
	testManifestOtherDomain = "Teamwork.Model.Other"
)

func syntheticManifest(withDomain bool) []byte {
	domain := ""
	if withDomain {
		domain = fmt.Sprintf("\n      :domain\n      %q\n      :domain-hash\n      %q", testManifestDomain, testManifestDomainHash)
	}
	return []byte(fmt.Sprintf(`(
  manifest
  :schema
  1
  :toolchain
  %q
  :items
  (
    (
      :id
      %q
      :lean
      %q
      :hash
      %q
      :ref
      %q
      :go
      "RestartCapReached (restartcap.go)"
      :tests
      (
        "TestRestartCap"
      )
      :status
      "covered"
      :reason
      ""%s
    )
  )
)
`, testManifestTool, testManifestID, testManifestLean, testManifestHash, testManifestRef, domain))
}

func syntheticManifestWithDomain(domain string) []byte {

	quoted := `"` + strings.NewReplacer("\\", "\\\\", "\"", "\\\"").Replace(domain) + `"`
	data := strings.Replace(string(syntheticManifest(false)), "      :reason\n", "      :domain\n      "+quoted+"\n      :domain-hash\n      \""+testManifestDomainHash+"\"\n      :reason\n", 1)
	return []byte(data)
}

// syntheticHashReport describes a live claim with no semantic domain. The two
// trailing empty fields are required by the authenticated report format.
func syntheticHashReport(hash string) string {
	return fmt.Sprintf("%s\t%s\t%s\t\t\n", testManifestID, testManifestLean, hash)
}

func syntheticDeclarationReport(domain, domainHash string) string {
	return fmt.Sprintf("%s\t%s\t%s\t%s\t%s\n", testManifestID, testManifestLean, testManifestHash, domain, domainHash)
}

func syntheticDomainHashReport() string {
	return syntheticDeclarationReport(testManifestDomain, testManifestDomainHash)
}

func syntheticDeclarationHashes(domain, domainHash string) map[string]declarationHash {
	return map[string]declarationHash{
		testManifestID: {LeanName: testManifestLean, Hash: testManifestHash, Domain: domain, DomainHash: domainHash},
	}
}

// syntheticExpectedDomains is explicitly test-only authoritative metadata. It
// is never inferred from the manifest being tested.
func syntheticExpectedDomains(domain string) map[string]string {
	if domain == "" {
		return nil
	}
	return map[string]string{testManifestID: domain}
}

func authenticatedSyntheticManifest(t *testing.T, data []byte, domain, domainHash string) *Manifest {
	t.Helper()
	m, err := ParseManifest(data)
	if err != nil {
		t.Fatalf("ParseManifest: %v", err)
	}
	if err := m.validateDeclarationHashes(syntheticDeclarationHashes(domain, domainHash), syntheticExpectedDomains(domain)); err != nil {
		t.Fatalf("validateDeclarationHashes: %v", err)
	}
	return m
}

func TestParseManifestLookupAndVerificationMetadata(t *testing.T) {
	m, err := ParseManifest(syntheticManifest(false))
	if err != nil {
		t.Fatalf("ParseManifest: %v", err)
	}
	if m.Schema != ManifestSchema || m.Toolchain != PinnedLeanToolchain || len(m.Items) != 1 {
		t.Fatalf("unexpected manifest: %+v", m)
	}
	item, err := m.Item(testManifestID)
	if err != nil {
		t.Fatalf("Item: %v", err)
	}
	if item.LeanName != testManifestLean || item.Hash != testManifestHash || item.Ref != testManifestRef {
		t.Fatalf("unexpected item: %+v", item)
	}
	item.Tests[0] = "mutated"
	again, err := m.Item(testManifestID)
	if err != nil {
		t.Fatal(err)
	}
	if again.Tests[0] != "TestRestartCap" {
		t.Fatalf("Item returned aliased test slice: %+v", again.Tests)
	}
	if _, err := m.Item("MISSING"); err == nil {
		t.Fatal("unknown spec ID was accepted")
	}
	if _, err := m.Item(""); err == nil {
		t.Fatal("empty spec ID was accepted")
	}
	if err := m.ValidateForVerification(); err == nil || !strings.Contains(err.Error(), "semantic domain") {
		t.Fatalf("missing domain was not rejected: %v", err)
	}

	withDomain, err := ParseManifest(syntheticManifest(true))
	if err != nil {
		t.Fatalf("ParseManifest with domain: %v", err)
	}
	if err := withDomain.ValidateForVerification(); err == nil || !strings.Contains(err.Error(), "authenticated by live Lean") {
		t.Fatalf("domain metadata was treated as live authentication: %v", err)
	}
	if err := withDomain.validateDeclarationHashes(syntheticDeclarationHashes(testManifestDomain, testManifestDomainHash), syntheticExpectedDomains(testManifestDomain)); err != nil {
		t.Fatalf("matching declaration/domain report rejected: %v", err)
	}
	if err := withDomain.ValidateForVerification(); err != nil {
		t.Fatalf("authenticated domain metadata rejected: %v", err)
	}
}

func TestManifestDomainValidationFailsClosed(t *testing.T) {
	invalid := []struct {
		name   string
		domain string
	}{
		{name: "anonymous", domain: "_"},
		{name: "anonymous component", domain: "Teamwork._.State"},
		{name: "free form", domain: "not a domain"},
		{name: "leading whitespace", domain: " Teamwork.Model.State"},
		{name: "trailing whitespace", domain: "Teamwork.Model.State\t"},
		{name: "embedded newline", domain: "Teamwork.Model.\nState"},
		{name: "newline and junk", domain: "Teamwork.Model.State\njunk"},
		{name: "empty", domain: ""},
		{name: "whitespace only", domain: " \t\n"},
		{name: "control", domain: "Teamwork.Model.State\x00"},
		{name: "empty component", domain: "Teamwork..State"},
		{name: "leading dot", domain: ".Teamwork.Model.State"},
		{name: "trailing dot", domain: "Teamwork.Model."},
		{name: "path junk", domain: "Teamwork/Model/State"},
		{name: "multiple names", domain: "Teamwork.Model.State Teamwork.Model.Other"},
	}
	for _, tt := range invalid {
		t.Run(tt.name, func(t *testing.T) {
			if _, err := ParseManifest(syntheticManifestWithDomain(tt.domain)); err == nil || !strings.Contains(err.Error(), "semantic domain") {
				t.Fatalf("ParseManifest accepted invalid domain %q: %v", tt.domain, err)
			}

			m, err := ParseManifest(syntheticManifest(true))
			if err != nil {
				t.Fatal(err)
			}
			m.Items[0].Domain = tt.domain
			if tt.domain == "" {
				m.Items[0].DomainHash = ""
			}
			if err := m.ValidateForVerification(); err == nil || !strings.Contains(err.Error(), "semantic domain") {
				t.Fatalf("ValidateForVerification accepted invalid domain %q: %v", tt.domain, err)
			}
		})
	}

	valid := []string{
		"Teamwork.Model.State",
		"_root_.Teamwork.Model.State",
		"Teamwork.Model.State2",
		"Teamwork.Model.State'",
		"Teamwork.Model.isValid?",
		"Teamwork.Model.State!",
		"Teamwork.Δ.State",
		"State",
	}
	for _, domain := range valid {
		t.Run("valid "+domain, func(t *testing.T) {
			m := authenticatedSyntheticManifest(t, syntheticManifestWithDomain(domain), domain, testManifestDomainHash)
			if err := m.ValidateForVerification(); err != nil {
				t.Fatalf("ValidateForVerification rejected authenticated domain %q: %v", domain, err)
			}
		})
	}
}

func TestValidateForVerificationRequiresEveryItemDomain(t *testing.T) {
	m, err := ParseManifest(syntheticManifest(true))
	if err != nil {
		t.Fatal(err)
	}
	second := m.Items[0]
	second.ID = "TEST-TWO"
	second.LeanName = "Teamwork.Model.Two"
	second.Hash = "1111111111111111"
	second.Ref = "TEST-TWO:111111111111"
	second.Domain = ""
	second.DomainHash = ""
	m.Items = append(m.Items, second)
	if err := m.ValidateForVerification(); err == nil || !strings.Contains(err.Error(), "TEST-TWO") || !strings.Contains(err.Error(), "semantic domain") {
		t.Fatalf("manifest with an unrelated item missing a domain was accepted: %v", err)
	}
}

func TestValidateDeclarationHashesFailsClosed(t *testing.T) {
	valid := syntheticDeclarationHashes(testManifestDomain, testManifestDomainHash)
	tests := []struct {
		name   string
		actual map[string]declarationHash
		want   string
	}{
		{name: "stale hash", actual: map[string]declarationHash{testManifestID: {LeanName: testManifestLean, Hash: "1111111111111111", Domain: testManifestDomain, DomainHash: testManifestDomainHash}}, want: "stale declaration hash"},
		{name: "renamed declaration", actual: map[string]declarationHash{testManifestID: {LeanName: "Teamwork.Model.Two", Hash: testManifestHash, Domain: testManifestDomain, DomainHash: testManifestDomainHash}}, want: "declaration changed"},
		{name: "missing report", actual: map[string]declarationHash{}, want: "has 0 entries"},
		{name: "unknown report", actual: map[string]declarationHash{"OTHER": {LeanName: testManifestLean, Hash: testManifestHash}}, want: "missing spec"},
		{name: "malformed live hash", actual: map[string]declarationHash{testManifestID: {LeanName: testManifestLean, Hash: "not-a-hash", Domain: testManifestDomain, DomainHash: testManifestDomainHash}}, want: "malformed hash"},
		{name: "missing live domain", actual: syntheticDeclarationHashes("", ""), want: "no live authenticated semantic domain"},
		{name: "replacement live domain", actual: syntheticDeclarationHashes(testManifestOtherDomain, testManifestDomainHash), want: "domain declaration changed"},
		{name: "stale domain hash", actual: syntheticDeclarationHashes(testManifestDomain, "1111111111111111"), want: "stale semantic domain hash"},
		{name: "malformed domain hash", actual: syntheticDeclarationHashes(testManifestDomain, "not-a-hash"), want: "live domain has malformed hash"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			m, err := ParseManifest(syntheticManifest(true))
			if err != nil {
				t.Fatal(err)
			}
			err = m.validateDeclarationHashes(tt.actual, syntheticExpectedDomains(testManifestDomain))
			if err == nil || !strings.Contains(err.Error(), tt.want) {
				t.Fatalf("got error %v, want substring %q", err, tt.want)
			}
		})
	}
	m := authenticatedSyntheticManifest(t, syntheticManifest(true), testManifestDomain, testManifestDomainHash)
	if err := m.validateDeclarationHashes(valid, syntheticExpectedDomains(testManifestDomain)); err != nil {
		t.Fatalf("valid report rejected: %v", err)
	}

	if err := m.validateDeclarationHashes(syntheticDeclarationHashes("", ""), syntheticExpectedDomains(testManifestDomain)); err == nil {
		t.Fatal("missing domain report was accepted")
	}
	if err := m.ValidateForVerification(); err == nil || !strings.Contains(err.Error(), "authenticated by live Lean") {
		t.Fatalf("failed revalidation left stale authentication: %v", err)
	}
}

func TestManifestRequiresIndependentExpectedDomain(t *testing.T) {
	m, err := ParseManifest(syntheticManifestWithDomain(testManifestOtherDomain))
	if err != nil {
		t.Fatal(err)
	}

	report := syntheticDeclarationHashes(testManifestOtherDomain, testManifestDomainHash)
	if err := m.validateDeclarationHashes(report, nil); err == nil || !strings.Contains(err.Error(), "independently authoritative") {
		t.Fatalf("self-asserted replacement domain authenticated: %v", err)
	}
	if err := m.validateDeclarationHashes(report, syntheticExpectedDomains(testManifestDomain)); err == nil || !strings.Contains(err.Error(), "does not match") {
		t.Fatalf("replacement domain matched a different authoritative domain: %v", err)
	}
	if err := m.validateDeclarationHashes(report, syntheticExpectedDomains(testManifestOtherDomain)); err != nil {
		t.Fatalf("explicit test-only authoritative domain rejected: %v", err)
	}
	if err := m.ValidateForVerification(); err != nil {
		t.Fatalf("synthetic authoritative authentication rejected: %v", err)
	}
}

func TestManifestRejectsTamperedReplacementDomain(t *testing.T) {
	m := authenticatedSyntheticManifest(t, syntheticManifest(true), testManifestDomain, testManifestDomainHash)
	m.Items[0].Domain = testManifestOtherDomain
	if err := m.ValidateForVerification(); err == nil || !strings.Contains(err.Error(), "changed after live Lean authentication") {
		t.Fatalf("mutated replacement domain remained authenticated: %v", err)
	}

	replacement, err := ParseManifest(syntheticManifestWithDomain(testManifestOtherDomain))
	if err != nil {
		t.Fatal(err)
	}
	if err := replacement.validateDeclarationHashes(syntheticDeclarationHashes(testManifestOtherDomain, "1111111111111111"), syntheticExpectedDomains(testManifestOtherDomain)); err == nil || !strings.Contains(err.Error(), "stale semantic domain hash") {
		t.Fatalf("replacement domain with old hash was accepted: %v", err)
	}
}

func TestManifestAuthenticationDetectsStructuralMutation(t *testing.T) {
	m := authenticatedSyntheticManifest(t, syntheticManifest(true), testManifestDomain, testManifestDomainHash)
	m.Items[0].Tests[0] = "MUTATED"
	if err := m.ValidateForVerification(); err == nil || !strings.Contains(err.Error(), "changed after live Lean authentication") {
		t.Fatalf("mutated manifest remained authenticated: %v", err)
	}
}

func TestParseManifestRejectsMalformedMetadata(t *testing.T) {
	valid := string(syntheticManifest(false))
	withDomain := string(syntheticManifest(true))
	tests := []struct {
		name string
		data []byte
		want string
	}{
		{name: "empty", data: nil, want: "expected a top-level term"},
		{name: "trailing term", data: []byte(valid + "()"), want: "unexpected data"},
		{name: "bad schema", data: []byte(strings.Replace(valid, ":schema\n  1", ":schema\n  2", 1)), want: "unsupported manifest schema"},
		{name: "wrong toolchain", data: []byte(strings.Replace(valid, testManifestTool, "leanprover/lean4:v4.37.1", 1)), want: "does not match pinned toolchain"},
		{name: "unknown field", data: []byte(strings.Replace(valid, ":go", ":unknown", 1)), want: "unknown field"},
		{name: "duplicate field", data: []byte(strings.Replace(valid, ":schema\n  1", ":schema\n  1\n  :schema\n  1", 1)), want: "duplicate field"},
		{name: "missing field", data: []byte(strings.Replace(valid, "      :go\n      \"RestartCapReached (restartcap.go)\"\n", "", 1)), want: "missing required field :go"},
		{name: "stale ref", data: []byte(strings.Replace(valid, testManifestRef, "TEST-ONE:0000000000000", 1)), want: "stale or malformed ref"},
		{name: "bad status", data: []byte(strings.Replace(valid, `"covered"`, `"covered-ish"`, 1)), want: "unknown status"},
		{name: "gap without reason", data: []byte(strings.Replace(strings.Replace(valid, `"covered"`, `"gap"`, 1), ":reason\n      \"\"", ":reason\n      \" \"", 1)), want: "requires a non-empty reason"},
		{name: "bad string escape", data: []byte(strings.Replace(valid, `"TestRestartCap"`, `"Test\q"`, 1)), want: "invalid string escape"},
		{name: "invalid UTF-8", data: append([]byte(valid), 0xff), want: "valid UTF-8"},
		{name: "domain without hash", data: []byte(strings.Replace(valid, "      :reason\n", "      :domain\n      \"Teamwork.Model.State\"\n      :reason\n", 1)), want: "together"},
		{name: "hash without domain", data: []byte(strings.Replace(valid, "      :reason\n", "      :domain-hash\n      \""+testManifestDomainHash+"\"\n      :reason\n", 1)), want: "together"},
		{name: "anonymous domain", data: syntheticManifestWithDomain("_"), want: "semantic domain"},
		{name: "bad domain hash", data: []byte(strings.Replace(withDomain, testManifestDomainHash, "not-a-hash", 1)), want: "malformed semantic domain hash"},
	}
	for _, tt := range tests {
		t.Run(tt.name, func(t *testing.T) {
			_, err := ParseManifest(tt.data)
			if err == nil || !strings.Contains(err.Error(), tt.want) {
				t.Fatalf("got error %v, want substring %q", err, tt.want)
			}
		})
	}
}

func TestParseManifestRejectsSchemaOverflowBeforeIntConversion(t *testing.T) {
	valid := string(syntheticManifest(false))
	data := []byte(strings.Replace(valid, ":schema\n  1", ":schema\n  4294967297", 1))
	_, err := ParseManifest(data)
	if err == nil || !strings.Contains(err.Error(), "schema") {
		t.Fatalf("schema 4294967297 was accepted or failed for an unrelated reason: %v", err)
	}
	if strconv.IntSize == 32 && !strings.Contains(err.Error(), "outside the range of int") {
		t.Fatalf("32-bit schema overflow was not rejected before int conversion: %v", err)
	}
}

func TestParseManifestDeclarationHashReport(t *testing.T) {
	if _, err := parseManifestDeclarationHashes([]byte(syntheticHashReport(testManifestHash))); err != nil {
		t.Fatalf("domain-less report rejected: %v", err)
	}
	if _, err := parseManifestDeclarationHashes([]byte(syntheticDomainHashReport())); err != nil {
		t.Fatalf("domain report rejected: %v", err)
	}
	for _, tt := range []struct {
		name string
		data string
		want string
	}{
		{name: "legacy three fields", data: fmt.Sprintf("%s\t%s\t%s\n", testManifestID, testManifestLean, testManifestHash), want: "must contain"},
		{name: "domain without hash", data: fmt.Sprintf("%s\t%s\t%s\t%s\t\n", testManifestID, testManifestLean, testManifestHash, testManifestDomain), want: "together"},
		{name: "anonymous live domain", data: syntheticDeclarationReport("_", testManifestDomainHash), want: "invalid live domain"},
		{name: "duplicate", data: syntheticHashReport(testManifestHash) + syntheticHashReport(testManifestHash), want: "duplicate"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			_, err := parseManifestDeclarationHashes([]byte(tt.data))
			if err == nil || !strings.Contains(err.Error(), tt.want) {
				t.Fatalf("got error %v, want %q", err, tt.want)
			}
		})
	}
}

func TestManifestExecutableFromEnvironmentRejectsAmbiguousPATH(t *testing.T) {
	root := t.TempDir()
	relativeDir := filepath.Join(root, "relative-tools")
	absoluteDir := filepath.Join(root, "absolute-tools")
	if err := os.MkdirAll(relativeDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(absoluteDir, 0o755); err != nil {
		t.Fatal(err)
	}
	for _, dir := range []string{relativeDir, absoluteDir} {
		if err := os.WriteFile(filepath.Join(dir, "lean"), []byte("#!/bin/sh\nexit 0\n"), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	cwd, err := os.Getwd()
	if err != nil {
		t.Fatal(err)
	}
	relative, err := filepath.Rel(cwd, relativeDir)
	if err != nil {
		t.Fatal(err)
	}
	for _, tt := range []struct {
		name string
		path string
		want string
	}{
		{name: "relative entry", path: strings.Join([]string{relative, absoluteDir}, string(os.PathListSeparator)), want: "relative"},
		{name: "empty entry", path: strings.Join([]string{"", absoluteDir}, string(os.PathListSeparator)), want: "empty"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			_, err := manifestExecutableFromEnvironment("lean", []string{"PATH=" + tt.path})
			if err == nil || !strings.Contains(err.Error(), tt.want) {
				t.Fatalf("ambiguous PATH was accepted: %v", err)
			}
		})
	}
	t.Run("safe absolute PATH", func(t *testing.T) {
		if !manifestFileNoFollowSupported {
			t.Skip("safe executable identity requires no-follow file handles")
		}
		got, err := manifestExecutableFromEnvironment("lean", []string{"PATH=" + absoluteDir})
		if err != nil {
			t.Fatalf("absolute PATH rejected: %v", err)
		}
		if want := filepath.Join(absoluteDir, "lean"); got != want {
			t.Fatalf("resolved executable %q, want %q", got, want)
		}
	})
}

func TestManifestLookPathRejectsUnsafeOriginalPATH(t *testing.T) {
	separator := string(os.PathListSeparator)
	absoluteDir := t.TempDir()
	lean := filepath.Join(absoluteDir, "lean")
	if err := os.WriteFile(lean, []byte("#!/bin/sh\nexit 0\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	for _, tt := range []struct {
		name string
		path string
		want string
	}{
		{name: "empty path", path: "", want: "empty"},
		{name: "leading empty entry", path: separator + absoluteDir, want: "empty"},
		{name: "trailing empty entry", path: absoluteDir + separator, want: "empty"},
		{name: "adjacent empty entries", path: absoluteDir + separator + separator + absoluteDir, want: "empty"},
		{name: "relative entry", path: "relative-tools" + separator + absoluteDir, want: "relative"},
	} {
		t.Run(tt.name, func(t *testing.T) {
			_, err := manifestLookPath("lean", []string{"PATH=" + tt.path})
			if err == nil || !strings.Contains(err.Error(), tt.want) {
				t.Fatalf("manifestLookPath accepted unsafe PATH %q: %v", tt.path, err)
			}
		})
	}
	t.Run("safe absolute PATH", func(t *testing.T) {
		if !manifestFileNoFollowSupported {
			t.Skip("safe executable identity requires no-follow file handles")
		}
		got, err := manifestLookPath("lean", []string{"PATH=" + absoluteDir})
		if err != nil {
			t.Fatalf("manifestLookPath rejected a safe absolute PATH: %v", err)
		}
		if want := filepath.Join(absoluteDir, "lean"); got != want {
			t.Fatalf("resolved executable %q, want %q", got, want)
		}
	})
}
