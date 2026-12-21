// Synthetic fixture — mechanics only; not production verification
package leanbridge

import (
	"bytes"
	"context"
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
	"testing"
	"time"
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
	// The c-sexp string grammar intentionally accepts raw newlines and controls
	// so domain validation, rather than string escaping, is tested here.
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

			// Validation remains defense-in-depth for exported structural views.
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
	// A failed revalidation invalidates an earlier successful authentication.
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
	// Even a matching, freshly recomputed live report is insufficient when the
	// expected domain is not independently authoritative.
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

	// A valid replacement name with the old hash is still stale, even when the
	// replacement itself resolves in a live environment.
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

type fakeManifestLake struct {
	root       string
	lake       string
	lean       string
	generator  string
	tempParent string
}

func newFakeManifestLake(t *testing.T, manifest []byte, hashReport string) *fakeManifestLake {
	t.Helper()
	root := t.TempDir()
	// Keep a minimal real gitdir shape so the production authentication path
	// exercises its fresh-gitdir logic rather than bypassing it for fixtures.
	fakeGitDir := filepath.Join(root, ".git")
	if err := os.MkdirAll(filepath.Join(fakeGitDir, "objects", "info"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(filepath.Join(fakeGitDir, "refs", "heads"), 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(fakeGitDir, "HEAD"), []byte(PinnedMicroPiRevision+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(fakeGitDir, "config"), []byte("[core]\n\trepositoryformatversion = 0\n\tbare = false\n\tfilemode = true\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	formal := filepath.Join(root, "formal")
	if err := os.MkdirAll(formal, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(formal, "lean-toolchain"), []byte(PinnedLeanToolchain+"\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	manifestPath := filepath.Join(root, "synthetic-manifest.csexp")
	if err := os.WriteFile(manifestPath, manifest, 0o644); err != nil {
		t.Fatal(err)
	}
	hashesPath := filepath.Join(root, "synthetic-hashes.txt")
	if err := os.WriteFile(hashesPath, []byte(hashReport), 0o644); err != nil {
		t.Fatal(err)
	}
	generator := filepath.Join(root, "fake-generator")
	generatorScript := `#!/bin/sh
set -eu
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.37.0"
cp "$GOTT_TEST_MANIFEST" "$1"
`
	if err := os.WriteFile(generator, []byte(generatorScript), 0o755); err != nil {
		t.Fatal(err)
	}
	// Keep the fake pinned Lean outside the fake source root so the captured
	// Lake PATH can be inspected without confusing source and toolchain paths.
	toolRoot := t.TempDir()
	// Synthetic generation must not depend on the caller's HOME or installed
	// Elan. Use a canonical, explicitly validated directory; fallback-specific
	// regressions override this with their own HOME and ELAN_HOME state.
	elanParent, err := filepath.EvalSymlinks(toolRoot)
	if err != nil {
		t.Fatal(err)
	}
	safeElanHome := filepath.Join(elanParent, "elan")
	if err := os.Mkdir(safeElanHome, 0o700); err != nil {
		t.Fatal(err)
	}
	t.Setenv("ELAN_HOME", safeElanHome)
	leanScript := `#!/bin/sh
set -eu
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.37.0"
if [ "${1:-}" = "--version" ]; then
  printf '%s\n' 'Lean (version 4.37.0, x86_64-unknown-linux-gnu)'
  exit 0
fi
cat "$GOTT_TEST_HASHES"
`
	lean := filepath.Join(toolRoot, "lean")
	if err := os.WriteFile(lean, []byte(leanScript), 0o755); err != nil {
		t.Fatal(err)
	}
	lake := filepath.Join(root, "fake-lake")
	script := `#!/bin/sh
set -eu
if [ "$1" = "env" ] && [ "$#" -eq 1 ]; then
  printf 'LEAN_PATH=%s\n' "$PWD/.lake/build/lib/lean"
  printf 'LEAN_SRC_PATH=%s\n' "$PWD"
  printf 'PATH=%s\n' "$PWD/.lake/build/bin:$PATH"
  exit 0
fi
if [ "$1" = "env" ] && [ "$2" = "lean" ] && [ "$3" = "--version" ]; then
  printf '%s\n' 'Lean (version 4.37.0, x86_64-unknown-linux-gnu)'
  exit 0
fi
if [ "$1" = "build" ] && [ "$2" = "Teamwork" ] && [ "$3" = "spec-manifest" ] && [ "$#" -eq 3 ]; then
  if [ "${GOTT_TEST_BUILD_MODIFY:-0}" = "1" ]; then
    # Restore the bytes but leave the pinned file writable. Sealing must catch
    # this before the generator can execute.
    chmod 644 lean-toolchain
    printf '%s\n' 'transient modification' > lean-toolchain
    printf '%s\n' 'leanprover/lean4:v4.37.0' > lean-toolchain
  fi
  if [ "${GOTT_TEST_CHANGE_REVISION:-0}" = "1" ]; then
    # Simulate a same-UID attacker temporarily chmodding the locked parent.
    # The post-build Git recheck must still reject the changed revision.
    chmod 755 ..
    chmod 644 ../.fake-revision
    printf '%s\n' '0000000000000000000000000000000000000000' > ../.fake-revision
    chmod 444 ../.fake-revision
    chmod 555 ..
  fi
  mkdir -p .lake/build/bin .lake/build/lib/lean
  cp "$GOTT_TEST_ROOT/fake-generator" .lake/build/bin/spec-manifest
  chmod 755 .lake/build/bin/spec-manifest
  exit 0
fi
printf 'unexpected fake lake invocation: %s\n' "$*" >&2
exit 2
`
	if err := os.WriteFile(lake, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	// Synthetic generation still exercises the real source-pin command path.
	// This fake git reports an explicit checkout state so wrong-revision and
	// dirty-tree tests can drive the same production validation logic.
	git := filepath.Join(root, "git")
	gitScript := `#!/bin/sh
set -eu
if [ "${1:-}" = "-C" ]; then shift 2; fi
while [ "${1:-}" = "-c" ]; do shift 2; done
if [ -n "${GOTT_TEST_GIT_ENV_LOG:-}" ]; then
  printf '%s\n' '--- invocation ---' >> "$GOTT_TEST_GIT_ENV_LOG"
  env >> "$GOTT_TEST_GIT_ENV_LOG"
fi
case "${1:-}" in
  rev-parse)
    case "${2:-}" in
      --show-toplevel) pwd -P ;;
      --is-inside-work-tree) printf 'true\n' ;;
      HEAD)
        if [ -f .fake-revision ]; then cat .fake-revision; else printf '%s\n' "$GOTT_TEST_REVISION"; fi
        ;;
      'HEAD^{tree}') printf '1111111111111111111111111111111111111111\n' ;;
      *) printf 'unexpected fake git rev-parse invocation: %s\n' "$*" >&2; exit 2 ;;
    esac
    ;;
  status)
    if [ -f .fake-dirty ] || { [ "$GOTT_TEST_DIRTY" = "1" ] && [ ! -f .fake-revision ]; }; then
      printf ' M formal/Spec.lean\n'
    fi
    ;;
  read-tree|diff|checkout-index|ls-files)
    ;;
  clone)
    for arg in "$@"; do last=$arg; done
    mkdir -p "$last/formal"
    cp "$GOTT_TEST_ROOT/formal/lean-toolchain" "$last/formal/lean-toolchain"
    mkdir -p "$last/.git/objects/info" "$last/.git/refs/heads" "$last/.git/refs/tags"
    printf '%s\n' "$GOTT_TEST_REVISION" > "$last/.git/HEAD"
    printf '[core]\n\trepositoryformatversion = 0\n\tbare = false\n\tfilemode = true\n' > "$last/.git/config"
    printf '%s\n' "$GOTT_TEST_REVISION" > "$last/.fake-revision"
    ;;
  checkout)
    [ "${2:-}" = "--detach" ] && [ "${3:-}" = "$GOTT_TEST_REVISION" ]
    ;;
  *) printf 'unexpected fake git invocation: %s\n' "$*" >&2; exit 2 ;;
esac
`
	if err := os.WriteFile(git, []byte(gitScript), 0o755); err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", strings.Join([]string{root, toolRoot, os.Getenv("PATH")}, string(os.PathListSeparator)))
	t.Setenv("GOTT_TEST_ROOT", root)
	t.Setenv("GOTT_TEST_REVISION", PinnedMicroPiRevision)
	t.Setenv("GOTT_TEST_DIRTY", "0")
	t.Setenv("GOTT_TEST_CHANGE_REVISION", "0")
	t.Setenv("GOTT_TEST_BUILD_MODIFY", "0")
	t.Setenv("GOTT_TEST_MANIFEST", manifestPath)
	t.Setenv("GOTT_TEST_HASHES", hashesPath)
	tempParent := t.TempDir()
	return &fakeManifestLake{root: root, lake: lake, lean: lean, generator: generator, tempParent: tempParent}
}

func (f *fakeManifestLake) options() ManifestOptions {
	return ManifestOptions{MicroPiDir: f.root, Lake: f.lake, TempDir: f.tempParent, Timeout: 5 * time.Second}
}

func assertNoManifestTempdirs(t *testing.T, parent string) {
	t.Helper()
	entries, err := os.ReadDir(parent)
	if err != nil {
		t.Fatal(err)
	}
	if len(entries) != 0 {
		names := make([]string, 0, len(entries))
		for _, entry := range entries {
			names = append(names, entry.Name())
		}
		t.Fatalf("temporary manifest directories were not cleaned up: %v", names)
	}
}

func TestGenerateManifestValidatesAndCleansUp(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	session, err := GenerateManifest(context.Background(), fake.options())
	if err != nil {
		t.Fatalf("GenerateManifest: %v", err)
	}
	dir := session.dir
	if _, err := os.Stat(dir); err != nil {
		t.Fatalf("session directory missing before Close: %v", err)
	}
	data, err := session.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(data, syntheticManifest(false)) {
		t.Fatal("session bytes differ from generated fixture")
	}
	data[0] = 'X'
	dataAgain, err := session.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(dataAgain, syntheticManifest(false)) {
		t.Fatal("Bytes returned aliased storage")
	}
	manifest, err := session.StructuralManifest()
	if err != nil {
		t.Fatal(err)
	}
	manifest.Items[0].ID = "MUTATED"
	manifestAgain, err := session.StructuralManifest()
	if err != nil {
		t.Fatal(err)
	}
	if manifestAgain.Items[0].ID != testManifestID {
		t.Fatal("Manifest returned aliased storage")
	}
	if err := session.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	if _, err := os.Stat(dir); !os.IsNotExist(err) {
		t.Fatalf("session directory still exists after Close: %v", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
	if _, err := session.Bytes(); err == nil {
		t.Fatal("Bytes succeeded after Close")
	}
	if _, err := session.Manifest(); err == nil {
		t.Fatal("Manifest succeeded after Close")
	}
	if err := session.Close(); err != nil {
		t.Fatalf("second Close: %v", err)
	}
}

func TestGenerateManifestMissingDomainIsStructuralOnly(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	session, err := GenerateManifest(context.Background(), fake.options())
	if err != nil {
		t.Fatalf("structural GenerateManifest: %v", err)
	}
	defer session.Close()
	if _, err := session.Manifest(); err == nil || !strings.Contains(err.Error(), "not ready for verification") {
		t.Fatalf("Manifest treated a domain-less session as verification-ready: %v", err)
	}
	structural, err := session.StructuralManifest()
	if err != nil {
		t.Fatalf("StructuralManifest: %v", err)
	}
	if err := structural.ValidateForVerification(); err == nil || !strings.Contains(err.Error(), "semantic domain") {
		t.Fatalf("domain-less structural manifest passed verification validation: %v", err)
	}
	if _, err := session.Bytes(); err != nil {
		t.Fatalf("Bytes for structural inspection: %v", err)
	}
	if err := session.Close(); err != nil {
		t.Fatalf("Close: %v", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

func TestGenerateManifestRejectsNondeterministicOutputAndCleansUp(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	countPath := filepath.Join(fake.root, "generator-count")
	t.Setenv("GOTT_TEST_COUNT", countPath)
	script := `#!/bin/sh
set -eu
count=0
if [ -f "$GOTT_TEST_COUNT" ]; then count=$(cat "$GOTT_TEST_COUNT"); fi
count=$((count + 1))
printf '%s\n' "$count" > "$GOTT_TEST_COUNT"
cp "$GOTT_TEST_MANIFEST" "$1"
if [ "$count" -gt 1 ]; then printf '; non-deterministic\n' >> "$1"; fi
`
	if err := os.WriteFile(fake.generator, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	session, err := GenerateManifest(context.Background(), fake.options())
	if session != nil {
		t.Fatal("generation returned a session for nondeterministic output")
	}
	if err == nil || !strings.Contains(err.Error(), "not deterministic") {
		t.Fatalf("got error %v, want nondeterministic output error", err)
	}
	count, readErr := os.ReadFile(countPath)
	if readErr != nil {
		t.Fatal(readErr)
	}
	if strings.TrimSpace(string(count)) != "2" {
		t.Fatalf("generator ran %s times, want 2", strings.TrimSpace(string(count)))
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

func TestGenerateManifestRejectsStaleDeclarationHashAndCleansUp(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport("1111111111111111"))
	session, err := GenerateManifest(context.Background(), fake.options())
	if session != nil {
		t.Fatal("generation returned a session for stale hashes")
	}
	if err == nil || !strings.Contains(err.Error(), "stale declaration hash") {
		t.Fatalf("got error %v, want stale declaration hash", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

func TestGenerateManifestRejectsDomainExtensionWithoutAuthority(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	manifest := syntheticManifestWithDomain(testManifestOtherDomain)
	// The report matches the replacement and has a fresh-looking hash. Real
	// generation must still reject it because schema 1 supplies no independent
	// expected-domain authority.
	report := syntheticDeclarationReport(testManifestOtherDomain, "1111111111111111")
	fake := newFakeManifestLake(t, manifest, report)
	session, err := GenerateManifest(context.Background(), fake.options())
	if session != nil {
		t.Fatal("generation returned a session for an unauthenticated domain extension")
	}
	if err == nil || !strings.Contains(err.Error(), "real domain extensions are unsupported") {
		t.Fatalf("got error %v, want unsupported domain extension error", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

func TestGenerateManifestRejectsMalformedManifestAndCleansUp(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	malformed := bytes.Replace(syntheticManifest(false), []byte(testManifestRef), []byte("TEST-ONE:0000000000000"), 1)
	fake := newFakeManifestLake(t, malformed, syntheticHashReport(testManifestHash))
	session, err := GenerateManifest(context.Background(), fake.options())
	if session != nil {
		t.Fatal("generation returned a session for malformed metadata")
	}
	if err == nil || !strings.Contains(err.Error(), "stale or malformed ref") {
		t.Fatalf("got error %v, want malformed ref error", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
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

func TestManifestRelocatedLakeEnvironmentRejectsEmptyPATH(t *testing.T) {
	oldBuild := filepath.Join(t.TempDir(), "old-build")
	newBuild := filepath.Join(t.TempDir(), "new-build")
	path := strings.Join([]string{"", filepath.Join(oldBuild, "bin")}, string(os.PathListSeparator))
	lakeOutput := fmt.Sprintf("PATH=%s\nLEAN_PATH=%s\nLEAN_SRC_PATH=%s\n", path, oldBuild, oldBuild)
	_, err := manifestRelocatedLakeEnvironment(nil, []byte(lakeOutput), oldBuild, newBuild)
	if err == nil || !strings.Contains(err.Error(), "empty entry") {
		t.Fatalf("Lake environment with an empty PATH entry was accepted: %v", err)
	}
}

func TestGenerateManifestRejectsEmptyPATHBeforeNormalization(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	// The leading empty component used to be removed by manifestGitEnv before
	// manifestLookPath validated the PATH. Keep valid tool directories after it
	// so the old implementation can proceed and the regression is observable.
	path := strings.Join([]string{"", fake.root, filepath.Dir(fake.lean), os.Getenv("PATH")}, string(os.PathListSeparator))
	t.Setenv("PATH", path)
	session, err := GenerateManifest(context.Background(), fake.options())
	if session != nil {
		_ = session.Close()
		t.Fatal("generation returned a session with an empty PATH entry")
	}
	if err == nil || !strings.Contains(err.Error(), "empty entry") {
		t.Fatalf("got error %v, want empty PATH entry rejection", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

func TestManifestBoundCommandRejectsContentReplacement(t *testing.T) {
	if !manifestProcessSupported || !manifestHandleExecutionSupported || !manifestFileNoFollowSupported {
		t.Skip("manifest commands require supported no-follow and identity-bound process primitives")
	}
	dir := t.TempDir()
	lean := filepath.Join(dir, "lean")
	if err := os.WriteFile(lean, []byte("#!/bin/sh\nexit 0\n"), 0o755); err != nil {
		t.Fatal(err)
	}
	identity, err := manifestExecutableIdentityFor(lean)
	if err != nil {
		t.Fatal(err)
	}
	oldHook := manifestExecutableTestHook
	manifestExecutableTestHook = func(path string) {
		if path != lean {
			return
		}
		// os.WriteFile truncates the existing regular file, preserving its
		// inode while changing its contents.
		if err := os.WriteFile(lean, []byte("#!/bin/sh\nexit 1\n"), 0o755); err != nil {
			t.Fatal(err)
		}
	}
	t.Cleanup(func() { manifestExecutableTestHook = oldHook })
	_, _, err = runManifestCommandWithIdentity(context.Background(), lean, &identity, dir, []string{"PATH=" + dir})
	if err == nil || !strings.Contains(err.Error(), "content hash changed") {
		t.Fatalf("got error %v, want bound content-hash rejection", err)
	}
}

func TestGenerateManifestRejectsLeanInodeReplacement(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	oldHook := manifestExecutableTestHook
	replaced := false
	manifestExecutableTestHook = func(path string) {
		if path != fake.lean || replaced {
			return
		}
		replaced = true
		data, err := os.ReadFile(fake.lean)
		if err != nil {
			t.Fatal(err)
		}
		replacement := fake.lean + ".replacement"
		if err := os.WriteFile(replacement, data, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.Remove(fake.lean); err != nil {
			t.Fatal(err)
		}
		if err := os.Rename(replacement, fake.lean); err != nil {
			t.Fatal(err)
		}
	}
	t.Cleanup(func() { manifestExecutableTestHook = oldHook })
	session, err := GenerateManifest(context.Background(), fake.options())
	if session != nil {
		_ = session.Close()
		t.Fatal("generation returned a session after Lean inode replacement")
	}
	if err == nil || !strings.Contains(err.Error(), "device/inode identity changed") {
		t.Fatalf("got error %v, want bound Lean inode rejection", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

func TestGenerateManifestRejectsMismatchedLeanVersionAndHashExecutable(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	// The fake Lake still authenticates a good `lake env lean --version`, as
	// the old implementation did. The executable selected for the live probe
	// reports a different version only when asked directly. A correct
	// implementation must reject it instead of letting Lake authenticate one
	// binary and the hash probe use another.
	script := `#!/bin/sh
set -eu
if [ "${1:-}" = "--version" ]; then
  printf '%s\n' 'Lean (version 4.37.1, x86_64-unknown-linux-gnu)'
  exit 0
fi
cat "$GOTT_TEST_HASHES"
`
	if err := os.WriteFile(fake.lean, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	session, err := GenerateManifest(context.Background(), fake.options())
	if session != nil {
		t.Fatal("generation returned a session for mismatched Lean executables")
	}
	if err == nil || !strings.Contains(err.Error(), "Lean toolchain mismatch") {
		t.Fatalf("got error %v, want explicit Lean version mismatch", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

func TestGenerateManifestMissingTool(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	opts := fake.options()
	opts.Lake = filepath.Join(fake.root, "does-not-exist")
	session, err := GenerateManifest(context.Background(), opts)
	if session != nil {
		t.Fatal("generation returned a session without Lake")
	}
	if err == nil || !strings.Contains(err.Error(), "find Lake executable") {
		t.Fatalf("got error %v, want missing Lake error", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

func TestGenerateManifestRejectsWrongToolchain(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	if err := os.WriteFile(filepath.Join(fake.root, "formal", "lean-toolchain"), []byte("leanprover/lean4:v4.37.1\n"), 0o644); err != nil {
		t.Fatal(err)
	}
	session, err := GenerateManifest(context.Background(), fake.options())
	if session != nil {
		t.Fatal("generation returned a session for wrong toolchain")
	}
	if err == nil || !strings.Contains(err.Error(), "does not match pinned toolchain") {
		t.Fatalf("got error %v, want toolchain mismatch", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

func TestGenerateManifestRejectsWrongMicroPiRevision(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	t.Setenv("GOTT_TEST_REVISION", strings.Repeat("0", 40))
	session, err := GenerateManifest(context.Background(), fake.options())
	if session != nil {
		t.Fatal("generation returned a session for an unpinned revision")
	}
	if err == nil || !strings.Contains(err.Error(), "not the pinned full revision") {
		t.Fatalf("got error %v, want wrong revision rejection", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

func TestGenerateManifestRejectsDirtyMicroPiCheckout(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	t.Setenv("GOTT_TEST_DIRTY", "1")
	session, err := GenerateManifest(context.Background(), fake.options())
	if session != nil {
		t.Fatal("generation returned a session for a dirty checkout")
	}
	if err == nil || !strings.Contains(err.Error(), "not clean") {
		t.Fatalf("got error %v, want dirty checkout rejection", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

func TestGenerateManifestCleansUpAfterGeneratorFailure(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	script := `#!/bin/sh
set -eu
printf 'synthetic generator failure\n' >&2
exit 7
`
	if err := os.WriteFile(fake.generator, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	session, err := GenerateManifest(context.Background(), fake.options())
	if session != nil {
		t.Fatal("generation returned a session after generator failure")
	}
	if err == nil || !strings.Contains(err.Error(), "synthetic generator failure") {
		t.Fatalf("got error %v, want generator failure", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}

func TestGenerateManifestHonorsTimeoutAndCleansUp(t *testing.T) {
	requireManifestGenerationTestSupport(t)
	fake := newFakeManifestLake(t, syntheticManifest(false), syntheticHashReport(testManifestHash))
	script := `#!/bin/sh
set -eu
exec sleep 5
`
	if err := os.WriteFile(fake.generator, []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	opts := fake.options()
	opts.Timeout = 30 * time.Millisecond
	session, err := GenerateManifest(context.Background(), opts)
	if session != nil {
		t.Fatal("generation returned a session after timeout")
	}
	if err == nil || !strings.Contains(err.Error(), "deadline exceeded") {
		t.Fatalf("got error %v, want deadline exceeded", err)
	}
	assertNoManifestTempdirs(t, fake.tempParent)
}
