//go:build linux

package leanbridge

import (
	"bytes"
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
	"time"
)

const restartCapRunnerTestVersion = "Lean (version 4.37.0, x86_64-unknown-linux-gnu)\n"

type restartCapRunnerTestFixture struct {
	operations     restartCapEntrypointRunnerOperations
	leanPath       string
	compileCapture string
	auditCapture   string
	env            []string
}

func restartCapRunnerTestSession(t *testing.T) (*restartCapEntrypointBinding, *restartCapManifestSession) {
	t.Helper()
	binding := restartCapManifestTestBinding(t)
	session := restartCapManifestSessionForTest(t, binding, t.TempDir(), restartCapManifestOperationsForGeneration())
	return binding, session
}

func restartCapRunnerTestReport(axioms map[string][]string) string {
	var out strings.Builder
	for _, name := range restartCapEntrypointClosure {
		list := axioms[name]
		if len(list) == 0 {
			fmt.Fprintf(&out, "'%s' does not depend on any axioms\n", name)
			continue
		}
		fmt.Fprintf(&out, "'%s' depends on axioms: [%s]\n", name, strings.Join(list, ", "))
	}
	return out.String()
}

// restartCapRunnerTestFixture creates a real executable identity and a fake
// Lean CLI. The CLI is used only for mechanics tests; its input is always the
// authenticated RestartCap implementation/specification, never a synthetic
// True proof. The real tagged test uses the actual Lean executable instead.
func restartCapRunnerTestFixtureForTest(t *testing.T, report, version string) *restartCapRunnerTestFixture {
	t.Helper()
	dir := t.TempDir()
	home := filepath.Join(dir, "elan-home")
	if err := os.Mkdir(home, 0o700); err != nil {
		t.Fatal(err)
	}
	leanPath := filepath.Join(dir, "lean")
	compileCapture := filepath.Join(dir, "compile.input")
	auditCapture := filepath.Join(dir, "audit.input")
	script := `#!/bin/sh
if [ "$#" -eq 1 ] && [ "$1" = "--version" ]; then
  printf '%s' "$FAKE_VERSION"
  exit 0
fi
if [ "$1" = "--stdin" ] && [ "$2" = "-R" ]; then
  cat > "$FAKE_COMPILE_CAPTURE"
  output=
  while [ "$#" -gt 0 ]; do
    if [ "$1" = "-o" ]; then output=$2; shift 2; else shift; fi
  done
  [ -n "$output" ] || exit 90
  case "$output" in /proc/self/fd/4/*.olean) ;; *) exit 91;; esac
  ( set -C; printf '%s\n' 'synthetic compiled artifact' > "$output" ) || exit 92
  exit 0
fi
if [ "$#" -eq 1 ] && [ "$1" = "--stdin" ]; then
  cat > "$FAKE_AUDIT_CAPTURE"
  printf '%s' "$FAKE_REPORT"
  exit 0
fi
exit 94
`
	if err := os.WriteFile(leanPath, []byte(script), 0o700); err != nil {
		t.Fatal(err)
	}
	if version == "" {
		version = restartCapRunnerTestVersion
	}
	env := []string{
		"PATH=" + dir + ":/usr/bin:/bin",
		"ELAN_HOME=" + home,
		"ELAN_TOOLCHAIN= caller-toolchain-must-be-replaced",
		"GOTT_MICROPI_DIR=/must/not/be/consulted",
		"FAKE_VERSION=" + version,
		"FAKE_REPORT=" + report,
		"FAKE_COMPILE_CAPTURE=" + compileCapture,
		"FAKE_AUDIT_CAPTURE=" + auditCapture,
	}
	operations := restartCapEntrypointRunnerOperationsForProduction()
	operations.environ = func() []string { return append([]string(nil), env...) }
	return &restartCapRunnerTestFixture{
		operations: operations, leanPath: leanPath, compileCapture: compileCapture,
		auditCapture: auditCapture, env: env,
	}
}

func restartCapRunnerTestWithoutLastReport(report string) string {
	lines := strings.Split(strings.TrimSuffix(report, "\n"), "\n")
	if len(lines) < 2 {
		return report
	}
	return strings.Join(lines[:len(lines)-1], "\n") + "\n"
}

func restartCapRunnerTestInjectedRun(report string) func(context.Context, *manifestLockedTools, string, []byte, []string, time.Duration) (pinnedLeanResult, error) {
	return func(context.Context, *manifestLockedTools, string, []byte, []string, time.Duration) (pinnedLeanResult, error) {
		return pinnedLeanResult{Stdout: []byte(report)}, nil
	}
}

func requireRestartCapRunnerFailure(t *testing.T, err error, want string, causes ...error) {
	t.Helper()
	if err == nil {
		t.Fatal("backend error = nil, want failure")
	}
	if !errors.Is(err, ErrUnsupported) {
		t.Fatalf("backend error = %v, want ErrUnsupported", err)
	}
	if want != "" && !strings.Contains(err.Error(), want) {
		t.Fatalf("backend error = %q, want substring %q", err, want)
	}
	for _, cause := range causes {
		if !errors.Is(err, cause) {
			t.Fatalf("backend error = %v, want cause %v", err, cause)
		}
	}
}

func TestRestartCapEntrypointBackendRunnerExactBytesAndClosure(t *testing.T) {
	binding, session := restartCapRunnerTestSession(t)
	fixture := restartCapRunnerTestFixtureForTest(t, restartCapRunnerTestReport(nil), "")
	var lockedEnv []string
	originalRun := fixture.operations.run
	fixture.operations.run = func(ctx context.Context, tools *manifestLockedTools, parent string, source []byte, closure []string, timeout time.Duration) (pinnedLeanResult, error) {
		lockedEnv = append([]string(nil), tools.env...)
		return originalRun(ctx, tools, parent, source, closure, timeout)
	}
	evidence, err := runRestartCapEntrypointBackendWithOperations(context.Background(), binding, session, fixture.operations)
	if err != nil {
		t.Fatalf("authenticated entrypoint backend: %v", err)
	}
	implementation, err := os.ReadFile(filepath.Join(session.dir, restartCapManifestImplFilename))
	if err != nil {
		t.Fatal(err)
	}
	specification, err := os.ReadFile(filepath.Join(session.dir, restartCapManifestSpecFilename))
	if err != nil {
		t.Fatal(err)
	}
	wantCombined := append([]byte(nil), implementation...)
	if len(wantCombined) == 0 || wantCombined[len(wantCombined)-1] != '\n' {
		wantCombined = append(wantCombined, '\n')
	}
	wantCombined = append(wantCombined, specification...)
	gotCombined, err := os.ReadFile(fixture.compileCapture)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(gotCombined, wantCombined) {
		t.Fatalf("compiled bytes differ\n got: %q\nwant: %q", gotCombined, wantCombined)
	}
	if bytes.Contains(gotCombined, []byte("package restartcap")) || bytes.Contains(gotCombined, []byte("Source.go")) {
		t.Fatalf("Go source or an extra declaration entered Lean input: %q", gotCombined)
	}
	gotAudit, err := os.ReadFile(fixture.auditCapture)
	if err != nil {
		t.Fatal(err)
	}
	wantAudit := leanAuditModule(pinnedLeanCompiledModule, restartCapEntrypointClosure)
	if !bytes.Equal(gotAudit, wantAudit) {
		t.Fatalf("audit commands differ\n got: %q\nwant: %q", gotAudit, wantAudit)
	}
	wantClosure := []string{restartCapImplementationDecl, restartCapSpecificationDecl, restartCapSpecificationMatchesDeclaration}
	if !reflect.DeepEqual(evidence.Closure, wantClosure) {
		t.Fatalf("evidence closure = %#v, want %#v", evidence.Closure, wantClosure)
	}
	if len(evidence.Axioms) != 3 {
		t.Fatalf("evidence audited %d declarations, want 3: %#v", len(evidence.Axioms), evidence.Axioms)
	}
	if evidence.TCB.Runner != restartCapManifestRunnerTCB || strings.Contains(evidence.TCB.Runner, "not invoked") {
		t.Fatalf("runner TCB = %q", evidence.TCB.Runner)
	}
	if evidence.TCB.LeanToolchain != PinnedLeanToolchain || evidence.TCB.LeanExecutable != fixture.leanPath {
		t.Fatalf("tool evidence = %+v", evidence.TCB)
	}
	leanBytes, err := os.ReadFile(fixture.leanPath)
	if err != nil {
		t.Fatal(err)
	}
	if evidence.TCB.LeanExecutableSHA256 != restartCapHashHex(sha256.Sum256(leanBytes)) {
		t.Fatalf("lean executable hash evidence does not match resolved file")
	}
	toolchainCount := 0
	homeCount := 0
	for _, entry := range lockedEnv {
		if strings.HasPrefix(entry, "GOTT_MICROPI_DIR=") {
			t.Fatalf("microPi metadata entered locked environment: %q", entry)
		}
		if strings.HasPrefix(entry, "ELAN_TOOLCHAIN=") {
			toolchainCount++
			if entry != "ELAN_TOOLCHAIN="+PinnedLeanToolchain {
				t.Fatalf("unpinned toolchain entered locked environment: %q", entry)
			}
		}
		if strings.HasPrefix(entry, "ELAN_HOME=") {
			homeCount++
		}
	}
	if toolchainCount != 1 || homeCount != 1 {
		t.Fatalf("locked environment toolchain/home counts = %d/%d, want 1/1", toolchainCount, homeCount)
	}
}

func TestRestartCapEntrypointBackendRunnerRejectsPostGenerationTamper(t *testing.T) {
	for _, name := range []string{
		restartCapManifestSourceFilename,
		restartCapManifestSpecFilename,
		restartCapManifestImplFilename,
		restartCapManifestFilename,
	} {
		t.Run(name, func(t *testing.T) {
			binding, session := restartCapRunnerTestSession(t)
			fixture := restartCapRunnerTestFixtureForTest(t, restartCapRunnerTestReport(nil), "")
			runCalled := false
			fixture.operations.run = func(context.Context, *manifestLockedTools, string, []byte, []string, time.Duration) (pinnedLeanResult, error) {
				runCalled = true
				return pinnedLeanResult{}, nil
			}
			path := filepath.Join(session.dir, name)
			if err := os.WriteFile(path, []byte("post-generation tamper\n"), 0o600); err != nil {
				t.Fatal(err)
			}
			_, err := runRestartCapEntrypointBackendWithOperations(context.Background(), binding, session, fixture.operations)
			requireRestartCapRunnerFailure(t, err, "")
			if runCalled {
				t.Fatal("runner executed after post-generation artifact tamper")
			}
		})
	}
}

func TestRestartCapEntrypointBackendRunnerToolFailures(t *testing.T) {
	t.Run("missing tool", func(t *testing.T) {
		binding, session := restartCapRunnerTestSession(t)
		fixture := restartCapRunnerTestFixtureForTest(t, restartCapRunnerTestReport(nil), "")
		sentinel := errors.New("injected missing Lean tool")
		fixture.operations.resolveExecutable = func(string, []string) (string, manifestExecutableIdentity, error) {
			return "", manifestExecutableIdentity{}, sentinel
		}
		_, err := runRestartCapEntrypointBackendWithOperations(context.Background(), binding, session, fixture.operations)
		requireRestartCapRunnerFailure(t, err, "resolve and hash", sentinel)
	})
	t.Run("wrong version", func(t *testing.T) {
		binding, session := restartCapRunnerTestSession(t)
		fixture := restartCapRunnerTestFixtureForTest(t, restartCapRunnerTestReport(nil), "Lean (version 4.37.1, x86_64-unknown-linux-gnu)\n")
		_, err := runRestartCapEntrypointBackendWithOperations(context.Background(), binding, session, fixture.operations)
		requireRestartCapRunnerFailure(t, err, "version probe")
	})
	t.Run("replaced executable identity", func(t *testing.T) {
		binding, session := restartCapRunnerTestSession(t)
		fixture := restartCapRunnerTestFixtureForTest(t, restartCapRunnerTestReport(nil), "")
		originalRun := fixture.operations.run
		fixture.operations.run = func(ctx context.Context, tools *manifestLockedTools, parent string, source []byte, closure []string, timeout time.Duration) (pinnedLeanResult, error) {
			if err := os.WriteFile(tools.lean, []byte("#!/bin/sh\nexit 0\n"), 0o700); err != nil {
				return pinnedLeanResult{}, err
			}
			return originalRun(ctx, tools, parent, source, closure, timeout)
		}
		_, err := runRestartCapEntrypointBackendWithOperations(context.Background(), binding, session, fixture.operations)
		requireRestartCapRunnerFailure(t, err, "content hash changed")
	})
}

func TestRestartCapEntrypointBackendRunnerAuditFailures(t *testing.T) {
	tests := []struct {
		name   string
		report string
		want   string
	}{
		{name: "missing axiom report", report: restartCapRunnerTestWithoutLastReport(restartCapRunnerTestReport(nil)), want: "closure"},
		{name: "sorryAx", report: restartCapRunnerTestReport(map[string][]string{restartCapSpecificationMatchesDeclaration: {"sorryAx"}}), want: "sorryAx"},
		{name: "unexpected axiom", report: restartCapRunnerTestReport(map[string][]string{restartCapSpecificationMatchesDeclaration: {"unexpectedAx"}}), want: "not in the permitted closure"},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			binding, session := restartCapRunnerTestSession(t)
			fixture := restartCapRunnerTestFixtureForTest(t, test.report, "")
			fixture.operations.run = restartCapRunnerTestInjectedRun(test.report)
			_, err := runRestartCapEntrypointBackendWithOperations(context.Background(), binding, session, fixture.operations)
			requireRestartCapRunnerFailure(t, err, test.want)
		})
	}
}

func TestRestartCapEntrypointBackendRunnerAllowsStandardAxioms(t *testing.T) {
	binding, session := restartCapRunnerTestSession(t)
	report := restartCapRunnerTestReport(map[string][]string{
		restartCapSpecificationMatchesDeclaration: {"propext", "Classical.choice", "Quot.sound"},
	})
	fixture := restartCapRunnerTestFixtureForTest(t, report, "")
	fixture.operations.run = restartCapRunnerTestInjectedRun(report)
	evidence, err := runRestartCapEntrypointBackendWithOperations(context.Background(), binding, session, fixture.operations)
	if err != nil {
		t.Fatalf("standard axioms were rejected: %v", err)
	}
	if !reflect.DeepEqual(evidence.TCB.StandardAxioms, restartCapStandardAxiomAllowlist) ||
		!reflect.DeepEqual(evidence.TCB.ObservedStandardAxioms, restartCapStandardAxiomAllowlist) {
		t.Fatalf("standard axiom evidence = %+v", evidence.TCB)
	}
	if got := evidence.Axioms[restartCapSpecificationMatchesDeclaration]; !reflect.DeepEqual(got, restartCapStandardAxiomAllowlist) {
		t.Fatalf("theorem axioms = %#v", got)
	}
}

func TestRestartCapEntrypointBackendRunnerIOAndRunnerFailures(t *testing.T) {
	t.Run("artifact IO", func(t *testing.T) {
		binding, session := restartCapRunnerTestSession(t)
		fixture := restartCapRunnerTestFixtureForTest(t, restartCapRunnerTestReport(nil), "")
		sentinel := errors.New("injected artifact read failure")
		fixture.operations.readFile = func(path string) ([]byte, error) {
			if filepath.Base(path) == restartCapManifestImplFilename {
				return nil, sentinel
			}
			return readManifestRegularFile(path)
		}
		_, err := runRestartCapEntrypointBackendWithOperations(context.Background(), binding, session, fixture.operations)
		requireRestartCapRunnerFailure(t, err, "Implementation.lean", sentinel)
	})
	t.Run("runner", func(t *testing.T) {
		binding, session := restartCapRunnerTestSession(t)
		fixture := restartCapRunnerTestFixtureForTest(t, restartCapRunnerTestReport(nil), "")
		sentinel := errors.New("injected runner failure")
		fixture.operations.run = func(context.Context, *manifestLockedTools, string, []byte, []string, time.Duration) (pinnedLeanResult, error) {
			return pinnedLeanResult{}, sentinel
		}
		_, err := runRestartCapEntrypointBackendWithOperations(context.Background(), binding, session, fixture.operations)
		requireRestartCapRunnerFailure(t, err, "run pinned Lean", sentinel)
	})
}

func TestRestartCapEntrypointBackendRunnerStrictManifest(t *testing.T) {
	for _, test := range []struct {
		name   string
		mutate func([]byte) []byte
		want   string
	}{
		{name: "unknown field", mutate: func(data []byte) []byte {
			return bytes.Replace(data, []byte("{\"schema\":"), []byte("{\"unknown\":true,\"schema\":"), 1)
		}, want: "unknown field"},
		{name: "trailing data", mutate: func(data []byte) []byte {
			return append(append([]byte(nil), data...), []byte("{}")...)
		}, want: "trailing JSON data"},
	} {
		t.Run(test.name, func(t *testing.T) {
			binding, session := restartCapRunnerTestSession(t)
			fixture := restartCapRunnerTestFixtureForTest(t, restartCapRunnerTestReport(nil), "")
			session.mu.Lock()
			session.data = test.mutate(session.data)
			session.mu.Unlock()
			_, err := runRestartCapEntrypointBackendWithOperations(context.Background(), binding, session, fixture.operations)
			requireRestartCapRunnerFailure(t, err, test.want)
		})
	}
}
