//go:build linux

package leanbridge

// These tests exercise failure handling through the public VerifySpec API. The
// fake Lean programs only fail or create an invalid artifact; none emits a
// proof, an axiom report, or a synthetic verification result.

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"syscall"
	"testing"

	"github.com/DustinEwan/GoTT/examples/micropi/restartcap"
)

// restartCapF1ObserveProductionBackend installs an observer which delegates to
// the real backend, rather than replacing it with a synthetic result. VerifySpec
// and all tests in this file are sequential; the cleanup restores the hook.
func restartCapF1ObserveProductionBackend(t *testing.T) *int {
	t.Helper()
	previous := verifySpecBackend
	calls := 0
	verifySpecBackend = specVerificationBackendFunc(func(ctx context.Context, request specVerificationRequest) (VerificationResult, error) {
		calls++
		return (leanSpecVerificationBackend{}).Verify(ctx, request)
	})
	t.Cleanup(func() { verifySpecBackend = previous })
	return &calls
}

func restartCapF1RequireUnsupported(t *testing.T, result VerificationResult, err error, stages ...string) {
	t.Helper()
	if result != Unsupported {
		t.Fatalf("VerifySpec result = %q, want Unsupported", result)
	}
	if err == nil || !errors.Is(err, ErrUnsupported) {
		t.Fatalf("VerifySpec error = %v, want an error wrapping ErrUnsupported", err)
	}
	for _, stage := range stages {
		if !strings.Contains(err.Error(), stage) {
			t.Fatalf("VerifySpec error = %v, want stage %q", err, stage)
		}
	}
}

func restartCapF1ShellQuote(value string) string {
	return "'" + strings.ReplaceAll(value, "'", "'\\''") + "'"
}

// restartCapF1PrepareToolEnvironment leaves go available for source resolution
// but deliberately provides no Lean executable. Git, Lake, and microPi traps
// make an attempted legacy fallback visible without allowing it to succeed.
func restartCapF1PrepareToolEnvironment(t *testing.T) (string, []string) {
	t.Helper()
	root := t.TempDir()
	bin := filepath.Join(root, "bin")
	if err := os.Mkdir(bin, 0o700); err != nil {
		t.Fatal(err)
	}
	goPath, err := exec.LookPath("go")
	if err != nil {
		t.Fatalf("locate go before changing PATH: %v", err)
	}
	goPath, err = filepath.Abs(goPath)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.Symlink(goPath, filepath.Join(bin, "go")); err != nil {
		t.Fatal(err)
	}

	home := filepath.Join(root, "elan-home")
	if err := os.Mkdir(home, 0o700); err != nil {
		t.Fatal(err)
	}
	decoyMicroPi := filepath.Join(root, "decoy-microPi")
	if err := os.Mkdir(decoyMicroPi, 0o700); err != nil {
		t.Fatal(err)
	}

	markers := make([]string, 0, 3)
	for _, tool := range []string{"git", "lake", "microPi"} {
		marker := filepath.Join(root, tool+".invoked")
		script := "#!/bin/sh\n" +
			"printf '%s\\n' " + restartCapF1ShellQuote(tool) + " >> " + restartCapF1ShellQuote(marker) + "\n" +
			"exit 97\n"
		if err := os.WriteFile(filepath.Join(bin, tool), []byte(script), 0o700); err != nil {
			t.Fatal(err)
		}
		markers = append(markers, marker)
	}

	t.Setenv("PATH", bin)
	t.Setenv("ELAN_HOME", home)
	t.Setenv("GOTT_MICROPI_DIR", decoyMicroPi)
	return bin, markers
}

// restartCapF1WriteFailingLean creates an executable identity accepted by the
// production locked-tool path. If compileBody is nonempty, the compile branch
// is installed; otherwise every non-version invocation exits unsuccessfully.
func restartCapF1WriteFailingLean(t *testing.T, bin, version, marker, compileBody string) {
	t.Helper()
	script := "#!/bin/sh\n" +
		"printf '%s\\n' version >> " + restartCapF1ShellQuote(marker) + "\n" +
		"if [ \"$#\" -eq 1 ] && [ \"$1\" = \"--version\" ]; then\n" +
		"  printf '%s\\n' " + restartCapF1ShellQuote(version) + "\n" +
		"  exit 0\n" +
		"fi\n"
	if compileBody != "" {
		script += "if [ \"$1\" = \"--stdin\" ] && [ \"$2\" = \"-R\" ]; then\n" +
			"  /bin/cat >/dev/null\n" +
			"  printf '%s\\n' compile >> " + restartCapF1ShellQuote(marker) + "\n" +
			"  output=\n" +
			"  while [ \"$#\" -gt 0 ]; do\n" +
			"    if [ \"$1\" = \"-o\" ]; then output=$2; shift 2; else shift; fi\n" +
			"  done\n" +
			"  [ -n \"$output\" ] || exit 90\n" +
			"  case \"$output\" in /proc/self/fd/4/*.olean) ;; *) exit 91;; esac\n" +
			compileBody + "\n" +
			"  exit 0\n" +
			"fi\n"
	}
	script += "exit 94\n"
	if err := os.WriteFile(filepath.Join(bin, "lean"), []byte(script), 0o700); err != nil {
		t.Fatal(err)
	}
}

func restartCapF1RequireNoFallback(t *testing.T, markers []string) {
	t.Helper()
	for _, marker := range markers {
		if _, err := os.Stat(marker); !errors.Is(err, os.ErrNotExist) {
			if err == nil {
				t.Fatalf("legacy fallback executable was invoked; marker = %s", marker)
			}
			t.Fatalf("inspect fallback marker %s: %v", marker, err)
		}
	}
}

func restartCapF1RequireLeanInvocation(t *testing.T, marker, stage string) {
	t.Helper()
	contents, err := os.ReadFile(marker)
	if err != nil {
		t.Fatalf("read fake Lean invocation marker: %v", err)
	}
	if !strings.Contains(string(contents), stage) {
		t.Fatalf("fake Lean marker = %q, want %q", contents, stage)
	}
}

func TestRestartCapF1PublicMissingLean(t *testing.T) {
	backendCalls := restartCapF1ObserveProductionBackend(t)
	_, fallbackMarkers := restartCapF1PrepareToolEnvironment(t)
	if _, err := exec.LookPath("lean"); err == nil {
		t.Fatal("test PATH unexpectedly contains lean; missing-tool case would be vacuous")
	}

	result, err := VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
	restartCapF1RequireUnsupported(t, result, err,
		"backend verification",
		"RestartCap GoTT backend",
		"RestartCap pinned Lean entrypoint backend",
		"construct pinned Lean tools",
		"resolve and hash pinned Lean executable",
		"executable \"lean\" was not found",
	)
	if *backendCalls != 1 {
		t.Fatalf("production backend calls = %d, want 1", *backendCalls)
	}
	restartCapF1RequireNoFallback(t, fallbackMarkers)
}

func TestRestartCapF1PublicBackendToolFailure(t *testing.T) {
	backendCalls := restartCapF1ObserveProductionBackend(t)
	bin, fallbackMarkers := restartCapF1PrepareToolEnvironment(t)
	marker := filepath.Join(t.TempDir(), "lean-version-invoked")
	restartCapF1WriteFailingLean(t, bin,
		"Lean (version 0.0.0, x86_64-unknown-linux-gnu)", marker, "")

	result, err := VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
	restartCapF1RequireUnsupported(t, result, err,
		"backend verification",
		"RestartCap GoTT backend",
		"RestartCap pinned Lean entrypoint backend",
		"run pinned Lean entrypoint audit",
		"pinned Lean version probe did not report exactly",
	)
	if *backendCalls != 1 {
		t.Fatalf("production backend calls = %d, want 1", *backendCalls)
	}
	restartCapF1RequireLeanInvocation(t, marker, "version")
	restartCapF1RequireNoFallback(t, fallbackMarkers)
}

func TestRestartCapF1PublicBackendIOFailure(t *testing.T) {
	backendCalls := restartCapF1ObserveProductionBackend(t)
	bin, fallbackMarkers := restartCapF1PrepareToolEnvironment(t)
	marker := filepath.Join(t.TempDir(), "lean-compile-invoked")
	// A symlink at the compiled-artifact pathname makes the production no-follow
	// open fail with ELOOP. The fixture never creates a compiled proof or audit
	// report, so this is an IO failure test, not a synthetic proof success.
	restartCapF1WriteFailingLean(t, bin,
		"Lean (version 4.37.0, x86_64-unknown-linux-gnu)", marker,
		"  /bin/ln -s restartcap-f1-must-not-follow \"$output\" || exit 92")

	result, err := VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)
	restartCapF1RequireUnsupported(t, result, err,
		"backend verification",
		"RestartCap GoTT backend",
		"RestartCap pinned Lean entrypoint backend",
		"run pinned Lean entrypoint audit",
		"open compiled Lean artifact without following links",
	)
	if !errors.Is(err, syscall.ELOOP) {
		t.Fatalf("VerifySpec error = %v, want ELOOP from the no-follow artifact open", err)
	}
	if *backendCalls != 1 {
		t.Fatalf("production backend calls = %d, want 1", *backendCalls)
	}
	restartCapF1RequireLeanInvocation(t, marker, "compile")
	restartCapF1RequireNoFallback(t, fallbackMarkers)
}

func TestRestartCapF1PublicUnsupportedSemantics(t *testing.T) {
	backendCalls := restartCapF1ObserveProductionBackend(t)
	_, fallbackMarkers := restartCapF1PrepareToolEnvironment(t)

	result, err := VerifySpec(t, restartcap.RestartCapReached, "GOTT-UNSUPPORTED-SEMANTICS")
	restartCapF1RequireUnsupported(t, result, err, "does not recognize spec ID")
	if *backendCalls != 0 {
		t.Fatalf("production backend calls = %d, want 0 for an unknown specification", *backendCalls)
	}
	restartCapF1RequireNoFallback(t, fallbackMarkers)

	result, err = VerifySpec(t, 42, GOTTRestartCapReachedSpecID)
	restartCapF1RequireUnsupported(t, result, err, "fixed RestartCap binding resolve function")
	if !errors.Is(err, ErrFunctionResolution) {
		t.Fatalf("VerifySpec error = %v, want ErrFunctionResolution", err)
	}
	if *backendCalls != 0 {
		t.Fatalf("production backend calls = %d, want 0 for an unsupported implementation", *backendCalls)
	}
	restartCapF1RequireNoFallback(t, fallbackMarkers)
}
