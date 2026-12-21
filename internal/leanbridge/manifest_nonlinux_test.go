// Synthetic fixture — mechanics only; not production verification
//go:build !linux

package leanbridge

import (
	"context"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The non-Linux implementation has no identity-bound execution fallback, so
// synthetic tests that require generation must skip before asserting their
// Linux-specific success or post-selection behavior. This helper is exclusively
// for those synthetic tests. The explicitly selected real integration test uses
// requireRealManifestGenerationTestSupport and fails instead of skipping when
// its prerequisites are unavailable. The early-rejection test below
// intentionally remains active on every non-Linux platform.
func requireManifestGenerationTestSupport(t *testing.T) {
	t.Helper()
	if !manifestProcessSupported || !manifestHandleExecutionSupported {
		t.Skip("manifest generation requires Linux identity-bound process and handle support")
	}
}

func TestGenerateManifestFailsBeforeProcessOnNonLinux(t *testing.T) {
	if manifestHandleExecutionSupported || manifestProcessSupported {
		t.Fatal("non-Linux manifest execution support must be fail-closed")
	}
	for _, elanMode := range []string{"empty", "unset"} {
		for _, homeKind := range []string{"empty", "dev-null", "missing-fallback", "symlinked-fallback"} {
			t.Run(homeKind+"/"+elanMode, func(t *testing.T) {
				dir := t.TempDir()
				home := ""
				switch homeKind {
				case "empty":
				case "dev-null":
					home = os.DevNull
				case "missing-fallback":
					home = filepath.Join(dir, "home")
					if err := os.Mkdir(home, 0o700); err != nil {
						t.Fatal(err)
					}
				case "symlinked-fallback":
					target := filepath.Join(dir, "target-home")
					if err := os.MkdirAll(filepath.Join(target, ".elan"), 0o700); err != nil {
						t.Fatal(err)
					}
					link := filepath.Join(dir, "home-link")
					if err := os.Symlink(target, link); err != nil {
						t.Skipf("symlink fixture unavailable: %v", err)
					}
					home = link
				default:
					t.Fatalf("unknown HOME fixture %q", homeKind)
				}
				t.Setenv("HOME", home)
				t.Setenv("ELAN_HOME", "")
				if elanMode == "unset" {
					if err := os.Unsetenv("ELAN_HOME"); err != nil {
						t.Fatal(err)
					}
				}

				marker := filepath.Join(dir, "process-started")
				lake := filepath.Join(dir, "lake")
				script := "#!/bin/sh\nprintf started > \"" + marker + "\"\n"
				if err := os.WriteFile(lake, []byte(script), 0o755); err != nil {
					t.Fatal(err)
				}
				lookups := 0
				oldHook := manifestExecutableSelectionTestHook
				manifestExecutableSelectionTestHook = func(string) { lookups++ }
				t.Cleanup(func() { manifestExecutableSelectionTestHook = oldHook })

				session, err := GenerateManifest(context.Background(), ManifestOptions{MicroPiDir: dir, Lake: lake})
				if session != nil {
					_ = session.Close()
					t.Fatal("generation returned a session on an unsupported platform")
				}
				if err == nil || !strings.Contains(err.Error(), "Linux identity-bound") || !strings.Contains(err.Error(), "refusing all process execution") {
					t.Fatalf("got error %v, want non-Linux handle-support rejection", err)
				}
				if lookups != 0 {
					t.Fatalf("tool lookup occurred %d times before non-Linux rejection", lookups)
				}
				if _, statErr := os.Stat(marker); !os.IsNotExist(statErr) {
					t.Fatalf("a process started before non-Linux rejection: %v", statErr)
				}
			})
		}
	}
}
