//go:build !linux

package leanbridge

import (
	"fmt"
	"os"
	"os/exec"
)

const (
	manifestHandleExecutionSupported = false
	manifestHandleCommandPath        = ""
)

// Non-Linux platforms deliberately have no identity-bound pathname fallback.
// The standalone runner rejects these commands before starting a process.
func bindManifestCommandToHandle(*exec.Cmd, *os.File, ...*os.File) error {
	return fmt.Errorf("identity-bound manifest execution is unsupported on this platform")
}
