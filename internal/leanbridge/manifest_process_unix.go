//go:build aix || darwin || dragonfly || freebsd || linux || netbsd || openbsd || solaris

package leanbridge

import (
	"errors"
	"fmt"
	"os/exec"
	"syscall"
)

// Process creation alone is not sufficient for manifest generation: every
// executable must also support Linux identity-bound handle execution. Keep
// this support bit aligned with that requirement so non-Linux Unix platforms
// fail before Start as well as on Windows and other unsupported platforms.
const manifestProcessSupported = manifestHandleExecutionSupported

func configureManifestCommand(cmd *exec.Cmd) {
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.Cancel = func() error { return manifestKillProcessGroup(cmd) }
}

func manifestKillProcessGroup(cmd *exec.Cmd) error {
	if cmd == nil || cmd.Process == nil {
		return nil
	}
	// The child is a process-group leader because Setpgid was set before Start.
	// Killing the negative PID reaches its descendants, not just the parent.
	err := syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL)
	if err == nil || errors.Is(err, syscall.ESRCH) {
		return nil
	}
	return fmt.Errorf("kill manifest command process group %d: %w", cmd.Process.Pid, err)
}
