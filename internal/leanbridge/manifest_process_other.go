//go:build !aix && !darwin && !dragonfly && !freebsd && !linux && !netbsd && !openbsd && !solaris

package leanbridge

import "os/exec"

// manifestProcessSupported is false on Windows and other platforms without
// the Unix process-group implementation. The standalone runner and
// runManifestCommandWithIdentity reject these platforms before starting any process; there
// is deliberately no direct-process cancellation fallback.
const manifestProcessSupported = false

// These hooks are unreachable on unsupported platforms because command
// execution is rejected first. Keeping them here preserves a small, portable
// compile surface without retaining unsafe process fallback behavior.
func configureManifestCommand(*exec.Cmd) {}

func manifestKillProcessGroup(*exec.Cmd) error { return nil }
