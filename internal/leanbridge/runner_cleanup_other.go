//go:build !linux

package leanbridge

import (
	"fmt"
	"os"
)

// Non-Linux runner execution is rejected before a workspace is created. Keep a
// fail-closed cleanup stub for direct callers and tests: without the Linux
// directory-fd implementation there is no safe recursive pathname fallback.
func cleanupPinnedLeanWorkspace(string, *os.File) error {
	return fmt.Errorf("safe workspace cleanup is unavailable on this platform; refusing recursive pathname removal")
}
