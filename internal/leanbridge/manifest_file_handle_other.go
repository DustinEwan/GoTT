//go:build !linux

package leanbridge

import (
	"fmt"
	"os"
)

// There is no safe, portable identity-bound exec handle implementation on
// non-Linux platforms. The caller rejects identity-bound commands before this
// function can be used; never substitute a pathname exec fallback.
func openManifestExecutableForExecution(string) (*os.File, error) {
	return nil, fmt.Errorf("identity-bound executable handles are supported only on Linux")
}
