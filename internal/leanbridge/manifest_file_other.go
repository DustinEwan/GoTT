//go:build !aix && !darwin && !dragonfly && !freebsd && !linux && !netbsd && !openbsd && !solaris

package leanbridge

import (
	"fmt"
	"os"
)

const manifestFileNoFollowSupported = false

// There is no portable no-follow open plus handle Stat/read operation on these
// platforms. Fail closed rather than retaining a symlink check-use race.
func openManifestFileNoFollow(string) (*os.File, error) {
	return nil, fmt.Errorf("no-follow manifest file opens are unsupported on this platform")
}

func openManifestFileWriteProbeNoFollow(string) (*os.File, error) {
	return nil, fmt.Errorf("nonblocking no-follow manifest write probes are unsupported on this platform")
}

func manifestWriteProtectedError(error) bool { return false }
