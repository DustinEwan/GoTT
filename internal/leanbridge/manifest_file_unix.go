//go:build aix || darwin || dragonfly || freebsd || linux || netbsd || openbsd || solaris

package leanbridge

import (
	"errors"
	"fmt"
	"io/fs"
	"os"
	"syscall"
)

const manifestFileNoFollowSupported = true

// openManifestFileNoFollow opens the final path component without following a
// symbolic link. The returned handle is subsequently used for both Stat and
// Read, eliminating the Lstat/ReadFile check-use window.
func openManifestFileNoFollow(path string) (*os.File, error) {
	fd, err := syscall.Open(path, syscall.O_RDONLY|syscall.O_NONBLOCK|syscall.O_NOFOLLOW|syscall.O_CLOEXEC, 0)
	if err != nil {
		return nil, err
	}
	file := os.NewFile(uintptr(fd), path)
	if file == nil {
		_ = syscall.Close(fd)
		return nil, fmt.Errorf("construct manifest file handle for %s", path)
	}
	return file, nil
}

// openManifestFileWriteProbeNoFollow opens a regular-file write-protection
// probe without following a final symlink or blocking on a FIFO. O_NONBLOCK is
// essential for FIFOs, and O_NOFOLLOW prevents a replacement symlink from
// redirecting the probe to another file. The handle is used for Stat as well as
// the open result, so the probe never modifies file content.
func openManifestFileWriteProbeNoFollow(path string) (*os.File, error) {
	fd, err := syscall.Open(path, syscall.O_WRONLY|syscall.O_NONBLOCK|syscall.O_NOFOLLOW|syscall.O_CLOEXEC, 0)
	if err != nil {
		return nil, err
	}
	file := os.NewFile(uintptr(fd), path)
	if file == nil {
		_ = syscall.Close(fd)
		return nil, fmt.Errorf("construct manifest write-probe handle for %s", path)
	}
	return file, nil
}

func manifestWriteProtectedError(err error) bool {
	return errors.Is(err, fs.ErrPermission) || errors.Is(err, syscall.EROFS)
}
