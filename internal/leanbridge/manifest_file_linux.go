//go:build linux

package leanbridge

import (
	"fmt"
	"os"
	"syscall"
)

// openManifestExecutableForExecution opens an executable without following a
// final symlink and without O_CLOEXEC. The descriptor is inherited as child fd
// 3 through exec.Cmd.ExtraFiles; /proc/self/fd/3 then binds execve to this exact
// open file description even if the pathname is replaced before Start.
func openManifestExecutableForExecution(path string) (*os.File, error) {
	fd, err := syscall.Open(path, syscall.O_RDONLY|syscall.O_NONBLOCK|syscall.O_NOFOLLOW, 0)
	if err != nil {
		return nil, err
	}
	file := os.NewFile(uintptr(fd), path)
	if file == nil {
		_ = syscall.Close(fd)
		return nil, fmt.Errorf("construct manifest executable handle for %s", path)
	}
	return file, nil
}
