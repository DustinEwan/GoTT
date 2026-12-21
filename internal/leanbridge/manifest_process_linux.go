//go:build linux

package leanbridge

import (
	"fmt"
	"os"
	"os/exec"
)

const (
	manifestHandleExecutionSupported = true
	// ExtraFiles entry zero is installed as descriptor 3 in the child.
	manifestHandleCommandPath = "/proc/self/fd/3"
)

// bindManifestCommandToHandle makes the inspected descriptor the executable
// for this command. The parent retains ownership of file and closes it after
// Wait; the child receives its own inherited descriptor through ExtraFiles.
func bindManifestCommandToHandle(cmd *exec.Cmd, file *os.File, extraFiles ...*os.File) error {
	if cmd == nil || file == nil {
		return fmt.Errorf("manifest handle command binding received a nil command or file")
	}
	for _, extra := range extraFiles {
		if extra == nil {
			return fmt.Errorf("manifest handle command binding received a nil additional file")
		}
	}
	cmd.Path = manifestHandleCommandPath
	cmd.ExtraFiles = append([]*os.File{file}, extraFiles...)
	return nil
}
