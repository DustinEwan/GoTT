//go:build linux

package leanbridge

import (
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
)

// cleanupPinnedLeanWorkspace removes the original workspace through directory
// handles. In particular, no recursive operation is ever given the workspace
// pathname: a renamed or recreated pathname therefore cannot redirect recursive
// deletion. The final directory removal is deliberately nonrecursive and is
// performed relative to a parent handle after a second identity check.
func cleanupPinnedLeanWorkspace(workspace string, handle *os.File) error {
	return cleanupPinnedLeanWorkspaceWithBarrier(workspace, handle, nil)
}

// cleanupPinnedLeanWorkspaceWithBarrier is the handle-relative implementation.
// The optional barrier is a deterministic test seam for replacing the pathname
// after the original directory handle has been opened.
func cleanupPinnedLeanWorkspaceWithBarrier(workspace string, handle *os.File, beforeEntries func()) (retErr error) {
	if handle == nil {
		return fmt.Errorf("no directory handle is available; refusing recursive workspace pathname removal")
	}
	if err := validatePinnedLeanWorkspaceIdentity(workspace, handle); err != nil {
		return fmt.Errorf("workspace identity is not stable before cleanup: %w", err)
	}

	// /proc/self/fd/<fd> denotes the directory referenced by handle even if its
	// pathname is renamed. os.Root then confines every recursive operation to
	// that original directory and uses no-follow directory-fd operations.
	handlePath := fmt.Sprintf("/proc/self/fd/%d", handle.Fd())
	root, err := os.OpenRoot(handlePath)
	if err != nil {
		return fmt.Errorf("open workspace cleanup root through handle: %w", err)
	}
	defer func() {
		if err := root.Close(); err != nil {
			retErr = errors.Join(retErr, fmt.Errorf("close workspace cleanup root: %w", err))
		}
	}()

	if beforeEntries != nil {
		beforeEntries()
	}
	if _, err := handle.Seek(0, io.SeekStart); err != nil {
		return fmt.Errorf("rewind workspace cleanup handle: %w", err)
	}
	names, err := handle.Readdirnames(-1)
	if err != nil {
		return fmt.Errorf("list workspace cleanup entries through handle: %w", err)
	}
	for _, name := range names {
		if name == "" || name == "." || name == ".." || strings.ContainsRune(name, os.PathSeparator) {
			return fmt.Errorf("workspace cleanup received invalid entry name %q", name)
		}
		if err := root.RemoveAll(name); err != nil {
			return fmt.Errorf("remove workspace entry %q through handle: %w", name, err)
		}
	}

	// A replacement must not be recursively removed. Recheck the pathname before
	// the only pathname-relative operation, which removes just the now-empty root
	// directory and cannot recursively consume a replacement's contents.
	if err := validatePinnedLeanWorkspaceIdentity(workspace, handle); err != nil {
		return fmt.Errorf("workspace identity changed during cleanup: %w", err)
	}
	parent, err := os.OpenRoot(handlePath + "/..")
	if err != nil {
		return fmt.Errorf("open workspace parent through handle: %w", err)
	}
	defer func() {
		if err := parent.Close(); err != nil {
			retErr = errors.Join(retErr, fmt.Errorf("close workspace parent handle: %w", err))
		}
	}()
	base := filepath.Base(workspace)
	pathInfo, err := parent.Lstat(base)
	if err != nil {
		return fmt.Errorf("inspect workspace immediately before final removal: %w", err)
	}
	handleInfo, err := handle.Stat()
	if err != nil {
		return fmt.Errorf("reinspect workspace handle before final removal: %w", err)
	}
	if !pathInfo.IsDir() || pathInfo.Mode()&os.ModeSymlink != 0 || !os.SameFile(pathInfo, handleInfo) {
		return fmt.Errorf("workspace pathname identity changed before final removal")
	}
	if err := parent.Remove(base); err != nil {
		return fmt.Errorf("remove empty workspace directory through parent handle: %w", err)
	}
	return nil
}
