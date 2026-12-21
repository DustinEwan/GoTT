package leanbridge

import (
	"errors"
	"fmt"
	"io/fs"
	"os"
	"path/filepath"
	"strings"
)

// manifestSnapshotLock records the original modes of a pinned source snapshot
// and its relocated build outputs. A build lock temporarily permits writes only
// below Lake's ignored .lake output subtree; seal makes that subtree read-only
// before any generated code is executed. Additional locks cover relocated
// outputs and are restored before session cleanup removes their parent.
type manifestSnapshotLock struct {
	entries      []manifestSnapshotLockEntry
	roots        []string
	writableRoot string
	additional   []*manifestSnapshotLock
}

type manifestSnapshotLockEntry struct {
	path      string
	original  os.FileMode
	locked    os.FileMode
	directory bool
	writable  bool
}

// manifestSnapshotTestHook is called only after the first generated manifest.
// Tests use it to attempt a transient source modify/restore while the snapshot
// is locked. Production generation never installs a hook.
var manifestSnapshotTestHook func(*manifestSnapshotLock) error

// manifestSnapshotVerifyTestHook is a test-only replacement point after the
// initial Lstat and before a regular-file write probe. It deterministically
// exercises FIFO and symlink replacement races; production generation leaves
// it nil.
var manifestSnapshotVerifyTestHook func(string)

func lockManifestSnapshot(roots ...string) (*manifestSnapshotLock, error) {
	return lockManifestSnapshotWithWritable(roots, "")
}

// lockManifestSnapshotForBuild locks root before Lake runs, with writableRoot
// as the only writable subtree. The caller must create writableRoot before
// calling this function so Lake cannot need to create it through a locked parent.
func lockManifestSnapshotForBuild(root, writableRoot string) (*manifestSnapshotLock, error) {
	return lockManifestSnapshotWithWritable([]string{root}, writableRoot)
}

func lockManifestSnapshotWithWritable(roots []string, writableRoot string) (*manifestSnapshotLock, error) {
	if !manifestProcessSupported {
		return nil, fmt.Errorf("manifest snapshot locking is unsupported on this platform; refusing generation")
	}
	if len(roots) == 0 {
		return nil, fmt.Errorf("manifest snapshot locking requires at least one root")
	}
	lock := &manifestSnapshotLock{}
	for _, root := range roots {
		if !filepath.IsAbs(root) {
			return nil, fmt.Errorf("manifest snapshot root %q is not absolute", root)
		}
		root = filepath.Clean(root)
		lock.roots = append(lock.roots, root)
		if err := lock.collect(root); err != nil {
			return nil, err
		}
	}
	if writableRoot != "" {
		if !filepath.IsAbs(writableRoot) {
			return nil, fmt.Errorf("manifest writable build root %q is not absolute", writableRoot)
		}
		writableRoot = filepath.Clean(writableRoot)
		contained := false
		for _, root := range lock.roots {
			rel, err := filepath.Rel(root, writableRoot)
			if err == nil && rel != "." && rel != ".." && !strings.HasPrefix(rel, ".."+string(os.PathSeparator)) {
				contained = true
				break
			}
		}
		if !contained {
			return nil, fmt.Errorf("manifest writable build root %s is outside the locked snapshot", writableRoot)
		}
		lock.writableRoot = writableRoot
		for i := range lock.entries {
			entry := &lock.entries[i]
			if manifestPathWithin(writableRoot, entry.path) {
				entry.writable = true
				// Lake needs owner write/search permission in its generated
				// subtree. No write permission is granted outside it.
				entry.locked = entry.original | 0o200
			}
		}
	}
	// Children are changed before their parents. If any operation fails, all
	// original modes are restored before the error reaches the caller.
	for i := len(lock.entries) - 1; i >= 0; i-- {
		entry := lock.entries[i]
		if err := os.Chmod(entry.path, entry.locked); err != nil {
			restoreErr := lock.restore()
			return nil, errors.Join(fmt.Errorf("lock manifest snapshot path %s: %w", entry.path, err), restoreErr)
		}
	}
	if err := lock.verify(); err != nil {
		restoreErr := lock.restore()
		return nil, errors.Join(fmt.Errorf("verify manifest snapshot write protection: %w", err), restoreErr)
	}
	return lock, nil
}

func manifestPathWithin(root, path string) bool {
	rel, err := filepath.Rel(root, path)
	if err != nil {
		return false
	}
	return rel == "." || (rel != ".." && !strings.HasPrefix(rel, ".."+string(os.PathSeparator)))
}

func (l *manifestSnapshotLock) collect(root string) error {
	return filepath.WalkDir(root, func(path string, entry os.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		info, err := entry.Info()
		if err != nil {
			return err
		}
		mode := info.Mode()
		if mode&os.ModeSymlink != 0 {
			return fmt.Errorf("manifest snapshot path %s is a symbolic link; refusing to lock through it", path)
		}
		directory := mode.IsDir()
		if !directory && !mode.IsRegular() {
			return fmt.Errorf("manifest snapshot path %s is not a regular file or directory", path)
		}
		locked := mode &^ 0o222
		if mode.Perm()&0o400 == 0 || (directory && mode.Perm()&0o500 != 0o500) {
			return fmt.Errorf("manifest snapshot path %s lacks required owner read/search permissions", path)
		}
		l.entries = append(l.entries, manifestSnapshotLockEntry{
			path: path, original: mode, locked: locked, directory: directory,
		})
		return nil
	})
}

// seal closes the temporary Lake-output exception. It first verifies everything
// outside that exception, then records all files created by the build and makes
// the complete source tree read-only. New output files are included so later
// tree verification can detect additions or replacements.
func (l *manifestSnapshotLock) seal() error {
	if l == nil {
		return fmt.Errorf("manifest snapshot lock is nil")
	}
	if l.writableRoot == "" {
		return l.verify()
	}
	fail := func(err error) error {
		return errors.Join(err, l.restore())
	}
	if err := l.verify(); err != nil {
		return fail(fmt.Errorf("verify build-time snapshot write protection: %w", err))
	}
	root := l.writableRoot
	indices := make(map[string]int, len(l.entries))
	for i := range l.entries {
		indices[l.entries[i].path] = i
	}
	if err := filepath.WalkDir(root, func(path string, entry os.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		info, err := entry.Info()
		if err != nil {
			return err
		}
		mode := info.Mode()
		if mode&os.ModeSymlink != 0 {
			return fmt.Errorf("manifest build output %s is a symbolic link; refusing to seal it", path)
		}
		directory := mode.IsDir()
		if !directory && !mode.IsRegular() {
			return fmt.Errorf("manifest build output %s is not a regular file or directory", path)
		}
		if mode.Perm()&0o400 == 0 || (directory && mode.Perm()&0o500 != 0o500) {
			return fmt.Errorf("manifest build output %s lacks required owner read/search permissions", path)
		}
		if i, ok := indices[path]; ok {
			lockedEntry := &l.entries[i]
			if lockedEntry.directory != directory {
				return fmt.Errorf("manifest build output %s changed type during the build", path)
			}
			lockedEntry.locked = mode &^ 0o222
			lockedEntry.writable = false
			return nil
		}
		l.entries = append(l.entries, manifestSnapshotLockEntry{
			path: path, original: mode, locked: mode &^ 0o222, directory: directory,
		})
		indices[path] = len(l.entries) - 1
		return nil
	}); err != nil {
		return fail(fmt.Errorf("collect sealed Lake build outputs: %w", err))
	}
	for i := len(l.entries) - 1; i >= 0; i-- {
		entry := l.entries[i]
		if !manifestPathWithin(root, entry.path) {
			continue
		}
		if err := os.Chmod(entry.path, entry.locked); err != nil {
			return fail(fmt.Errorf("seal manifest build output path %s: %w", entry.path, err))
		}
	}
	l.writableRoot = ""
	if err := l.verify(); err != nil {
		return fail(fmt.Errorf("verify sealed manifest snapshot: %w", err))
	}
	return nil
}

// verify checks both the recorded modes and the operating system's actual
// write behavior. Directory probes are created and removed immediately; a
// successful probe is itself a write-protection failure. Regular files are
// opened write-only without being modified. Writable build entries are checked
// for their expected mode but intentionally not probed until seal.
func (l *manifestSnapshotLock) verify() error {
	if l == nil {
		return fmt.Errorf("manifest snapshot lock is nil")
	}
	for _, entry := range l.entries {
		info, err := os.Lstat(entry.path)
		if err != nil {
			return fmt.Errorf("stat locked manifest path %s: %w", entry.path, err)
		}
		if info.Mode()&os.ModeSymlink != 0 || info.IsDir() != entry.directory || (!entry.directory && !info.Mode().IsRegular()) {
			return fmt.Errorf("locked manifest path %s changed type", entry.path)
		}
		if info.Mode() != entry.locked {
			return fmt.Errorf("locked manifest path %s changed mode from %v to %v", entry.path, entry.locked, info.Mode())
		}
		if entry.writable {
			continue
		}
		if entry.directory {
			probe := filepath.Join(entry.path, ".gott-manifest-write-probe")
			file, err := os.OpenFile(probe, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0o600)
			if err == nil {
				closeErr := file.Close()
				removeErr := os.Remove(probe)
				return errors.Join(
					fmt.Errorf("manifest snapshot directory %s is writable (transient probe was removed)", entry.path),
					closeErr, removeErr,
				)
			}
			if errors.Is(err, fs.ErrExist) {
				return fmt.Errorf("manifest snapshot write probe %s already exists", probe)
			}
			if !manifestWriteProtectedError(err) {
				return fmt.Errorf("probe write protection in manifest snapshot directory %s: %w", entry.path, err)
			}
			continue
		}
		if manifestSnapshotVerifyTestHook != nil {
			manifestSnapshotVerifyTestHook(entry.path)
		}
		if err := verifyManifestSnapshotRegularFile(entry, info); err != nil {
			return err
		}
	}
	if err := l.verifyTree(); err != nil {
		return err
	}
	for _, additional := range l.additional {
		if err := additional.verify(); err != nil {
			return fmt.Errorf("verify additional locked manifest tree: %w", err)
		}
	}
	return nil
}

// verifyManifestSnapshotRegularFile probes write protection through one
// nonblocking, no-follow handle. A successful open is itself a protection
// failure, but the handle is first checked for the expected regular-file type,
// mode, and identity. If the open fails, a path recheck distinguishes ordinary
// permission denial from a FIFO/symlink/replacement race. No bytes are written.
func verifyManifestSnapshotRegularFile(entry manifestSnapshotLockEntry, initial os.FileInfo) error {
	file, err := openManifestFileWriteProbeNoFollow(entry.path)
	if err != nil {
		current, statErr := os.Lstat(entry.path)
		if statErr != nil {
			return errors.Join(
				fmt.Errorf("probe write protection in manifest snapshot file %s: %w", entry.path, err),
				fmt.Errorf("recheck locked manifest path %s: %w", entry.path, statErr),
			)
		}
		if manifestSnapshotRegularFileChanged(entry, initial, current) {
			return fmt.Errorf("locked manifest path %s changed type, mode, or identity during write probe", entry.path)
		}
		if !manifestWriteProtectedError(err) {
			return fmt.Errorf("probe write protection in manifest snapshot file %s: %w", entry.path, err)
		}
		return nil
	}

	openedInfo, statErr := file.Stat()
	if statErr != nil {
		return errors.Join(
			fmt.Errorf("stat manifest snapshot write-probe handle %s: %w", entry.path, statErr),
			file.Close(),
		)
	}
	if manifestSnapshotRegularFileChanged(entry, initial, openedInfo) {
		return errors.Join(
			fmt.Errorf("locked manifest path %s changed type, mode, or identity during write probe", entry.path),
			file.Close(),
		)
	}
	// The handle and pathname must still identify the same file. This catches
	// a replacement that happened while the nonblocking open was in progress.
	current, currentErr := os.Lstat(entry.path)
	if currentErr != nil {
		return errors.Join(
			fmt.Errorf("recheck locked manifest path %s after write probe: %w", entry.path, currentErr),
			file.Close(),
		)
	}
	if manifestSnapshotRegularFileChanged(entry, openedInfo, current) {
		return errors.Join(
			fmt.Errorf("locked manifest path %s changed type, mode, or identity during write probe", entry.path),
			file.Close(),
		)
	}
	return errors.Join(fmt.Errorf("manifest snapshot file %s is writable", entry.path), file.Close())
}

func manifestSnapshotRegularFileChanged(entry manifestSnapshotLockEntry, expected, current os.FileInfo) bool {
	return !current.Mode().IsRegular() || current.Mode() != entry.locked || !os.SameFile(expected, current)
}

// verifyTree detects files or directories added outside the temporary build
// exception. Mode probes alone cannot detect an attacker that chmods a parent,
// creates an entry, and restores the parent mode before verification.
func (l *manifestSnapshotLock) verifyTree() error {
	expected := make(map[string]struct{}, len(l.entries))
	for _, entry := range l.entries {
		if l.writableRoot != "" && manifestPathWithin(l.writableRoot, entry.path) {

			continue
		}
		expected[entry.path] = struct{}{}
	}
	for _, root := range l.roots {
		if err := filepath.WalkDir(root, func(path string, entry os.DirEntry, walkErr error) error {
			if walkErr != nil {
				return walkErr
			}
			if l.writableRoot != "" && path == l.writableRoot {
				if entry.Type()&os.ModeSymlink != 0 || !entry.IsDir() {
					return fmt.Errorf("manifest writable build root %s changed type", path)
				}
				return filepath.SkipDir
			}
			if l.writableRoot != "" && manifestPathWithin(l.writableRoot, path) {
				return fmt.Errorf("manifest build output traversal escaped its recorded root at %s", path)
			}
			if entry.Type()&os.ModeSymlink != 0 {
				return fmt.Errorf("manifest snapshot path %s is a symbolic link", path)
			}
			if _, ok := expected[path]; !ok {
				return fmt.Errorf("unexpected manifest snapshot path %s", path)
			}
			return nil
		}); err != nil {
			return fmt.Errorf("verify manifest snapshot tree %s: %w", root, err)
		}
	}
	return nil
}

// restore is idempotent and is called only during cleanup. Missing paths are
// already gone and need no mode restoration; other errors remain retryable by
// ManifestSession.Close.
func (l *manifestSnapshotLock) restore() error {
	if l == nil {
		return nil
	}
	var result error
	for _, additional := range l.additional {
		result = errors.Join(result, additional.restore())
	}
	for i := len(l.entries) - 1; i >= 0; i-- {
		entry := l.entries[i]
		info, err := os.Lstat(entry.path)
		if errors.Is(err, fs.ErrNotExist) {
			continue
		}
		if err != nil {
			result = errors.Join(result, err)
			continue
		}
		mode := info.Mode()
		if mode&os.ModeSymlink != 0 || mode.IsDir() != entry.directory || (!entry.directory && !mode.IsRegular()) {
			result = errors.Join(result, fmt.Errorf("refuse to restore unexpected manifest path type %s", entry.path))
			continue
		}
		// The mode may have been changed by the operation being cleaned up;
		// matching the entry type is sufficient to make restoration safe.
		if err := os.Chmod(entry.path, entry.original); err != nil && !errors.Is(err, fs.ErrNotExist) {
			result = errors.Join(result, err)
		}
	}
	return result
}

func removeManifestSessionDir(dir string, lock *manifestSnapshotLock) error {
	var restoreErr error
	if lock != nil {
		restoreErr = lock.restore()
	}
	return errors.Join(restoreErr, os.RemoveAll(dir))
}
