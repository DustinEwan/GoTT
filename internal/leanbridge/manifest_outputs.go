package leanbridge

import (
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
)

type manifestLockedTools struct {
	env               []string
	sourceDir         string
	buildDir          string
	generator         string
	lean              string
	generatorIdentity manifestExecutableIdentity
	leanIdentity      manifestExecutableIdentity
}

// prepareManifestLockedTools captures Lake's pinned-toolchain environment
// after the build, then copies the root build tree outside the source snapshot.
// Copying is required because the locked parent directory cannot be renamed
// through. The optional snapshot lock owns the relocated output lock so every
// later error follows the same restoration and cleanup path.
func prepareManifestLockedTools(ctx context.Context, lakePath, formalDir, sessionDir string, snapshotLocks ...*manifestSnapshotLock) (*manifestLockedTools, error) {
	if len(snapshotLocks) > 1 {
		return nil, fmt.Errorf("prepare manifest tools received multiple snapshot locks")
	}
	var snapshotLock *manifestSnapshotLock
	if len(snapshotLocks) == 1 {
		snapshotLock = snapshotLocks[0]
	}
	lakeEnvOut, lakeEnvErrOut, err := runManifestLake(ctx, lakePath, formalDir, "env")
	if err != nil {
		return nil, fmt.Errorf("capture pinned Lake environment: %w (stderr %s)", err, strings.TrimSpace(string(lakeEnvErrOut)))
	}
	oldBuild := filepath.Join(formalDir, ".lake", "build")
	info, err := os.Lstat(oldBuild)
	if err != nil {
		return nil, fmt.Errorf("locate pinned Lake build outputs: %w", err)
	}
	if !info.IsDir() || info.Mode()&os.ModeSymlink != 0 {
		return nil, fmt.Errorf("pinned Lake build output %s is not a regular directory", oldBuild)
	}
	newBuild := filepath.Join(sessionDir, "lake-build")
	if err := copyManifestBuildTree(oldBuild, newBuild); err != nil {
		return nil, fmt.Errorf("copy Lake build outputs outside locked source: %w", err)
	}
	if snapshotLock != nil {
		outputLock, err := lockManifestSnapshot(newBuild)
		if err != nil {
			return nil, fmt.Errorf("lock relocated Lake build outputs: %w", err)
		}
		snapshotLock.additional = append(snapshotLock.additional, outputLock)
	}
	baseEnv, err := manifestLakeEnv(ctx)
	if err != nil {
		return nil, err
	}
	env, err := manifestRelocatedLakeEnvironment(baseEnv, lakeEnvOut, oldBuild, newBuild)
	if err != nil {
		return nil, err
	}
	// The real generator reads lean-toolchain relative to its cwd. Run from
	// the locked formal snapshot; every output argument remains absolute and
	// outside this tree, so no writable output is needed in the source cwd.
	env = setManifestEnvironment(env, "PWD", formalDir)
	generator := filepath.Join(newBuild, "bin", "spec-manifest")
	generatorIdentity, err := manifestExecutableIdentityFor(generator)
	if err != nil {
		return nil, fmt.Errorf("relocated manifest generator: %w", err)
	}
	lean, leanIdentity, err := manifestExecutableIdentityFromEnvironment("lean", env)
	if err != nil {
		return nil, fmt.Errorf("locate pinned Lean from Lake environment: %w", err)
	}
	return &manifestLockedTools{
		env: env, sourceDir: formalDir, buildDir: newBuild, generator: generator, lean: lean,
		generatorIdentity: generatorIdentity, leanIdentity: leanIdentity,
	}, nil
}

func copyManifestBuildTree(oldBuild, newBuild string) error {
	if err := os.Mkdir(newBuild, 0o755); err != nil {
		return err
	}
	type directoryMode struct {
		path string
		mode os.FileMode
	}
	var directories []directoryMode
	if err := filepath.WalkDir(oldBuild, func(path string, entry os.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		if entry.Type()&os.ModeSymlink != 0 {
			return fmt.Errorf("manifest build output %s is a symbolic link", path)
		}
		info, err := entry.Info()
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(oldBuild, path)
		if err != nil {
			return err
		}
		destination := filepath.Join(newBuild, rel)
		if info.IsDir() {
			if rel != "." {
				if err := os.Mkdir(destination, info.Mode().Perm()|0o200); err != nil {
					return err
				}
			}
			directories = append(directories, directoryMode{path: destination, mode: info.Mode() | 0o200})
			return nil
		}
		if !info.Mode().IsRegular() {
			return fmt.Errorf("manifest build output %s is not a regular file", path)
		}
		return copyManifestRegularFile(path, destination, info.Mode())
	}); err != nil {
		return err
	}
	for i := len(directories) - 1; i >= 0; i-- {
		if err := os.Chmod(directories[i].path, directories[i].mode); err != nil {
			return err
		}
	}
	return nil
}

func copyManifestRegularFile(sourcePath, destination string, mode os.FileMode) error {
	source, err := openManifestFileNoFollow(sourcePath)
	if err != nil {
		return err
	}
	defer source.Close()
	info, err := source.Stat()
	if err != nil {
		return err
	}
	if !info.Mode().IsRegular() {
		return fmt.Errorf("manifest build output %s is not a regular file", sourcePath)
	}
	output, err := os.OpenFile(destination, os.O_WRONLY|os.O_CREATE|os.O_EXCL, info.Mode().Perm())
	if err != nil {
		return err
	}
	_, copyErr := io.Copy(output, source)
	closeErr := output.Close()
	if copyErr != nil || closeErr != nil {
		return errors.Join(copyErr, closeErr)
	}
	// The destination must remain owner-writable until its own lock records
	// and restores the original mode during session cleanup.
	return os.Chmod(destination, mode|0o200)
}

func manifestRelocatedLakeEnvironment(base []string, lakeOutput []byte, oldBuild, newBuild string) ([]string, error) {
	if path, ok := manifestEnvironmentValue(base, "PATH"); ok {
		if err := validateManifestPATH(path); err != nil {
			return nil, fmt.Errorf("base environment PATH is unsafe: %w", err)
		}
	}
	env := append([]string(nil), base...)
	seen := make(map[string]bool)
	lines := strings.Split(string(lakeOutput), "\n")
	for lineIndex, line := range lines {
		line = strings.TrimSuffix(line, "\r")
		if line == "" {
			continue
		}
		name, value, ok := strings.Cut(line, "=")
		if !ok || !validManifestEnvironmentName(name) {
			return nil, fmt.Errorf("Lake environment line %d is malformed: %q", lineIndex+1, line)
		}
		if seen[name] {
			return nil, fmt.Errorf("Lake environment contains duplicate %s", name)
		}
		seen[name] = true
		upperName := strings.ToUpper(name)
		if upperName == "HOME" || upperName == "XDG_CONFIG_HOME" || upperName == "TMPDIR" || upperName == "ELAN_HOME" || strings.HasPrefix(upperName, "GIT") {
			// The base environment contains the session's validated homes,
			// temporary directory, ELAN_HOME, and Git isolation. Lake's dump is
			// not authoritative for any of these values.
			continue
		}
		if name == "PATH" {
			// Validate Lake's original list before build-path relocation. PATH
			// entries are never stripped: empty and relative entries must fail
			// closed rather than becoming implicit working-directory lookups.
			if err := validateManifestPATH(value); err != nil {
				return nil, fmt.Errorf("Lake environment PATH is unsafe: %w", err)
			}
		}
		value = relocateManifestBuildPath(value, oldBuild, newBuild)
		if strings.Contains(value, oldBuild) {
			return nil, fmt.Errorf("Lake environment %s still references pre-relocation build path %s", name, oldBuild)
		}
		if name == "ELAN_TOOLCHAIN" && value != PinnedLeanToolchain {
			return nil, fmt.Errorf("Lake environment toolchain %q does not match pinned %q", value, PinnedLeanToolchain)
		}
		env = setManifestEnvironment(env, name, value)
	}
	for _, required := range []string{"PATH", "LEAN_PATH", "LEAN_SRC_PATH"} {
		if !seen[required] {
			return nil, fmt.Errorf("Lake environment does not provide required %s", required)
		}
	}
	if path, ok := manifestEnvironmentValue(env, "PATH"); ok {
		if err := validateManifestPATH(path); err != nil {
			return nil, fmt.Errorf("relocated environment PATH is unsafe: %w", err)
		}
	}
	return env, nil
}

func validManifestEnvironmentName(name string) bool {
	if name == "" {
		return false
	}
	for i, r := range name {
		if (r >= 'A' && r <= 'Z') || (r >= 'a' && r <= 'z') || r == '_' || (i > 0 && r >= '0' && r <= '9') {
			continue
		}
		return false
	}
	return true
}

func relocateManifestBuildPath(value, oldBuild, newBuild string) string {
	parts := strings.Split(value, string(os.PathListSeparator))
	for i, part := range parts {
		if part == oldBuild {
			parts[i] = newBuild
		} else if strings.HasPrefix(part, oldBuild+string(os.PathSeparator)) {
			parts[i] = newBuild + strings.TrimPrefix(part, oldBuild)
		}
	}
	return strings.Join(parts, string(os.PathListSeparator))
}

func setManifestEnvironment(env []string, name, value string) []string {
	prefix := name + "="
	out := make([]string, 0, len(env)+1)
	for _, entry := range env {
		if !strings.HasPrefix(entry, prefix) {
			out = append(out, entry)
		}
	}
	return append(out, prefix+value)
}

func manifestEnvironmentValue(env []string, name string) (string, bool) {
	prefix := name + "="
	for i := len(env) - 1; i >= 0; i-- {
		if strings.HasPrefix(env[i], prefix) {
			return strings.TrimPrefix(env[i], prefix), true
		}
	}
	return "", false
}

// validateManifestPATH rejects every ambiguous entry before a caller stats or
// executes a candidate. In particular, no relative entry is resolved with
// filepath.Abs, which would silently use the Go process's caller cwd.
func validateManifestPATH(path string) error {
	if path == "" {
		return fmt.Errorf("PATH contains an empty entry; refusing to resolve it against a working directory")
	}
	for _, dir := range filepath.SplitList(path) {
		if dir == "" {
			return fmt.Errorf("PATH contains an empty entry; refusing to resolve it against a working directory")
		}
		if !filepath.IsAbs(dir) {
			return fmt.Errorf("PATH entry %q is relative; refusing to resolve it against a caller or child working directory", dir)
		}
	}
	return nil
}

// manifestLookPath resolves a tool without exec.LookPath's caller-cwd and
// relative-PATH ambiguity. Absolute tool paths are verified directly; bare
// names are looked up only in validated absolute PATH entries.
func manifestLookPath(name string, env []string) (string, error) {
	path, _, err := manifestLookPathWithIdentity(name, env)
	return path, err
}

// manifestLookPathWithIdentity returns the exact file identity inspected
// during selection. Callers must retain it for every later execution; calling
// manifestExecutableIdentityFor again after a pathname replacement would
// accidentally authenticate the replacement as the new expected tool.
func manifestLookPathWithIdentity(name string, env []string) (string, manifestExecutableIdentity, error) {
	// Validate the original environment PATH before cleaning or verifying an
	// executable. In particular, do not normalize away empty or relative entries.
	if path, ok := manifestEnvironmentValue(env, "PATH"); ok {
		if err := validateManifestPATH(path); err != nil {
			return "", manifestExecutableIdentity{}, err
		}
	}
	var (
		path     string
		identity manifestExecutableIdentity
		err      error
	)
	if filepath.IsAbs(name) {
		// Clean before verification so the path returned is exactly the path
		// that was checked, including when the input contains `..` components.
		path = filepath.Clean(name)
		identity, err = manifestExecutableIdentityFor(path)
	} else {
		if name == "" || strings.ContainsAny(name, `/\\`) {
			return "", manifestExecutableIdentity{}, fmt.Errorf("executable %q must be a bare name or an absolute path", name)
		}
		path, identity, err = manifestExecutableIdentityFromEnvironment(name, env)
	}
	if err != nil {
		return "", manifestExecutableIdentity{}, err
	}
	if manifestExecutableSelectionTestHook != nil {
		manifestExecutableSelectionTestHook(path)
	}
	return path, identity, nil
}

func manifestExecutableFromEnvironment(name string, env []string) (string, error) {
	path, _, err := manifestExecutableIdentityFromEnvironment(name, env)
	return path, err
}

func manifestExecutableIdentityFromEnvironment(name string, env []string) (string, manifestExecutableIdentity, error) {
	if name == "" || strings.ContainsAny(name, `/\\`) {
		return "", manifestExecutableIdentity{}, fmt.Errorf("executable name %q must be a bare name", name)
	}
	path, ok := manifestEnvironmentValue(env, "PATH")
	if !ok {
		return "", manifestExecutableIdentity{}, fmt.Errorf("PATH is missing")
	}
	// Validate the complete list before the first stat. A later ambiguous
	// entry cannot be hidden by an earlier valid executable.
	if err := validateManifestPATH(path); err != nil {
		return "", manifestExecutableIdentity{}, err
	}
	for _, dir := range filepath.SplitList(path) {
		candidate := filepath.Join(dir, name)
		identity, err := manifestExecutableIdentityFor(candidate)
		if err == nil {
			return filepath.Clean(candidate), identity, nil
		}
	}
	return "", manifestExecutableIdentity{}, fmt.Errorf("executable %q was not found in Lake PATH", name)
}

// manifestExecutableIdentity binds a path to the exact regular file that was
// inspected. os.SameFile supplies device/inode identity on Unix (and the
// platform equivalent elsewhere), while the digest detects content replacement
// even when a pathname is reused.
type manifestExecutableIdentity struct {
	info   os.FileInfo
	digest [sha256.Size]byte
}

// manifestExecutableSelectionTestHook is a test-only replacement point after
// selection has captured an identity but before the first command executes.
// Production generation leaves it nil.
var manifestExecutableSelectionTestHook func(string)

// manifestExecutableTestHook is a test-only replacement point immediately
// before command identity verification. Production generation leaves it nil.
var manifestExecutableTestHook func(string)

// manifestExecutablePostCheckTestHook is a test-only replacement point after
// an identity-bound executable handle has been inspected and bound, but before
// Start. Production generation leaves it nil. It lets regression tests prove
// that replacing the pathname cannot redirect execution to a different file.
var manifestExecutablePostCheckTestHook func(string)

func manifestExecutableIdentityFor(path string) (manifestExecutableIdentity, error) {
	if !filepath.IsAbs(path) {
		return manifestExecutableIdentity{}, fmt.Errorf("manifest executable path %q is not absolute", path)
	}
	file, err := openManifestFileNoFollow(path)
	if err != nil {
		return manifestExecutableIdentity{}, err
	}
	defer file.Close()
	return manifestExecutableIdentityFromHandle(file, path)
}

func manifestExecutableIdentityFromHandle(file *os.File, path string) (manifestExecutableIdentity, error) {
	info, err := file.Stat()
	if err != nil {
		return manifestExecutableIdentity{}, err
	}
	if !info.Mode().IsRegular() || info.Mode().Perm()&0o111 == 0 {
		return manifestExecutableIdentity{}, fmt.Errorf("%s is not an executable regular file", path)
	}
	hash := sha256.New()
	if _, err := io.Copy(hash, file); err != nil {
		return manifestExecutableIdentity{}, fmt.Errorf("hash manifest executable %s: %w", path, err)
	}
	after, err := file.Stat()
	if err != nil {
		return manifestExecutableIdentity{}, err
	}
	if !os.SameFile(info, after) || info.Size() != after.Size() || !info.ModTime().Equal(after.ModTime()) {
		return manifestExecutableIdentity{}, fmt.Errorf("manifest executable %s changed while being hashed", path)
	}
	var digest [sha256.Size]byte
	copy(digest[:], hash.Sum(nil))
	return manifestExecutableIdentity{info: info, digest: digest}, nil
}

func checkManifestExecutableIdentity(path string, expected manifestExecutableIdentity) error {
	if expected.info == nil {
		return fmt.Errorf("manifest executable %s has no bound identity", path)
	}
	current, err := manifestExecutableIdentityFor(path)
	if err != nil {
		return fmt.Errorf("verify bound manifest executable %s: %w", path, err)
	}
	return checkManifestExecutableIdentityHandle(path, current, expected)
}

// checkManifestExecutableIdentityHandle compares an already inspected handle
// with the identity captured during tool preparation. In particular, callers
// must execute that same handle rather than checking the pathname and then
// starting a second, independently resolved executable.
func checkManifestExecutableIdentityHandle(path string, current, expected manifestExecutableIdentity) error {
	if expected.info == nil {
		return fmt.Errorf("manifest executable %s has no bound identity", path)
	}
	if !os.SameFile(expected.info, current.info) {
		return fmt.Errorf("manifest executable %s device/inode identity changed", path)
	}
	if current.digest != expected.digest {
		return fmt.Errorf("manifest executable %s content hash changed", path)
	}
	return nil
}

func requireManifestExecutable(path string) error {
	_, err := manifestExecutableIdentityFor(path)
	return err
}
