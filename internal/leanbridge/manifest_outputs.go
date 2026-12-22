// Package leanbridge provides standalone GoTT verification primitives.
package leanbridge

import (
	"crypto/sha256"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
)

type manifestLockedTools struct {
	env          []string
	lean         string
	leanIdentity manifestExecutableIdentity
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
	return "", manifestExecutableIdentity{}, fmt.Errorf("executable %q was not found in PATH", name)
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
