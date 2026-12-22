package leanbridge

import (
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"
	"unicode/utf8"

	"github.com/DustinEwan/GoTT/internal/leanbundle"
)

const (
	secureBundleRunnerName           = "github.com/DustinEwan/GoTT/internal/leanbridge.secureBundleRunner"
	secureBundleWorkspaceBinding     = "linux identity-bound process; O_NOFOLLOW mode-0700 workspace directory handle inherited as fd 4 and remapped to /proc/self/fd/4"
	secureBundleChildWorkspaceRoot   = "/proc/self/fd/4"
	defaultSecureBundleRunnerTimeout = 30 * time.Second
)

// bundleRunnerOptions configures newSecureBundleRunner.
//
// Timeout independently bounds every Lean command; zero selects the package
// default and negative values are rejected. operations is an optional test
// seam for host environment discovery and production code leaves it nil.
type bundleRunnerOptions struct {
	Timeout    time.Duration
	operations *entrypointRunnerOperations
}

// leanbridgeBundleTCB is immutable trust-boundary metadata for the secure
// leanbundle.Runner. It records the pinned toolchain, the exact host
// executable identity discovered at construction, the isolated ELAN_HOME, and
// the Linux descriptor-binding mechanism used for every command.
type leanbridgeBundleTCB struct {
	Runner               string
	LeanToolchain        string
	LeanExecutable       string
	LeanExecutableSHA256 string
	ELANHome             string
	WorkspaceBinding     string
}

// secureBundleRunner implements leanbundle.Runner by adapting each public
// bundle command into the existing identity-bound manifest process machinery.
// All validation failures fail closed and wrap ErrUnsupported.
type secureBundleRunner struct {
	tools    *manifestLockedTools
	elanHome string
	digest   [sha256.Size]byte
	timeout  time.Duration
	tcb      leanbridgeBundleTCB
}

// TCB returns a copy of the runner's immutable trust-boundary metadata.
func (r *secureBundleRunner) TCB() leanbridgeBundleTCB {
	if r == nil {
		return leanbridgeBundleTCB{}
	}
	return r.tcb
}

// Toolchain returns the leanbundle.Toolchain matching this runner's pinned
// executable, digest, and isolated ELAN_HOME. Integration can use it directly
// when constructing leanbundle.Options.
func (r *secureBundleRunner) Toolchain() leanbundle.Toolchain {
	if r == nil {
		return leanbundle.Toolchain{}
	}
	return leanbundle.Toolchain{
		LeanPath:   r.tcb.LeanExecutable,
		ELANHome:   r.tcb.ELANHome,
		LeanSHA256: r.digest,
	}
}

// VerifyVersion executes `lean --version` through the same identity-bound
// executable handle used for bundle commands and requires the exact pinned
// Lean version banner with empty stderr. The child environment contains only
// ELAN_HOME and ELAN_TOOLCHAIN; caller PATH/HOME and other variables are never
// inherited.
func (r *secureBundleRunner) VerifyVersion(ctx context.Context) error {
	if ctx == nil {
		return secureBundleRunnerError("verify Lean version received a nil context")
	}
	if !manifestProcessSupported || !manifestHandleExecutionSupported || !manifestFileNoFollowSupported {
		return secureBundleRunnerError("identity-bound Lean execution is supported only on Linux")
	}
	if r == nil || r.tools == nil || r.tools.leanIdentity.info == nil {
		return secureBundleRunnerError("runner is not initialized")
	}
	leanPath := r.tools.lean
	leanIdentity := r.tools.leanIdentity
	if err := validateBundleCanonicalAbsolutePath(leanPath, "pinned Lean executable"); err != nil {
		return secureBundleRunnerWrap("validate pinned Lean executable", err)
	}
	if _, err := manifestSafeElanHome(r.elanHome); err != nil {
		return secureBundleRunnerWrap("validate ELAN_HOME", err)
	}
	timeout := r.timeout
	if timeout == 0 {
		timeout = defaultSecureBundleRunnerTimeout
	}
	if timeout < 0 {
		return secureBundleRunnerError("timeout is negative")
	}
	commandContext, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()
	env := []string{
		"ELAN_HOME=" + r.elanHome,
		"ELAN_TOOLCHAIN=" + PinnedLeanToolchain,
	}
	stdout, stderr, err := runManifestCommandWithIdentityIO(
		commandContext, leanPath, &leanIdentity, "", env, nil, nil, "--version",
	)
	if err != nil {
		return secureBundleRunnerWrap("verify pinned Lean version", err)
	}
	if commandContext.Err() != nil {
		return secureBundleRunnerWrap("verify pinned Lean version", commandContext.Err())
	}
	if len(stderr) != 0 {
		return secureBundleRunnerError("pinned Lean version probe wrote stderr %q", strings.TrimSpace(string(stderr)))
	}
	if !manifestLeanVersionMatches(string(stdout)) {
		return secureBundleRunnerError("pinned Lean version probe did not report exactly %s", PinnedLeanToolchain)
	}
	return nil
}

func secureBundleRunnerError(format string, args ...any) error {
	return fmt.Errorf("%w: secure Lean bundle runner: %s", ErrUnsupported, fmt.Sprintf(format, args...))
}

func secureBundleRunnerWrap(stage string, err error) error {
	if err == nil {
		return nil
	}
	return fmt.Errorf("%w: secure Lean bundle runner %s: %w", ErrUnsupported, stage, err)
}

func validateSecureBundlePinnedToolchainConstants() error {
	if leanbundle.PinnedLeanToolchain != PinnedLeanToolchain {
		return secureBundleRunnerError(
			"leanbundle pinned toolchain %q differs from leanbridge pinned toolchain %q",
			leanbundle.PinnedLeanToolchain, PinnedLeanToolchain,
		)
	}
	return nil
}

func validateBundleCanonicalAbsolutePath(path, label string) error {
	if path == "" {
		return fmt.Errorf("%s is empty", label)
	}
	if !utf8.ValidString(path) {
		return fmt.Errorf("%s is not valid UTF-8", label)
	}
	if strings.ContainsAny(path, "\x00\n\r") {
		return fmt.Errorf("%s contains NUL, carriage return, or newline", label)
	}
	if !filepath.IsAbs(path) {
		return fmt.Errorf("%s %q is not an absolute path", label, path)
	}
	if filepath.Clean(path) != path {
		return fmt.Errorf("%s %q is not a canonical clean absolute path", label, path)
	}
	return nil
}

func bundleWorkspaceRelativePath(path, root, label string, allowRoot bool) (string, error) {
	if err := validateBundleCanonicalAbsolutePath(path, label); err != nil {
		return "", err
	}
	rel, err := filepath.Rel(root, path)
	if err != nil {
		return "", fmt.Errorf("%s %q is not relative to workspace root %q: %w", label, path, root, err)
	}
	if rel == ".." || strings.HasPrefix(rel, ".."+string(filepath.Separator)) || filepath.IsAbs(rel) {
		return "", fmt.Errorf("%s %q escapes workspace root %q", label, path, root)
	}
	if rel == "." && !allowRoot {
		return "", fmt.Errorf("%s must be inside workspace root %q, not the root itself", label, root)
	}
	return rel, nil
}

func remapBundleWorkspacePath(rel string) string {
	if rel == "." {
		return secureBundleChildWorkspaceRoot
	}
	return secureBundleChildWorkspaceRoot + "/" + filepath.ToSlash(rel)
}

func validateBundleWorkspaceRootSyntax(root string) error {
	if err := validateBundleCanonicalAbsolutePath(root, "workspace root"); err != nil {
		return err
	}
	if root == string(filepath.Separator) {
		return fmt.Errorf("workspace root must not be the filesystem root")
	}
	return nil
}

func validateBundleWorkspaceRootPath(root string) error {
	if err := validateBundleWorkspaceRootSyntax(root); err != nil {
		return err
	}
	info, err := os.Lstat(root)
	if err != nil {
		return fmt.Errorf("inspect workspace root pathname: %w", err)
	}
	if !info.IsDir() || info.Mode()&os.ModeSymlink != 0 {
		return fmt.Errorf("workspace root %q is not a real directory", root)
	}
	resolved, err := filepath.EvalSymlinks(root)
	if err != nil {
		return fmt.Errorf("resolve workspace root pathname: %w", err)
	}
	if filepath.Clean(resolved) != root {
		return fmt.Errorf("workspace root %q contains a symlink or is not canonical (resolved %q)", root, resolved)
	}
	return nil
}

func validateBundleWorkspaceRootIdentity(root string, handle *os.File) error {
	if err := validatePinnedLeanWorkspaceIdentity(root, handle); err != nil {
		return err
	}
	resolved, err := filepath.EvalSymlinks(root)
	if err != nil {
		return fmt.Errorf("resolve workspace root pathname: %w", err)
	}
	if filepath.Clean(resolved) != root {
		return fmt.Errorf("workspace root %q contains a symlink or is not canonical (resolved %q)", root, resolved)
	}
	return nil
}

func validateBundleCommandEnvironment(env []string, root, expectedElanHome string) ([]string, error) {
	if len(env) == 0 {
		return nil, fmt.Errorf("command environment is empty")
	}
	seen := make(map[string]string, 4)
	childEnv := make([]string, 0, 4)
	for _, entry := range env {
		if !utf8.ValidString(entry) {
			return nil, fmt.Errorf("command environment entry is not valid UTF-8")
		}
		if strings.ContainsAny(entry, "\x00\n\r") {
			return nil, fmt.Errorf("command environment entry contains NUL, carriage return, or newline")
		}
		name, value, ok := strings.Cut(entry, "=")
		if !ok || !validManifestEnvironmentName(name) {
			return nil, fmt.Errorf("command environment contains malformed entry %q", entry)
		}
		if _, duplicate := seen[name]; duplicate {
			return nil, fmt.Errorf("command environment contains duplicate variable %s", name)
		}
		seen[name] = value
		switch name {
		case "ELAN_HOME":
			checked, err := manifestSafeElanHome(value)
			if err != nil {
				return nil, fmt.Errorf("validate ELAN_HOME: %w", err)
			}
			if checked != value {
				return nil, fmt.Errorf("ELAN_HOME %q is not canonical", value)
			}
			if value != expectedElanHome {
				return nil, fmt.Errorf("ELAN_HOME %q does not match pinned toolchain ELAN_HOME %q", value, expectedElanHome)
			}
			childEnv = append(childEnv, "ELAN_HOME="+value)
		case "ELAN_TOOLCHAIN":
			if value != PinnedLeanToolchain {
				return nil, fmt.Errorf("ELAN_TOOLCHAIN %q does not match pinned toolchain %q", value, PinnedLeanToolchain)
			}
			childEnv = append(childEnv, "ELAN_TOOLCHAIN="+value)
		case "LEAN_PATH":
			if err := validateBundleCanonicalAbsolutePath(value, "LEAN_PATH"); err != nil {
				return nil, err
			}
			if value != root {
				return nil, fmt.Errorf("LEAN_PATH %q must equal workspace root %q", value, root)
			}
			childEnv = append(childEnv, "LEAN_PATH="+secureBundleChildWorkspaceRoot)
		case "PWD":
			if err := validateBundleCanonicalAbsolutePath(value, "PWD"); err != nil {
				return nil, err
			}
			if value != root {
				return nil, fmt.Errorf("PWD %q must equal workspace root %q", value, root)
			}
			childEnv = append(childEnv, "PWD="+secureBundleChildWorkspaceRoot)
		default:
			return nil, fmt.Errorf("environment variable %q is not allowed; only ELAN_HOME, ELAN_TOOLCHAIN, LEAN_PATH, and PWD are permitted", name)
		}
	}
	for _, required := range []string{"ELAN_HOME", "ELAN_TOOLCHAIN", "LEAN_PATH", "PWD"} {
		if _, ok := seen[required]; !ok {
			return nil, fmt.Errorf("command environment is missing %s", required)
		}
	}
	return childEnv, nil
}

type secureBundleCommandPlan struct {
	childArgs   []string
	childEnv    []string
	dirRelative string
}

func planSecureBundleCommand(command leanbundle.Command, leanPath, elanHome string) (secureBundleCommandPlan, error) {
	var plan secureBundleCommandPlan
	root := command.WorkspaceRoot
	if err := validateBundleWorkspaceRootSyntax(root); err != nil {
		return plan, err
	}
	if err := validateBundleCanonicalAbsolutePath(command.Path, "command executable path"); err != nil {
		return plan, err
	}
	if command.Path != leanPath {
		return plan, fmt.Errorf("command executable %q does not match pinned Lean executable %q", command.Path, leanPath)
	}
	childEnv, err := validateBundleCommandEnvironment(command.Env, root, elanHome)
	if err != nil {
		return plan, err
	}
	dirRelative, err := bundleWorkspaceRelativePath(command.Dir, root, "command working directory", true)
	if err != nil {
		return plan, err
	}
	args := command.Args
	if len(args) == 1 && args[0] == "--version" {
		if len(command.Stdin) != 0 {
			return plan, fmt.Errorf("version command must not receive stdin")
		}
		plan.childArgs = []string{"--version"}
		plan.childEnv = childEnv
		plan.dirRelative = dirRelative
		return plan, nil
	}
	if len(args) == 1 && args[0] == "--stdin" {
		plan.childArgs = []string{"--stdin"}
		plan.childEnv = childEnv
		plan.dirRelative = dirRelative
		return plan, nil
	}
	if len(args) == 5 && args[0] == "-R" && args[2] == "-o" {
		if len(command.Stdin) != 0 {
			return plan, fmt.Errorf("compile command must not receive stdin")
		}
		rootArg, err := bundleWorkspaceRelativePath(args[1], root, "command -R root", true)
		if err != nil {
			return plan, err
		}
		outputArg, err := bundleWorkspaceRelativePath(args[3], root, "command -o output path", false)
		if err != nil {
			return plan, err
		}
		sourceArg, err := bundleWorkspaceRelativePath(args[4], root, "command Lean source path", false)
		if err != nil {
			return plan, err
		}
		plan.childArgs = []string{
			"-R", remapBundleWorkspacePath(rootArg),
			"-o", remapBundleWorkspacePath(outputArg),
			remapBundleWorkspacePath(sourceArg),
		}
		plan.childEnv = childEnv
		plan.dirRelative = dirRelative
		return plan, nil
	}
	return plan, fmt.Errorf("unsupported Lean command argument shape")
}

func secureBundleWrapJoined(primary error, extra error) error {
	if extra == nil {
		return primary
	}
	if primary == nil {
		return extra
	}
	return errors.Join(primary, extra)
}
