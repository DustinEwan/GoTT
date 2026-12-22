package leanbundle

import (
	"bytes"
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"time"
	"unicode"
	"unicode/utf8"
)

// Command is the complete process specification supplied to a Runner. The
// environment is explicit; DirectRunner never inherits the caller's process
// environment. WorkspaceRoot is the private temporary workspace root used in
// Args, Env, and Dir. An identity-bound production runner can remap that root
// to an inherited descriptor path such as /proc/self/fd/N.
type Command struct {
	Path          string
	Args          []string
	Env           []string
	Dir           string
	Stdin         []byte
	WorkspaceRoot string
}

// CommandResult is captured stdout/stderr. Returned slices are owned by the
// caller.
type CommandResult struct {
	Stdout []byte
	Stderr []byte
}

// Runner is the injected process execution boundary.
type Runner interface {
	Run(ctx context.Context, command Command) (CommandResult, error)
}

// RunnerFunc adapts a function to Runner.
type RunnerFunc func(ctx context.Context, command Command) (CommandResult, error)

// Run implements Runner.
func (f RunnerFunc) Run(ctx context.Context, command Command) (CommandResult, error) {
	return f(ctx, command)
}

// DirectRunner executes commands directly for tests and local spike runs. It
// uses only command.Env and does not inherit the caller environment.
type DirectRunner struct{}

// Run implements Runner.
func (DirectRunner) Run(ctx context.Context, command Command) (CommandResult, error) {
	if ctx == nil {
		return CommandResult{}, fmt.Errorf("command context is nil")
	}
	if command.Path == "" {
		return CommandResult{}, fmt.Errorf("command path is empty")
	}
	process := exec.CommandContext(ctx, command.Path, command.Args...)
	process.Dir = command.Dir
	process.Env = append([]string(nil), command.Env...)
	if command.Stdin != nil {
		process.Stdin = bytes.NewReader(command.Stdin)
	}
	var stdout, stderr bytes.Buffer
	process.Stdout = &stdout
	process.Stderr = &stderr
	err := process.Run()
	result := CommandResult{
		Stdout: append([]byte(nil), stdout.Bytes()...),
		Stderr: append([]byte(nil), stderr.Bytes()...),
	}
	if err != nil {
		if ctxErr := ctx.Err(); ctxErr != nil {
			return result, fmt.Errorf("command canceled: %w", ctxErr)
		}
		return result, fmt.Errorf("command failed: %w", err)
	}
	return result, nil
}

// Toolchain is a validated pinned toolchain location and isolated environment
// source. LeanSHA256 is populated by DiscoverToolchain; production integration
// can additionally bind process identity in its Runner.
type Toolchain struct {
	LeanPath   string
	ELANHome   string
	LeanSHA256 [sha256.Size]byte
}

func validateAbsolutePath(path, label string) error {
	if err := validateAbsolutePathSyntax(path, label); err != nil {
		return err
	}
	if filepath.Clean(path) != path {
		return fmt.Errorf("%s %q must be canonical (no . or .. components)", label, path)
	}
	return nil
}

func validateAbsolutePathSyntax(path, label string) error {
	if path == "" {
		return fmt.Errorf("%s is empty", label)
	}
	if !isValidUTF8String(path) || strings.ContainsAny(path, "\x00\n\r") {
		return fmt.Errorf("%s %q contains invalid control bytes", label, path)
	}
	if !filepath.IsAbs(path) {
		return fmt.Errorf("%s %q must be absolute", label, path)
	}
	return nil
}

func validatePATHResidue(path, label string) error {
	if err := validateAbsolutePathSyntax(path, label); err != nil {
		return err
	}
	cleaned := filepath.Clean(path)
	if path != cleaned && path != cleaned+string(filepath.Separator) {
		return fmt.Errorf("%s %q must not contain . or .. components", label, path)
	}
	return nil
}

func validateExistingDirectoryNoSymlink(path, label string) error {
	if err := validateAbsolutePath(path, label); err != nil {
		return err
	}
	info, err := os.Lstat(path)
	if err != nil {
		return fmt.Errorf("%s %q: %w", label, path, err)
	}
	if info.Mode()&os.ModeSymlink != 0 {
		return fmt.Errorf("%s %q must not be a symlink", label, path)
	}
	if !info.IsDir() {
		return fmt.Errorf("%s %q is not a directory", label, path)
	}
	resolved, err := filepath.EvalSymlinks(path)
	if err != nil {
		return fmt.Errorf("resolve %s %q: %w", label, path, err)
	}
	if resolved != path {
		return fmt.Errorf("%s %q traverses a symlink (resolved to %q)", label, path, resolved)
	}
	return nil
}

func isValidUTF8String(value string) bool {
	return utf8.ValidString(value)
}

// Validate checks the toolchain's paths before any workspace is created.
func (t Toolchain) Validate() error {
	if err := validateAbsolutePath(t.LeanPath, "Lean executable path"); err != nil {
		return err
	}
	info, err := os.Lstat(t.LeanPath)
	if err != nil {
		return fmt.Errorf("Lean executable %q: %w", t.LeanPath, err)
	}
	if info.Mode()&os.ModeSymlink != 0 {
		return fmt.Errorf("Lean executable %q must not be a symlink", t.LeanPath)
	}
	if !info.Mode().IsRegular() {
		return fmt.Errorf("Lean executable %q is not a regular file", t.LeanPath)
	}
	if info.Mode().Perm()&0111 == 0 {
		return fmt.Errorf("Lean executable %q is not executable", t.LeanPath)
	}
	if err := validateExistingDirectoryNoSymlink(t.ELANHome, "ELAN_HOME"); err != nil {
		return err
	}
	return nil
}

// Environment returns the complete isolated environment for a Lean command in
// workspaceRoot. It deliberately contains no PATH, HOME, or caller variables.
func (t Toolchain) Environment(workspaceRoot string) []string {
	return []string{
		"ELAN_HOME=" + t.ELANHome,
		"ELAN_TOOLCHAIN=" + PinnedLeanToolchain,
		"LEAN_PATH=" + workspaceRoot,
		"PWD=" + workspaceRoot,
	}
}

// DiscoverHostToolchain discovers the toolchain from the current process
// environment.
func DiscoverHostToolchain() (Toolchain, error) {
	return DiscoverToolchain(os.Environ())
}

// DiscoverToolchain resolves the lean executable from the supplied
// environment's PATH while pinning ELAN_TOOLCHAIN to
// leanprover/lean4:v4.37.0. It validates absolute paths, ELAN_HOME, and the
// executable digest, but callers must still verify `lean --version` through
// compilation or the workspace.
func DiscoverToolchain(environ []string) (Toolchain, error) {
	var elanHome, home, pathValue string
	elanSet := false
	for _, entry := range environ {
		if strings.ContainsRune(entry, 0) {
			return Toolchain{}, fmt.Errorf("environment contains NUL")
		}
		name, value, ok := strings.Cut(entry, "=")
		if !ok || name == "" {
			return Toolchain{}, fmt.Errorf("malformed environment entry %q", entry)
		}
		for _, r := range name {
			if r == '=' || r == 0 || unicode.IsSpace(r) || unicode.IsControl(r) {
				return Toolchain{}, fmt.Errorf("malformed environment variable name %q", name)
			}
		}
		switch {
		case strings.EqualFold(name, "ELAN_HOME"):
			if elanSet {
				return Toolchain{}, fmt.Errorf("environment contains duplicate ELAN_HOME")
			}
			elanSet = true
			elanHome = value
		case name == "HOME":
			home = value
		case name == "PATH":
			pathValue = value
		}
	}
	if elanSet {
		if elanHome == "" {
			return Toolchain{}, fmt.Errorf("ELAN_HOME is empty")
		}
	} else {
		if home == "" {
			return Toolchain{}, fmt.Errorf("ELAN_HOME is unset and HOME is empty")
		}
		if err := validateAbsolutePath(home, "HOME"); err != nil {
			return Toolchain{}, err
		}
		elanHome = filepath.Join(home, ".elan")
	}
	if err := validateExistingDirectoryNoSymlink(elanHome, "ELAN_HOME"); err != nil {
		return Toolchain{}, err
	}
	if pathValue == "" {
		return Toolchain{}, fmt.Errorf("PATH is empty; cannot discover lean")
	}
	pathEntries := strings.Split(pathValue, string(os.PathListSeparator))
	for _, entry := range pathEntries {
		if entry == "" {
			return Toolchain{}, fmt.Errorf("PATH contains an empty entry (current directory is forbidden)")
		}
		if err := validatePATHResidue(entry, "PATH entry"); err != nil {
			return Toolchain{}, err
		}
	}
	var leanPath string
	for _, entry := range pathEntries {
		candidate := filepath.Join(entry, "lean")
		info, err := os.Lstat(candidate)
		if errors.Is(err, os.ErrNotExist) {
			continue
		}
		if err != nil {
			return Toolchain{}, fmt.Errorf("inspect lean candidate %q: %w", candidate, err)
		}
		if info.Mode()&os.ModeSymlink != 0 {
			return Toolchain{}, fmt.Errorf("lean candidate %q must not be a symlink", candidate)
		}
		if !info.Mode().IsRegular() || info.Mode().Perm()&0111 == 0 {
			return Toolchain{}, fmt.Errorf("lean candidate %q is not a regular executable", candidate)
		}
		leanPath = candidate
		break
	}
	if leanPath == "" {
		return Toolchain{}, fmt.Errorf("lean executable was not found on PATH")
	}
	data, err := os.ReadFile(leanPath)
	if err != nil {
		return Toolchain{}, fmt.Errorf("read lean executable %q: %w", leanPath, err)
	}
	return Toolchain{
		LeanPath:   leanPath,
		ELANHome:   elanHome,
		LeanSHA256: sha256.Sum256(data),
	}, nil
}

var leanVersionPattern = regexp.MustCompile(`^Lean \(version ([^,() ]+)(?:, [^()]*)?\)$`)

func validateLeanVersionOutput(output []byte) error {
	if len(output) == 0 {
		return fmt.Errorf("lean --version produced no output")
	}
	for _, b := range output {
		if b < 0x20 || b > 0x7e {
			if b == '\n' {
				continue
			}
			return fmt.Errorf("lean --version output contains non-ASCII or control bytes")
		}
	}
	text := string(output)
	text = strings.TrimSuffix(text, "\n")
	if text == "" || strings.ContainsAny(text, "\r\n\x00") {
		return fmt.Errorf("lean --version output is malformed")
	}
	if strings.Count(text, "Lean (version") != 1 {
		return fmt.Errorf("lean --version output is not a single Lean banner")
	}
	match := leanVersionPattern.FindStringSubmatch(text)
	if len(match) != 2 {
		return fmt.Errorf("lean --version output %q is not a recognized Lean banner", text)
	}
	if match[1] != PinnedLeanVersion {
		return fmt.Errorf("lean version %q does not match pinned version %q (%s)", match[1], PinnedLeanVersion, PinnedLeanToolchain)
	}
	return nil
}

func runCommand(ctx context.Context, runner Runner, command Command, timeout time.Duration) (CommandResult, error) {
	if ctx == nil {
		return CommandResult{}, fmt.Errorf("context is nil")
	}
	commandContext, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()
	result, err := runner.Run(commandContext, command)
	if err != nil {
		return result, err
	}
	if err := commandContext.Err(); err != nil {
		return result, err
	}
	return result, nil
}

func verifyPinnedLeanVersion(ctx context.Context, runner Runner, toolchain Toolchain, timeout time.Duration, workspaceRoot string) error {
	result, err := runCommand(ctx, runner, Command{
		Path:          toolchain.LeanPath,
		Args:          []string{"--version"},
		Env:           toolchain.Environment(workspaceRoot),
		Dir:           workspaceRoot,
		WorkspaceRoot: workspaceRoot,
	}, timeout)
	if err != nil {
		return fmt.Errorf("verify pinned Lean toolchain with lean --version: %w", err)
	}
	if len(result.Stderr) != 0 {
		return fmt.Errorf("verify pinned Lean toolchain: lean --version wrote stderr %q", result.Stderr)
	}
	if err := validateLeanVersionOutput(result.Stdout); err != nil {
		return err
	}
	return nil
}
