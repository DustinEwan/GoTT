package leanbridge

import (
	"bytes"
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
	"time"
	"unicode/utf8"
)

const (
	defaultPinnedLeanProofTimeout = 30 * time.Second
	pinnedLeanCompiledModule      = "GottPinnedSynthetic"
	// bindManifestCommandToHandle installs the executable as descriptor 3 and
	// the workspace directory as the next descriptor, 4.
	pinnedLeanDirectoryCommandFD = 4
)

// pinnedLeanRunner is private mechanics for synthetic tests and future reviewed
// backends. It is not installed in VerifySpec and cannot turn caller-supplied
// proof text into a production verification result.
type pinnedLeanRunner struct {
	tools   *manifestLockedTools
	timeout time.Duration
	// handleSupportOverride is a test seam for proving that unsupported handle
	// input fails before any executable is started. Production leaves it nil.
	handleSupportOverride func() bool
}

type pinnedLeanResult struct {
	Stdout []byte
	Stderr []byte
	Axioms map[string][]string
}

type pinnedLeanArtifactIdentity struct {
	info   os.FileInfo
	digest [sha256.Size]byte
}

// openPinnedLeanWorkspace is a test seam for exercising the no-handle cleanup
// failure path. Production always uses the no-follow directory open.
var openPinnedLeanWorkspace = openManifestFileNoFollow

// Run compiles caller source separately on stdin, requires a real compiled
// artifact with empty stdout/stderr, and only then audits that artifact through
// a runner-generated import module. No caller source pathname or #print command
// is ever sent to the audit invocation.
func (runner pinnedLeanRunner) Run(ctx context.Context, parent string, source []byte, closure []string) (result pinnedLeanResult, retErr error) {
	if ctx == nil {
		return result, fmt.Errorf("pinned Lean runner received a nil context")
	}
	if !runner.handleInputSupported() {
		return result, fmt.Errorf("%w: pinned Lean stdin/directory-handle execution is unsupported on this platform", ErrUnsupported)
	}
	if runner.tools == nil {
		return result, fmt.Errorf("pinned Lean runner has no locked tools")
	}
	tools := runner.tools
	// Snapshot all caller and locked values so validation and every execution
	// use the same bytes, closure, identity, and environment even if a caller
	// mutates its struct or slices concurrently.
	source = append([]byte(nil), source...)
	closure = append([]string(nil), closure...)
	leanPath := tools.lean
	leanIdentity := tools.leanIdentity
	env := append([]string(nil), tools.env...)
	if leanPath == "" || !filepath.IsAbs(leanPath) || filepath.Clean(leanPath) != leanPath {
		return result, fmt.Errorf("locked Lean path is not a canonical absolute path")
	}
	if err := validatePinnedLeanEnvironment(env); err != nil {
		return result, err
	}
	if err := validateLeanProofClosure(closure); err != nil {
		return result, err
	}
	if !utf8ValidLeanSource(source) {
		return result, fmt.Errorf("Lean proof source is not valid UTF-8 or contains malformed bytes")
	}
	if err := rejectExistingAxiomCommands(source); err != nil {
		return result, err
	}
	timeout := runner.timeout
	if timeout == 0 {
		timeout = defaultPinnedLeanProofTimeout
	}
	if timeout < 0 {
		return result, fmt.Errorf("pinned Lean timeout is negative")
	}
	parent, err := manifestCanonicalTempParent(parent)
	if err != nil {
		return result, fmt.Errorf("validate Lean workspace parent: %w", err)
	}
	commandContext, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	// Authenticate the exact version through the same identity-bound execution
	// path as compilation and audit. The version probe needs no working directory
	// pathname and performs no executable lookup or shell invocation.
	versionOut, versionErrOut, err := runManifestCommandWithIdentity(commandContext, leanPath, &leanIdentity, "", env, "--version")
	if err != nil {
		return result, fmt.Errorf("pinned Lean version probe failed: %w", err)
	}
	if len(versionErrOut) != 0 || !manifestLeanVersionMatches(string(versionOut)) {
		return result, fmt.Errorf("pinned Lean version probe did not report exactly %s", PinnedLeanToolchain)
	}

	// MkdirTemp provides exclusive workspace creation with owner-only permissions;
	// the subsequent final-component open uses O_NOFOLLOW and handle/path identity.
	workspace, err := os.MkdirTemp(parent, ".gott-lean-proof-")
	if err != nil {
		return result, fmt.Errorf("create private Lean workspace: %w", err)
	}
	var workspaceHandle *os.File
	defer func() {
		// Cleanup runs before closing the handle. The platform implementation
		// removes children relative to that handle and never falls back to a
		// recursive pathname removal when identity is unavailable.
		if err := cleanupPinnedLeanWorkspace(workspace, workspaceHandle); err != nil {
			retErr = errors.Join(retErr, fmt.Errorf("clean up private Lean workspace: %w", err))
			result = pinnedLeanResult{}
		}
		if workspaceHandle != nil {
			if err := workspaceHandle.Close(); err != nil {
				retErr = errors.Join(retErr, fmt.Errorf("close private Lean workspace handle: %w", err))
				result = pinnedLeanResult{}
			}
		}
	}()
	workspaceHandle, err = openPinnedLeanWorkspace(workspace)
	if err != nil {
		return result, fmt.Errorf("open private Lean workspace without following links: %w", err)
	}
	if err := validatePinnedLeanWorkspaceIdentity(workspace, workspaceHandle); err != nil {
		return result, err
	}

	// Linux installs ExtraFiles as descriptors 3 and 4 in the child. The parent
	// descriptor is used for cmd.Dir (chdir happens before descriptor remapping);
	// the child descriptor is used for every Lean pathname after exec. Thus neither
	// the original workspace pathname nor a caller source pathname reaches Lean.
	parentDirPath := fmt.Sprintf("/proc/self/fd/%d", workspaceHandle.Fd())
	childDirPath := fmt.Sprintf("/proc/self/fd/%d", pinnedLeanDirectoryCommandFD)
	leanEnv := setManifestEnvironment(env, "LEAN_PATH", childDirPath)
	leanEnv = setManifestEnvironment(leanEnv, "PWD", childDirPath)
	artifactName := pinnedLeanCompiledModule + ".olean"

	// Lean 4.37 was probed directly: --stdin takes source on stdin, the -o
	// basename becomes the module name, and olean creation is create-new. An
	// existing file reached as -o /proc/self/fd/<filefd> is rejected. A directory
	// descriptor instead pins create-new to the original workspace even if its
	// pathname is replaced, while LEAN_PATH uses that same descriptor for import.
	compileArgs := []string{"--stdin", "-R", childDirPath, "-o", childDirPath + "/" + artifactName}
	compileOut, compileErrOut, err := runManifestCommandWithIdentityIO(
		commandContext, leanPath, &leanIdentity, parentDirPath, leanEnv,
		source, []*os.File{workspaceHandle}, compileArgs...,
	)
	if err != nil {
		return result, fmt.Errorf("pinned Lean separate compile command failed: %w", err)
	}
	if len(compileOut) != 0 {
		return result, fmt.Errorf("pinned Lean separate compile emitted stdout: %s", strings.TrimSpace(string(compileOut)))
	}
	if len(compileErrOut) != 0 {
		return result, fmt.Errorf("pinned Lean separate compile emitted stderr: %s", strings.TrimSpace(string(compileErrOut)))
	}
	if err := validatePinnedLeanWorkspaceIdentity(workspace, workspaceHandle); err != nil {
		return result, err
	}
	if err := requirePinnedLeanDirectoryEntries(workspaceHandle, artifactName); err != nil {
		return result, err
	}
	artifact, identity, err := openPinnedLeanCompiledArtifact(parentDirPath, artifactName)
	if err != nil {
		return result, err
	}
	defer func() {
		if err := artifact.Close(); err != nil && retErr == nil {
			retErr = fmt.Errorf("close compiled Lean artifact: %w", err)
			result = pinnedLeanResult{}
		}
	}()

	// This is the complete audit input: one import of the separately compiled
	// module and exactly one column-zero #print axioms command per closure entry.
	// In particular, caller source bytes are not present in this invocation.
	var auditModule bytes.Buffer
	fmt.Fprintf(&auditModule, "import %s\n", pinnedLeanCompiledModule)
	for _, name := range closure {
		fmt.Fprintf(&auditModule, "#print axioms %s\n", name)
	}
	auditSource := auditModule.Bytes()
	if err := validateLeanAuditModule(auditSource, pinnedLeanCompiledModule, closure); err != nil {
		return result, fmt.Errorf("invalid runner-generated Lean audit module: %w", err)
	}
	if err := checkPinnedLeanCompiledArtifact(parentDirPath, artifactName, identity); err != nil {
		return result, err
	}
	// Stock Lean must resolve an import through a directory pathname. The
	// /proc/self/fd directory handle removes workspace-path replacement races;
	// a same-UID process can still rename an individual entry in an open
	// directory. That same-UID trusted-test-process boundary is unavoidable with
	// this CLI, so the artifact is opened no-follow and its device/inode/content
	// identity is checked immediately before and after audit; any observed IO,
	// replacement, output, or exit failure closes the result. This is not a
	// production security boundary or verification claim.
	auditOut, auditErrOut, err := runManifestCommandWithIdentityIO(
		commandContext, leanPath, &leanIdentity, parentDirPath, leanEnv,
		auditSource, []*os.File{workspaceHandle}, "--stdin",
	)
	if err != nil {
		return result, fmt.Errorf("pinned Lean import audit command failed: %w", err)
	}
	if len(auditErrOut) != 0 {
		return result, fmt.Errorf("pinned Lean import audit emitted stderr: %s", strings.TrimSpace(string(auditErrOut)))
	}
	if err := validatePinnedLeanWorkspaceIdentity(workspace, workspaceHandle); err != nil {
		return result, err
	}
	if err := requirePinnedLeanDirectoryEntries(workspaceHandle, artifactName); err != nil {
		return result, err
	}
	if err := checkPinnedLeanCompiledArtifact(parentDirPath, artifactName, identity); err != nil {
		return result, err
	}
	axioms, err := parseLeanAxiomReport(auditOut, closure)
	if err != nil {
		return result, fmt.Errorf("invalid pinned Lean import audit closure report: %w", err)
	}
	return pinnedLeanResult{Stdout: auditOut, Stderr: auditErrOut, Axioms: axioms}, nil
}

func (runner pinnedLeanRunner) handleInputSupported() bool {
	if runner.handleSupportOverride != nil {
		return runner.handleSupportOverride()
	}
	return manifestProcessSupported && manifestHandleExecutionSupported && manifestFileNoFollowSupported
}

// runPinnedLean is a small private convenience wrapper for focused mechanics
// tests. It makes no production verification or TCB claim.
func runPinnedLean(ctx context.Context, tools *manifestLockedTools, parent string, source []byte, closure []string, timeout time.Duration) (pinnedLeanResult, error) {
	return (pinnedLeanRunner{tools: tools, timeout: timeout}).Run(ctx, parent, source, closure)
}

func validatePinnedLeanEnvironment(env []string) error {
	toolchain := ""
	count := 0
	for _, entry := range env {
		if strings.HasPrefix(entry, "ELAN_TOOLCHAIN=") {
			count++
			toolchain = strings.TrimPrefix(entry, "ELAN_TOOLCHAIN=")
		}
	}
	if count != 1 || toolchain != PinnedLeanToolchain {
		return fmt.Errorf("locked Lean environment must contain exactly one pinned ELAN_TOOLCHAIN=%s", PinnedLeanToolchain)
	}
	return nil
}

func utf8ValidLeanSource(source []byte) bool {
	if !utf8.Valid(source) {
		return false
	}
	for _, b := range source {
		if b == 0 || b == '\r' {
			return false
		}
	}
	return true
}

func rejectExistingAxiomCommands(source []byte) error {
	// This deliberately conservative lexical check is not a Lean parser. Any
	// #print token is rejected, including indented, tabbed, or malformed forms;
	// Lean compilation must receive no caller-supplied reporting commands.
	for lineNumber, line := range strings.Split(string(source), "\n") {
		if bytes.Contains([]byte(line), []byte("#print")) {
			return fmt.Errorf("Lean proof source line %d contains a caller-supplied #print command", lineNumber+1)
		}
	}
	return nil
}

func validatePinnedLeanWorkspaceIdentity(workspace string, handle *os.File) error {
	handleInfo, err := handle.Stat()
	if err != nil {
		return fmt.Errorf("inspect private Lean workspace handle: %w", err)
	}
	if !handleInfo.IsDir() || handleInfo.Mode().Perm() != 0o700 {
		return fmt.Errorf("private Lean workspace handle is not a mode-0700 directory")
	}
	pathInfo, err := os.Lstat(workspace)
	if err != nil {
		return fmt.Errorf("inspect private Lean workspace pathname: %w", err)
	}
	if !pathInfo.IsDir() || pathInfo.Mode()&os.ModeSymlink != 0 || !os.SameFile(pathInfo, handleInfo) {
		return fmt.Errorf("private Lean workspace pathname identity changed")
	}
	return nil
}

func requirePinnedLeanDirectoryEntries(handle *os.File, want string) error {
	if _, err := handle.Seek(0, io.SeekStart); err != nil {
		return fmt.Errorf("rewind private Lean workspace directory: %w", err)
	}
	names, err := handle.Readdirnames(0)
	if err != nil {
		return fmt.Errorf("list private Lean workspace through handle: %w", err)
	}
	if len(names) != 1 || names[0] != want {
		return fmt.Errorf("private Lean workspace contains %q, want only compiled artifact %q", names, want)
	}
	return nil
}

func openPinnedLeanCompiledArtifact(parentDirPath, name string) (*os.File, pinnedLeanArtifactIdentity, error) {
	path := parentDirPath + "/" + name
	file, err := openManifestFileNoFollow(path)
	if err != nil {
		return nil, pinnedLeanArtifactIdentity{}, fmt.Errorf("open compiled Lean artifact without following links: %w", err)
	}
	identity, err := pinnedLeanArtifactIdentityFromHandle(file)
	if err != nil {
		_ = file.Close()
		return nil, pinnedLeanArtifactIdentity{}, err
	}
	return file, identity, nil
}

func pinnedLeanArtifactIdentityFromHandle(file *os.File) (pinnedLeanArtifactIdentity, error) {
	var identity pinnedLeanArtifactIdentity
	before, err := file.Stat()
	if err != nil {
		return identity, fmt.Errorf("inspect compiled Lean artifact handle: %w", err)
	}
	if !before.Mode().IsRegular() || before.Size() == 0 {
		return identity, fmt.Errorf("compiled Lean artifact is not a nonempty regular file")
	}
	hash := sha256.New()
	if _, err := io.Copy(hash, file); err != nil {
		return identity, fmt.Errorf("hash compiled Lean artifact handle: %w", err)
	}
	after, err := file.Stat()
	if err != nil {
		return identity, fmt.Errorf("reinspect compiled Lean artifact handle: %w", err)
	}
	if !os.SameFile(before, after) || before.Size() != after.Size() || !before.ModTime().Equal(after.ModTime()) {
		return identity, fmt.Errorf("compiled Lean artifact changed while being hashed")
	}
	copy(identity.digest[:], hash.Sum(nil))
	identity.info = before
	return identity, nil
}

func checkPinnedLeanCompiledArtifact(parentDirPath, name string, expected pinnedLeanArtifactIdentity) error {
	currentFile, current, err := openPinnedLeanCompiledArtifact(parentDirPath, name)
	if err != nil {
		return err
	}
	closeErr := currentFile.Close()
	if closeErr != nil {
		return fmt.Errorf("close current compiled Lean artifact: %w", closeErr)
	}
	if !os.SameFile(expected.info, current.info) || expected.digest != current.digest {
		return fmt.Errorf("compiled Lean artifact device/inode or content identity changed")
	}
	return nil
}
