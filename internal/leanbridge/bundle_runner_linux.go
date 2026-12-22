//go:build linux

package leanbridge

import (
	"context"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"

	"github.com/DustinEwan/GoTT/internal/leanbundle"
)

// newSecureBundleRunner discovers and locks the pinned Lean toolchain from the
// current process environment, then returns a production leanbundle.Runner
// that executes every command through the identity-bound manifest process
// machinery on Linux. The returned TCB metadata describes the exact discovered
// executable identity and isolated execution binding.
func newSecureBundleRunner(options bundleRunnerOptions) (*secureBundleRunner, *leanbridgeBundleTCB, error) {
	if !manifestProcessSupported || !manifestHandleExecutionSupported || !manifestFileNoFollowSupported {
		return nil, nil, secureBundleRunnerError("identity-bound workspace execution is supported only on Linux")
	}
	if err := validateSecureBundlePinnedToolchainConstants(); err != nil {
		return nil, nil, err
	}
	if options.Timeout < 0 {
		return nil, nil, secureBundleRunnerError("timeout must not be negative")
	}
	timeout := options.Timeout
	if timeout == 0 {
		timeout = defaultSecureBundleRunnerTimeout
	}
	operations := entrypointRunnerOperationsForProduction()
	if options.operations != nil {
		operations = *options.operations
	}
	if operations.environ == nil || operations.safeElanHome == nil || operations.resolveExecutable == nil {
		return nil, nil, secureBundleRunnerError("incomplete toolchain discovery operations")
	}
	tools, err := entrypointLockedTools(operations)
	if err != nil {
		return nil, nil, secureBundleRunnerWrap("discover pinned Lean toolchain", err)
	}
	if tools == nil || tools.leanIdentity.info == nil {
		return nil, nil, secureBundleRunnerError("pinned toolchain discovery returned no executable identity")
	}
	if err := validateBundleCanonicalAbsolutePath(tools.lean, "pinned Lean executable"); err != nil {
		return nil, nil, secureBundleRunnerWrap("validate discovered Lean executable", err)
	}
	elanHome, ok := manifestEnvironmentValue(tools.env, "ELAN_HOME")
	if !ok || elanHome == "" {
		return nil, nil, secureBundleRunnerError("pinned toolchain discovery returned no ELAN_HOME")
	}
	checkedHome, err := manifestSafeElanHome(elanHome)
	if err != nil {
		return nil, nil, secureBundleRunnerWrap("validate discovered ELAN_HOME", err)
	}
	if checkedHome != elanHome {
		return nil, nil, secureBundleRunnerError("discovered ELAN_HOME %q is not canonical", elanHome)
	}
	digest := tools.leanIdentity.digest
	tcb := leanbridgeBundleTCB{
		Runner:               secureBundleRunnerName,
		LeanToolchain:        PinnedLeanToolchain,
		LeanExecutable:       tools.lean,
		LeanExecutableSHA256: hex.EncodeToString(digest[:]),
		ELANHome:             elanHome,
		WorkspaceBinding:     secureBundleWorkspaceBinding,
	}
	runner := &secureBundleRunner{
		tools:    tools,
		elanHome: elanHome,
		digest:   digest,
		timeout:  timeout,
		tcb:      tcb,
	}
	tcbCopy := tcb
	return runner, &tcbCopy, nil
}

// Run validates and adapts one leanbundle command into an identity-bound
// execution using the pinned executable handle and a no-follow mode-0700
// workspace root directory handle inherited as child fd 4. Caller PATH/HOME
// and other variables are never inherited; only the validated command
// environment reaches the child. The workspace root handle is closed and its
// identity is checked before and after every command, on every path.
func (r *secureBundleRunner) Run(ctx context.Context, command leanbundle.Command) (result leanbundle.CommandResult, retErr error) {
	if ctx == nil {
		return result, secureBundleRunnerError("received a nil context")
	}
	if !manifestProcessSupported || !manifestHandleExecutionSupported || !manifestFileNoFollowSupported {
		return result, secureBundleRunnerError("identity-bound workspace execution is supported only on Linux")
	}
	if r == nil || r.tools == nil || r.tools.leanIdentity.info == nil {
		return result, secureBundleRunnerError("runner is not initialized")
	}
	if err := validateSecureBundlePinnedToolchainConstants(); err != nil {
		return result, err
	}
	if r.timeout < 0 {
		return result, secureBundleRunnerError("timeout is negative")
	}

	// Snapshot caller values before validation so every validation and execution
	// step observes the same command bytes, arguments, environment, and identity.
	tools := *r.tools
	command.Args = append([]string(nil), command.Args...)
	command.Env = append([]string(nil), command.Env...)
	command.Stdin = append([]byte(nil), command.Stdin...)
	root := command.WorkspaceRoot

	plan, err := planSecureBundleCommand(command, tools.lean, r.elanHome)
	if err != nil {
		return result, secureBundleRunnerWrap("validate command", err)
	}
	timeout := r.timeout
	if timeout == 0 {
		timeout = defaultSecureBundleRunnerTimeout
	}
	if err := validateBundleWorkspaceRootPath(root); err != nil {
		return result, secureBundleRunnerWrap("validate workspace root", err)
	}

	handle, err := openManifestFileNoFollow(root)
	if err != nil {
		return result, secureBundleRunnerWrap("open workspace root without following links", err)
	}
	defer func() {
		if closeErr := handle.Close(); closeErr != nil {
			retErr = secureBundleWrapJoined(retErr, secureBundleRunnerWrap("close workspace root handle", closeErr))
			result = leanbundle.CommandResult{}
		}
	}()
	if err := validateBundleWorkspaceRootIdentity(root, handle); err != nil {
		return result, secureBundleRunnerWrap("validate workspace root identity", err)
	}

	// Linux installs ExtraFiles as descriptors 3 (executable) and 4 (workspace).
	// The parent directory descriptor is used for cmd.Dir because chdir happens
	// before descriptor remapping in the child; every child-visible pathname uses
	// /proc/self/fd/4 after exec.
	parentDir := fmt.Sprintf("/proc/self/fd/%d", handle.Fd())
	if plan.dirRelative != "." {
		parentDir += "/" + filepath.ToSlash(plan.dirRelative)
	}
	commandContext, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()

	stdout, stderr, runErr := runManifestCommandWithIdentityIO(
		commandContext, tools.lean, &tools.leanIdentity, parentDir, plan.childEnv,
		command.Stdin, []*os.File{handle}, plan.childArgs...,
	)

	afterErr := validateBundleWorkspaceRootIdentity(root, handle)
	if afterErr != nil {
		afterErr = secureBundleRunnerWrap("verify workspace root identity after command", afterErr)
	}
	var combined error
	if runErr != nil {
		combined = secureBundleRunnerWrap("execute Lean command", runErr)
	} else if commandContext.Err() != nil {
		combined = secureBundleRunnerWrap("execute Lean command context", commandContext.Err())
	}
	combined = secureBundleWrapJoined(combined, afterErr)
	if combined != nil {
		return leanbundle.CommandResult{}, combined
	}
	return leanbundle.CommandResult{
		Stdout: append([]byte(nil), stdout...),
		Stderr: append([]byte(nil), stderr...),
	}, nil
}
