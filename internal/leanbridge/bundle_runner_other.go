//go:build !linux

package leanbridge

import (
	"context"

	"github.com/DustinEwan/GoTT/internal/leanbundle"
)

// newSecureBundleRunner always fails closed on non-Linux platforms. There is
// no DirectRunner or pathname-execution fallback for identity-bound bundle
// commands.
func newSecureBundleRunner(options bundleRunnerOptions) (*secureBundleRunner, *leanbridgeBundleTCB, error) {
	_ = options
	return nil, nil, secureBundleRunnerError("identity-bound workspace execution is supported only on Linux")
}

// Run always fails closed on non-Linux platforms.
func (r *secureBundleRunner) Run(ctx context.Context, command leanbundle.Command) (leanbundle.CommandResult, error) {
	_ = ctx
	_ = command
	return leanbundle.CommandResult{}, secureBundleRunnerError("identity-bound workspace execution is supported only on Linux")
}
