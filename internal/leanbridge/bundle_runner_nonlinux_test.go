//go:build !linux

package leanbridge

import (
	"context"
	"errors"
	"testing"

	"github.com/DustinEwan/GoTT/internal/leanbundle"
)

func TestSecureBundleRunnerFailsClosedOnNonLinux(t *testing.T) {
	runner, tcb, err := newSecureBundleRunner(bundleRunnerOptions{})
	if err == nil || !errors.Is(err, ErrUnsupported) {
		t.Fatalf("newSecureBundleRunner error = %v, want ErrUnsupported", err)
	}
	if runner != nil || tcb != nil {
		t.Fatalf("newSecureBundleRunner returned non-nil runner=%v tcb=%v on non-Linux", runner, tcb)
	}
	if _, err := (&secureBundleRunner{}).Run(context.Background(), leanbundle.Command{}); err == nil || !errors.Is(err, ErrUnsupported) {
		t.Fatalf("Run error = %v, want ErrUnsupported", err)
	}
}
