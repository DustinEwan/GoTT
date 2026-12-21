//go:build !linux

// Synthetic fixture — mechanics only; not production verification
package leanbridge

import (
	"context"
	"errors"
	"os"
	"testing"
	"time"
)

// Execution, timeout, and mechanics tests are Linux-only. This test instead
// proves the actual non-Linux guard fails closed before tool validation,
// workspace creation, process execution, or timeout handling.
func TestSyntheticPinnedLeanNonLinuxUnsupportedBeforeExecution(t *testing.T) {
	parent := t.TempDir()
	_, err := runPinnedLean(context.Background(), nil, parent, nil, []string{"Spec.Theorem"}, time.Nanosecond)
	if !errors.Is(err, ErrUnsupported) {
		t.Fatalf("non-Linux error = %v, want ErrUnsupported", err)
	}
	if errors.Is(err, context.DeadlineExceeded) {
		t.Fatalf("non-Linux guard was mistaken for a timeout: %v", err)
	}
	entries, readErr := os.ReadDir(parent)
	if readErr != nil {
		t.Fatal(readErr)
	}
	if len(entries) != 0 {
		t.Fatalf("non-Linux guard created workspace entries: %v", entries)
	}
}
