// Synthetic fixture — mechanics only; not production verification
//
// This file exercises resolver mechanics only. Any synthetic domain, declaration,
// manifest, or entrypoint is not authoritative microPi metadata.
package leanbridge

import (
	"errors"
	"reflect"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/guard"
)

// The helpers in this file are synthetic resolver fixtures. They exercise
// identity and fail-closed mechanics only; they are not production proof
// fixtures or persistent function registries.
func resolveTestUnique(value int) int { return value + 1 }

func resolveTestCaptured(value int) int { return value + 2 }

type resolveTestReceiver struct{}

func (resolveTestReceiver) method(value int) int { return value + 3 }

func resolveTestGeneric[T any](value T) T { return value }

func resolveTestCall(value int) int { return resolveTestUnique(value) }

func resolveTestLoop(value int) int {
	for value > 0 {
		value--
	}
	return value
}

func resolveTestString(value string) string { return value }

func init() {}

// TestResolveFunctionProductionSource covers the non-test package load path
// using an existing small branch function, without adding a fixture registry.
func TestResolveFunctionProductionSource(t *testing.T) {
	resolved, err := ResolveFunction(guard.Allow)
	if err != nil {
		t.Fatalf("ResolveFunction(guard.Allow) error = %v", err)
	}
	if resolved.IR.Name != "Allow" || resolved.IR.PackagePath != "github.com/DustinEwan/GoTT/examples/guard" {
		t.Fatalf("resolved production identity = %q/%q", resolved.IR.PackagePath, resolved.IR.Name)
	}
}

// Synthetic fixture — unique source identity and extraction.
func TestResolveFunctionSyntheticFixtureUnique(t *testing.T) {
	resolved, err := ResolveFunction(resolveTestUnique)
	if err != nil {
		t.Fatalf("ResolveFunction(unique) error = %v", err)
	}
	if resolved == nil || resolved.Package == nil || resolved.Function == nil || resolved.IR == nil {
		t.Fatalf("ResolveFunction(unique) returned incomplete result: %#v", resolved)
	}
	if resolved.IR.Name != "resolveTestUnique" || resolved.IR.PackagePath == "" {
		t.Fatalf("resolved IR identity = %q/%q", resolved.IR.PackagePath, resolved.IR.Name)
	}
	if resolved.Function.Object() == nil || resolved.Function.Synthetic != "" {
		t.Fatalf("resolved SSA function is not a source object: %#v", resolved.Function)
	}
	if resolved.IR.Source.SHA256 == ([32]byte{}) {
		t.Fatal("resolved IR has no source hash")
	}
}

// Synthetic fixture — a captured package-level function value remains the
// same implementation, rather than becoming a closure.
func TestResolveFunctionSyntheticFixtureCapturedValue(t *testing.T) {
	captured := resolveTestCaptured
	resolved, err := ResolveFunction(captured)
	if err != nil {
		t.Fatalf("ResolveFunction(captured package function) error = %v", err)
	}
	if resolved.IR.Name != "resolveTestCaptured" {
		t.Fatalf("resolved IR name = %q", resolved.IR.Name)
	}
}

// Synthetic fixture — invalid values and non-package function forms fail
// closed, including closures and both method-value forms.
func TestResolveFunctionSyntheticFixtureRejectsInvalidValues(t *testing.T) {
	offset := 7
	capturingClosure := func(value int) int { return value + offset }
	nonCapturingClosure := func(value int) int { return value }
	var nilFunction func(int) int
	tests := []struct {
		name  string
		value any
	}{
		{name: "nil", value: nil},
		{name: "non-function", value: 42},
		{name: "typed nil", value: nilFunction},
		{name: "capturing closure", value: capturingClosure},
		{name: "non-capturing closure", value: nonCapturingClosure},
		{name: "method expression", value: resolveTestReceiver.method},
		{name: "bound method", value: (resolveTestReceiver{}).method},
		{name: "generic instantiation", value: resolveTestGeneric[int]},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			resolved, err := ResolveFunction(test.value)
			if err == nil || resolved != nil {
				t.Fatalf("ResolveFunction(%s) = (%#v, %v), want nil and error", test.name, resolved, err)
			}
			if !errors.Is(err, ErrFunctionResolution) {
				t.Fatalf("ResolveFunction(%s) error = %v, want ErrFunctionResolution", test.name, err)
			}
		})
	}
}

// Synthetic fixture — unsupported operations, types, and looping CFGs are not
// accepted merely because the runtime symbol has a source declaration.
func TestResolveFunctionSyntheticFixtureRejectsUnsupportedImplementations(t *testing.T) {
	for _, test := range []struct {
		name  string
		value any
		want  string
	}{
		{name: "call", value: resolveTestCall},
		{name: "loop", value: resolveTestLoop, want: "cycle"},
		{name: "string signature", value: resolveTestString},
	} {
		t.Run(test.name, func(t *testing.T) {
			resolved, err := ResolveFunction(test.value)
			if err == nil || resolved != nil {
				t.Fatalf("ResolveFunction(%s) = (%#v, %v), want nil and error", test.name, resolved, err)
			}
			if !errors.Is(err, ErrFunctionResolution) {
				t.Fatalf("ResolveFunction(%s) error = %v, want ErrFunctionResolution", test.name, err)
			}
			if test.want != "" && !strings.Contains(err.Error(), test.want) {
				t.Fatalf("ResolveFunction(%s) error = %v, want it to mention %q", test.name, err, test.want)
			}
		})
	}
}

// Synthetic fixture — loading the same source identity twice must not select
// one of two SSA candidates nondeterministically.
func TestResolveFunctionSyntheticFixtureAmbiguousCandidates(t *testing.T) {
	identity, err := identifyFunction(resolveTestUnique)
	if err != nil {
		t.Fatal(err)
	}
	loaded, err := loadRuntimePackages(identity)
	if err != nil {
		t.Fatal(err)
	}
	first, err := buildFunctionCandidates(loaded)
	if err != nil {
		t.Fatal(err)
	}
	second, err := buildFunctionCandidates(loaded)
	if err != nil {
		t.Fatal(err)
	}
	_, err = selectFunctionCandidate(append(first, second...), identity)
	if err == nil || !strings.Contains(err.Error(), "ambiguous") {
		t.Fatalf("ambiguous candidate error = %v", err)
	}
}

// Synthetic fixture — init declarations are not entrypoint implementations.
func TestResolveFunctionSyntheticFixtureRejectsInit(t *testing.T) {
	identity, err := identifyFunction(resolveTestUnique)
	if err != nil {
		t.Fatal(err)
	}
	loaded, err := loadRuntimePackages(identity)
	if err != nil {
		t.Fatal(err)
	}
	candidates, err := buildFunctionCandidates(loaded)
	if err != nil {
		t.Fatal(err)
	}
	for _, candidate := range candidates {
		if candidate.object == nil || candidate.object.Name() != "init" || candidate.function.Name() == "init" {
			continue
		}
		initIdentity := identity
		initIdentity.name = candidate.object.FullName()
		initIdentity.valueType = reflect.TypeOf(func() {})
		if err := validateFunctionCandidate(&candidate, initIdentity); err == nil {
			t.Fatal("validateFunctionCandidate accepted a declared init function")
		}
		return
	}
	t.Fatal("no declared init SSA candidate found")
}

// Synthetic fixture — a non-entry PC is rejected before source loading.
func TestResolveFunctionSyntheticFixtureRejectsPCAnomaly(t *testing.T) {
	identity, err := identifyFunction(resolveTestUnique)
	if err != nil {
		t.Fatal(err)
	}
	if _, err := identifyFunctionPC(identity.pc+1, identity.valueType); err == nil {
		t.Fatal("identifyFunctionPC accepted a non-entry PC")
	}
}
