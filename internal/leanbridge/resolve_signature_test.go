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
)

// These declarations are synthetic resolver fixtures for acyclic signature
// comparison. They are not production entrypoints or authoritative metadata.
type resolveTestAcyclicNamedFunction func(int) bool

type resolveTestAcyclicFunctionAlias = func(int) bool

type resolveTestAcyclicNamedFunctionAlias = resolveTestAcyclicNamedFunction

type resolveTestAcyclicFunctionContainer struct {
	Pointer    *func(int) bool
	Map        map[string]resolveTestAcyclicNamedFunction
	Alias      resolveTestAcyclicFunctionAlias
	NamedAlias resolveTestAcyclicNamedFunctionAlias
}

func resolveTestUnnamedAcyclicFunctionSignature(value func(int) bool) {}

func resolveTestNamedAcyclicFunctionSignature(value resolveTestAcyclicNamedFunction) {}

func resolveTestAliasedAcyclicFunctionSignature(value resolveTestAcyclicFunctionAlias) {}

func resolveTestNestedAcyclicFunctionSignature(value resolveTestAcyclicFunctionContainer) {}

// Recursive function, channel, and alias graphs are deliberately unsupported
// and must fail closed rather than exhausting the goroutine stack.
type resolveTestRecursiveFunction func(resolveTestRecursiveFunction)

type resolveTestRecursiveFunctionAlias = resolveTestRecursiveFunction

func resolveTestRecursiveFunctionSignature(value resolveTestRecursiveFunction) {}

func resolveTestRecursiveFunctionAliasSignature(value resolveTestRecursiveFunctionAlias) {}

type resolveTestRecursiveChannel chan resolveTestRecursiveChannel

type resolveTestRecursiveChannelAlias = resolveTestRecursiveChannel

func resolveTestRecursiveChannelSignature(value resolveTestRecursiveChannel) {}

func resolveTestRecursiveChannelAliasSignature(value resolveTestRecursiveChannelAlias) {}

const resolveTestAcyclicSignatureSource = `package leanbridge

type resolveTestAcyclicNamedFunction func(int) bool

type resolveTestAcyclicFunctionAlias = func(int) bool

type resolveTestAcyclicNamedFunctionAlias = resolveTestAcyclicNamedFunction

type resolveTestAcyclicFunctionContainer struct {
	Pointer    *func(int) bool
	Map        map[string]resolveTestAcyclicNamedFunction
	Alias      resolveTestAcyclicFunctionAlias
	NamedAlias resolveTestAcyclicNamedFunctionAlias
}

func resolveTestUnnamedAcyclicFunctionSignature(value func(int) bool) {}

func resolveTestNamedAcyclicFunctionSignature(value resolveTestAcyclicNamedFunction) {}

func resolveTestAliasedAcyclicFunctionSignature(value resolveTestAcyclicFunctionAlias) {}

func resolveTestNestedAcyclicFunctionSignature(value resolveTestAcyclicFunctionContainer) {}
`

const resolveTestRecursiveSignatureSource = `package leanbridge

type resolveTestRecursiveFunction func(resolveTestRecursiveFunction)

type resolveTestRecursiveFunctionAlias = resolveTestRecursiveFunction

func resolveTestRecursiveFunctionSignature(value resolveTestRecursiveFunction) {}

func resolveTestRecursiveFunctionAliasSignature(value resolveTestRecursiveFunctionAlias) {}

type resolveTestRecursiveChannel chan resolveTestRecursiveChannel

type resolveTestRecursiveChannelAlias = resolveTestRecursiveChannel

func resolveTestRecursiveChannelSignature(value resolveTestRecursiveChannel) {}

func resolveTestRecursiveChannelAliasSignature(value resolveTestRecursiveChannelAlias) {}
`

// Synthetic fixture — acyclic function signatures, including aliases and
// nested composite types, must not be mistaken for recursive type graphs.
func TestResolveFunctionSyntheticFixtureAcyclicFunctionSignatures(t *testing.T) {
	for _, test := range []struct {
		name         string
		functionName string
		value        any
	}{
		{
			name:         "unnamed function",
			functionName: "resolveTestUnnamedAcyclicFunctionSignature",
			value:        resolveTestUnnamedAcyclicFunctionSignature,
		},
		{
			name:         "named function",
			functionName: "resolveTestNamedAcyclicFunctionSignature",
			value:        resolveTestNamedAcyclicFunctionSignature,
		},
		{
			name:         "alias to unnamed function",
			functionName: "resolveTestAliasedAcyclicFunctionSignature",
			value:        resolveTestAliasedAcyclicFunctionSignature,
		},
		{
			name:         "nested pointer map struct and aliases",
			functionName: "resolveTestNestedAcyclicFunctionSignature",
			value:        resolveTestNestedAcyclicFunctionSignature,
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			signature := resolveTestSignature(t, resolveTestAcyclicSignatureSource, test.functionName)
			if got := reflectSignatureMatches(reflect.TypeOf(test.value), signature); !got {
				t.Fatal("reflectSignatureMatches() = false, want true for acyclic function signature")
			}
		})
	}
}

// Synthetic fixture — recursive function, channel, and alias graphs must be
// rejected by signature comparison itself, not merely by later extraction.
func TestResolveFunctionSyntheticFixtureRecursiveFunctionChannelAliases(t *testing.T) {
	for _, test := range []struct {
		name         string
		functionName string
		value        any
	}{
		{
			name:         "recursive function",
			functionName: "resolveTestRecursiveFunctionSignature",
			value:        resolveTestRecursiveFunctionSignature,
		},
		{
			name:         "recursive channel",
			functionName: "resolveTestRecursiveChannelSignature",
			value:        resolveTestRecursiveChannelSignature,
		},
		{
			name:         "recursive function alias parameter",
			functionName: "resolveTestRecursiveFunctionAliasSignature",
			value:        resolveTestRecursiveFunctionAliasSignature,
		},
		{
			name:         "recursive channel alias parameter",
			functionName: "resolveTestRecursiveChannelAliasSignature",
			value:        resolveTestRecursiveChannelAliasSignature,
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			signature := resolveTestSignature(t, resolveTestRecursiveSignatureSource, test.functionName)
			if got := reflectSignatureMatches(reflect.TypeOf(test.value), signature); got {
				t.Fatal("reflectSignatureMatches() = true, want false for recursive signature")
			}
			resolved, err := ResolveFunction(test.value)
			if err == nil || resolved != nil {
				t.Fatalf("ResolveFunction(%s) = (%#v, %v), want nil and error", test.name, resolved, err)
			}
			if !errors.Is(err, ErrFunctionResolution) {
				t.Fatalf("ResolveFunction(%s) error = %v, want ErrFunctionResolution", test.name, err)
			}
			if !strings.Contains(err.Error(), "runtime function value type") {
				t.Fatalf("ResolveFunction(%s) error = %v, want signature matching to fail closed", test.name, err)
			}
		})
	}
}
