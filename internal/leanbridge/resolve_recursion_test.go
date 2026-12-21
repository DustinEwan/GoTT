// Synthetic fixture — mechanics only; not production verification
//
// This file exercises resolver mechanics only. Any synthetic domain, declaration,
// manifest, or entrypoint is not authoritative microPi metadata.
package leanbridge

import (
	"errors"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"reflect"
	"testing"
)

// These declarations are synthetic resolver fixtures. In particular, the
// recursive types are deliberately unsupported and must fail closed.
type resolveTestRecursiveNode struct {
	Next *resolveTestRecursiveNode
}

func resolveTestRecursiveStruct(value resolveTestRecursiveNode) resolveTestRecursiveNode {
	return value
}

type resolveTestRecursiveSlice []resolveTestRecursiveSlice

func resolveTestRecursiveSliceSignature(value resolveTestRecursiveSlice) resolveTestRecursiveSlice {
	return value
}

type resolveTestRecursiveMap map[string]resolveTestRecursiveMap

func resolveTestRecursiveMapSignature(value resolveTestRecursiveMap) resolveTestRecursiveMap {
	return value
}

type resolveTestNestedInner struct {
	Value int
}

type resolveTestNestedOuter struct {
	Inner    resolveTestNestedInner
	Repeated resolveTestNestedInner
	Pointer  *resolveTestNestedInner
	Slice    []resolveTestNestedInner
	Map      map[string]resolveTestNestedInner
}

func resolveTestNestedSignature(value resolveTestNestedOuter) resolveTestNestedOuter {
	return value
}

const resolveTestSignatureSource = `package leanbridge

type resolveTestRecursiveNode struct {
	Next *resolveTestRecursiveNode
}

func resolveTestRecursiveStruct(value resolveTestRecursiveNode) resolveTestRecursiveNode { return value }

type resolveTestRecursiveSlice []resolveTestRecursiveSlice

func resolveTestRecursiveSliceSignature(value resolveTestRecursiveSlice) resolveTestRecursiveSlice { return value }

type resolveTestRecursiveMap map[string]resolveTestRecursiveMap

func resolveTestRecursiveMapSignature(value resolveTestRecursiveMap) resolveTestRecursiveMap { return value }

type resolveTestNestedInner struct {
	Value int
}

type resolveTestNestedOuter struct {
	Inner    resolveTestNestedInner
	Repeated resolveTestNestedInner
	Pointer  *resolveTestNestedInner
	Slice    []resolveTestNestedInner
	Map      map[string]resolveTestNestedInner
}

func resolveTestNestedSignature(value resolveTestNestedOuter) resolveTestNestedOuter { return value }
`

// resolveTestSignature type-checks an independent synthetic source declaration
// with the same package path and type identities as the runtime fixture.
func resolveTestSignature(t *testing.T, source, functionName string) *types.Signature {
	t.Helper()
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "resolve_test_types.go", source, 0)
	if err != nil {
		t.Fatalf("parse synthetic signature source: %v", err)
	}
	pkg, err := new(types.Config).Check(
		"github.com/DustinEwan/GoTT/internal/leanbridge",
		fset,
		[]*ast.File{file},
		nil,
	)
	if err != nil {
		t.Fatalf("type-check synthetic signature source: %v", err)
	}
	object, ok := pkg.Scope().Lookup(functionName).(*types.Func)
	if !ok || object == nil {
		t.Fatalf("synthetic function %q has no go/types function object", functionName)
	}
	return object.Signature()
}

// Synthetic fixture — recursive type graphs are rejected without recursive
// comparison, while acyclic nested and repeated types still compare exactly.
func TestResolveFunctionSyntheticFixtureRecursiveSignatureComparison(t *testing.T) {
	for _, test := range []struct {
		name         string
		functionName string
		value        any
		want         bool
	}{
		{
			name:         "recursive struct pointer",
			functionName: "resolveTestRecursiveStruct",
			value:        resolveTestRecursiveStruct,
			want:         false,
		},
		{
			name:         "recursive slice",
			functionName: "resolveTestRecursiveSliceSignature",
			value:        resolveTestRecursiveSliceSignature,
			want:         false,
		},
		{
			name:         "recursive map",
			functionName: "resolveTestRecursiveMapSignature",
			value:        resolveTestRecursiveMapSignature,
			want:         false,
		},
		{
			name:         "ordinary nested and repeated types",
			functionName: "resolveTestNestedSignature",
			value:        resolveTestNestedSignature,
			want:         true,
		},
	} {
		t.Run(test.name, func(t *testing.T) {
			signature := resolveTestSignature(t, resolveTestSignatureSource, test.functionName)
			if got := reflectSignatureMatches(reflect.TypeOf(test.value), signature); got != test.want {
				t.Fatalf("reflectSignatureMatches() = %v, want %v", got, test.want)
			}
		})
	}
}

// Synthetic fixture — the public resolver fails closed with its sentinel error
// for each recursive signature instead of exhausting the stack.
func TestResolveFunctionSyntheticFixtureRejectsRecursiveSignatures(t *testing.T) {
	for _, test := range []struct {
		name  string
		value any
	}{
		{name: "recursive struct pointer", value: resolveTestRecursiveStruct},
		{name: "recursive slice", value: resolveTestRecursiveSliceSignature},
		{name: "recursive map", value: resolveTestRecursiveMapSignature},
	} {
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
