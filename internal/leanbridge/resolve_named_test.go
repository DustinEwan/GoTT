// Synthetic fixture — mechanics only; not production verification
//
// This file exercises resolver mechanics only. Any synthetic domain, declaration,
// manifest, or entrypoint is not authoritative microPi metadata.
package leanbridge

import (
	"reflect"
	"testing"
	"unsafe"

	"go/types"
)

// These declarations are synthetic resolver fixtures for named and aliased
// type comparison. They are not production entrypoints or authoritative metadata.
type resolveTestNamedInt int

type resolveTestNamedString string

type resolveTestNamedBool bool

type resolveTestNamedUnsafePointer unsafe.Pointer

type resolveTestOtherNamedInt int

type resolveTestNamedStruct struct {
	Value int
}

type resolveTestIntAlias = int

type resolveTestNamedIntAlias = resolveTestNamedInt

type resolveTestNamedIntAliasChain = resolveTestNamedIntAlias

type resolveTestNamedStructAlias = resolveTestNamedStruct

type resolveTestUnnamedIntAlias = int

type resolveTestUnnamedStructAlias = struct {
	Value int
}

type resolveTestUnnamedFuncAlias = func(int)

type resolveTestNamedSlice []int

type resolveTestNamedMap map[string]int

type resolveTestNamedArray [2]int

type resolveTestNamedPointer *int

type resolveTestNamedChan chan int

type resolveTestNamedFunc func(int)

type resolveTestNestedNamed struct {
	Scalar   resolveTestNamedInt
	Alias    resolveTestNamedIntAlias
	Struct   resolveTestNamedStruct
	Slice    []resolveTestNamedInt
	Map      map[string]resolveTestNamedInt
	Pointer  *resolveTestNamedInt
	Array    [2]resolveTestNamedInt
	Chan     chan resolveTestNamedInt
	Function func(resolveTestNamedInt) resolveTestNamedString
	Repeated resolveTestNamedStruct
}

func resolveTestDefinedIntIdentity(value resolveTestNamedInt) resolveTestNamedInt {
	return value
}

func resolveTestDefinedIntAliasIdentity(value resolveTestNamedIntAlias) resolveTestNamedIntAlias {
	return value
}

func resolveTestIntAliasIdentity(value resolveTestIntAlias) resolveTestIntAlias {
	return value
}

func resolveTestNestedNamedIdentity(value resolveTestNestedNamed) resolveTestNestedNamed {
	return value
}

const resolveTestNamedTypeSource = `package leanbridge

type resolveTestNamedInt int

type resolveTestNamedString string

type resolveTestNamedBool bool

type resolveTestOtherNamedInt int

type resolveTestNamedStruct struct {
	Value int
}

type resolveTestIntAlias = int

type resolveTestNamedIntAlias = resolveTestNamedInt

type resolveTestNamedIntAliasChain = resolveTestNamedIntAlias

type resolveTestNamedStructAlias = resolveTestNamedStruct

type resolveTestUnnamedIntAlias = int

type resolveTestUnnamedStructAlias = struct {
	Value int
}

type resolveTestUnnamedFuncAlias = func(int)

type resolveTestNamedSlice []int

type resolveTestNamedMap map[string]int

type resolveTestNamedArray [2]int

type resolveTestNamedPointer *int

type resolveTestNamedChan chan int

type resolveTestNamedFunc func(int)

type resolveTestNestedNamed struct {
	Scalar   resolveTestNamedInt
	Alias    resolveTestNamedIntAlias
	Struct   resolveTestNamedStruct
	Slice    []resolveTestNamedInt
	Map      map[string]resolveTestNamedInt
	Pointer  *resolveTestNamedInt
	Array    [2]resolveTestNamedInt
	Chan     chan resolveTestNamedInt
	Function func(resolveTestNamedInt) resolveTestNamedString
	Repeated resolveTestNamedStruct
}

func resolveTestDefinedIntIdentity(value resolveTestNamedInt) resolveTestNamedInt { return value }

func resolveTestDefinedIntAliasIdentity(value resolveTestNamedIntAlias) resolveTestNamedIntAlias { return value }

func resolveTestIntAliasIdentity(value resolveTestIntAlias) resolveTestIntAlias { return value }

func resolveTestNestedNamedIdentity(value resolveTestNestedNamed) resolveTestNestedNamed { return value }

func resolveTestPositiveProbe(
	definedInt resolveTestNamedInt,
	definedString resolveTestNamedString,
	definedBool resolveTestNamedBool,
	namedIntAlias resolveTestNamedIntAlias,
	namedIntAliasChain resolveTestNamedIntAliasChain,
	intAlias resolveTestIntAlias,
	namedStruct resolveTestNamedStruct,
	namedSlice resolveTestNamedSlice,
	namedMap resolveTestNamedMap,
	namedArray resolveTestNamedArray,
	namedPointer resolveTestNamedPointer,
	namedChan resolveTestNamedChan,
	namedFunc resolveTestNamedFunc,
	namedStructAlias resolveTestNamedStructAlias,
	unnamedStructAlias resolveTestUnnamedStructAlias,
	unnamedFuncAlias resolveTestUnnamedFuncAlias,
	nestedNamed resolveTestNestedNamed,
) {}

func resolveTestNegativeProbe(
	unnamedInt int,
	unnamedStruct struct{ Value int },
	unnamedSlice []int,
	unnamedMap map[string]int,
	unnamedArray [2]int,
	unnamedPointer *int,
	unnamedChan chan int,
	unnamedFunc func(int),
	unnamedIntAlias resolveTestUnnamedIntAlias,
	unnamedStructAlias resolveTestUnnamedStructAlias,
	unnamedFuncAlias resolveTestUnnamedFuncAlias,
	otherNamedInt resolveTestOtherNamedInt,
) {}
`

func resolveTestNamedReflectType[T any]() reflect.Type {
	return reflect.TypeOf((*T)(nil)).Elem()
}

func resolveTestParameters(t *testing.T, source, functionName string) map[string]types.Type {
	t.Helper()
	signature := resolveTestSignature(t, source, functionName)
	parameters := make(map[string]types.Type, signature.Params().Len())
	for index := 0; index < signature.Params().Len(); index++ {
		parameter := signature.Params().At(index)
		if parameter == nil || parameter.Name() == "" {
			t.Fatalf("synthetic parameter %d has no name", index)
		}
		if _, exists := parameters[parameter.Name()]; exists {
			t.Fatalf("duplicate synthetic parameter %q", parameter.Name())
		}
		parameters[parameter.Name()] = parameter.Type()
	}
	return parameters
}

// Synthetic fixture — defined scalar types, aliases, named composites, and
// nested acyclic types must compare successfully without weakening identity.
func TestResolveFunctionSyntheticFixtureNamedAndAliasedTypes(t *testing.T) {
	parameters := resolveTestParameters(t, resolveTestNamedTypeSource, "resolveTestPositiveProbe")
	for _, test := range []struct {
		name      string
		parameter string
		reflected reflect.Type
	}{
		{name: "defined int", parameter: "definedInt", reflected: resolveTestNamedReflectType[resolveTestNamedInt]()},
		{name: "defined string", parameter: "definedString", reflected: resolveTestNamedReflectType[resolveTestNamedString]()},
		{name: "defined bool", parameter: "definedBool", reflected: resolveTestNamedReflectType[resolveTestNamedBool]()},
		{name: "alias to defined int", parameter: "namedIntAlias", reflected: resolveTestNamedReflectType[resolveTestNamedInt]()},
		{name: "alias chain to defined int", parameter: "namedIntAliasChain", reflected: resolveTestNamedReflectType[resolveTestNamedInt]()},
		{name: "alias to unnamed int", parameter: "intAlias", reflected: resolveTestNamedReflectType[int]()},
		{name: "named struct", parameter: "namedStruct", reflected: resolveTestNamedReflectType[resolveTestNamedStruct]()},
		{name: "named slice", parameter: "namedSlice", reflected: resolveTestNamedReflectType[resolveTestNamedSlice]()},
		{name: "named map", parameter: "namedMap", reflected: resolveTestNamedReflectType[resolveTestNamedMap]()},
		{name: "named array", parameter: "namedArray", reflected: resolveTestNamedReflectType[resolveTestNamedArray]()},
		{name: "named pointer", parameter: "namedPointer", reflected: resolveTestNamedReflectType[resolveTestNamedPointer]()},
		{name: "named channel", parameter: "namedChan", reflected: resolveTestNamedReflectType[resolveTestNamedChan]()},
		{name: "named function", parameter: "namedFunc", reflected: resolveTestNamedReflectType[resolveTestNamedFunc]()},
		{name: "alias to named struct", parameter: "namedStructAlias", reflected: resolveTestNamedReflectType[resolveTestNamedStruct]()},
		{name: "alias to unnamed struct", parameter: "unnamedStructAlias", reflected: resolveTestNamedReflectType[struct{ Value int }]()},
		{name: "alias to unnamed function", parameter: "unnamedFuncAlias", reflected: resolveTestNamedReflectType[func(int)]()},
		{name: "nested named and aliased types", parameter: "nestedNamed", reflected: resolveTestNamedReflectType[resolveTestNestedNamed]()},
	} {
		t.Run(test.name, func(t *testing.T) {
			goType := parameters[test.parameter]
			if goType == nil {
				t.Fatalf("synthetic parameter %q is missing", test.parameter)
			}
			if got := reflectTypeMatches(test.reflected, goType); !got {
				t.Fatalf("reflectTypeMatches(%v, %v) = false, want true", test.reflected, goType)
			}
		})
	}

	signature := resolveTestSignature(t, resolveTestNamedTypeSource, "resolveTestNestedNamedIdentity")
	if got := reflectSignatureMatches(reflect.TypeOf(resolveTestNestedNamedIdentity), signature); !got {
		t.Fatal("reflectSignatureMatches() = false for nested named signature")
	}
}

// Synthetic fixture — a defined type is not identical to an unnamed type with
// the same underlying shape, including through an alias or function signature.
func TestResolveFunctionSyntheticFixtureRejectsNamedUnnamedMismatch(t *testing.T) {
	parameters := resolveTestParameters(t, resolveTestNamedTypeSource, "resolveTestNegativeProbe")
	for _, test := range []struct {
		name      string
		parameter string
		reflected reflect.Type
	}{
		{name: "defined int versus int", parameter: "unnamedInt", reflected: resolveTestNamedReflectType[resolveTestNamedInt]()},
		{name: "defined struct versus struct", parameter: "unnamedStruct", reflected: resolveTestNamedReflectType[resolveTestNamedStruct]()},
		{name: "defined slice versus slice", parameter: "unnamedSlice", reflected: resolveTestNamedReflectType[resolveTestNamedSlice]()},
		{name: "defined map versus map", parameter: "unnamedMap", reflected: resolveTestNamedReflectType[resolveTestNamedMap]()},
		{name: "defined array versus array", parameter: "unnamedArray", reflected: resolveTestNamedReflectType[resolveTestNamedArray]()},
		{name: "defined pointer versus pointer", parameter: "unnamedPointer", reflected: resolveTestNamedReflectType[resolveTestNamedPointer]()},
		{name: "defined channel versus channel", parameter: "unnamedChan", reflected: resolveTestNamedReflectType[resolveTestNamedChan]()},
		{name: "defined function versus function", parameter: "unnamedFunc", reflected: resolveTestNamedReflectType[resolveTestNamedFunc]()},
		{name: "defined int versus unnamed int alias", parameter: "unnamedIntAlias", reflected: resolveTestNamedReflectType[resolveTestNamedInt]()},
		{name: "defined struct versus unnamed struct alias", parameter: "unnamedStructAlias", reflected: resolveTestNamedReflectType[resolveTestNamedStruct]()},
		{name: "defined function versus unnamed function alias", parameter: "unnamedFuncAlias", reflected: resolveTestNamedReflectType[resolveTestNamedFunc]()},
		{name: "different named identity", parameter: "otherNamedInt", reflected: resolveTestNamedReflectType[resolveTestNamedInt]()},
	} {
		t.Run(test.name, func(t *testing.T) {
			goType := parameters[test.parameter]
			if goType == nil {
				t.Fatalf("synthetic parameter %q is missing", test.parameter)
			}
			if got := reflectTypeMatches(test.reflected, goType); got {
				t.Fatalf("reflectTypeMatches(%v, %v) = true, want false", test.reflected, goType)
			}
		})
	}
}

// Synthetic fixture — unsafe.Pointer is a basic go/types type despite its
// package-qualified reflect identity; a defined type with the same underlying
// pointer kind must still retain its distinct named identity.
func TestResolveFunctionSyntheticFixtureUnsafePointerBasicIdentity(t *testing.T) {
	basic := types.Typ[types.UnsafePointer]
	if got := reflectTypeMatches(resolveTestNamedReflectType[unsafe.Pointer](), basic); !got {
		t.Fatal("reflectTypeMatches(unsafe.Pointer, types.UnsafePointer) = false")
	}
	if got := reflectTypeMatches(resolveTestNamedReflectType[resolveTestNamedUnsafePointer](), basic); got {
		t.Fatal("reflectTypeMatches(defined unsafe pointer, types.UnsafePointer) = true")
	}
}

// Synthetic fixture — the public resolver accepts supported defined scalar and
// alias signatures; these are supplementary engineering checks, not proofs.
func TestResolveFunctionSyntheticFixtureDefinedScalarAndAliases(t *testing.T) {
	for _, test := range []struct {
		name     string
		value    any
		wantName string
	}{
		{name: "defined int", value: resolveTestDefinedIntIdentity, wantName: "resolveTestDefinedIntIdentity"},
		{name: "alias to defined int", value: resolveTestDefinedIntAliasIdentity, wantName: "resolveTestDefinedIntAliasIdentity"},
		{name: "alias to int", value: resolveTestIntAliasIdentity, wantName: "resolveTestIntAliasIdentity"},
	} {
		t.Run(test.name, func(t *testing.T) {
			resolved, err := ResolveFunction(test.value)
			if err != nil {
				t.Fatalf("ResolveFunction(%s) error = %v", test.name, err)
			}
			if resolved.IR.Name != test.wantName {
				t.Fatalf("resolved IR name = %q, want %q", resolved.IR.Name, test.wantName)
			}
		})
	}
}
