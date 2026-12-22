package gosem

import (
	"fmt"
	"go/types"
	"runtime"
	"sort"
)

// typeRegistry builds the deterministic reachable Go type graph.
type typeRegistry struct {
	sizes    types.Sizes
	defs     map[TypeID]*TypeDef
	byType   map[types.Type]TypeID
	order    []TypeID
	imp      map[TypeID]bool
	checking bool
}

func newTypeRegistry() *typeRegistry {
	sizes := types.SizesFor("gc", runtime.GOARCH)
	if sizes == nil {
		sizes = types.SizesFor("gc", "amd64")
	}
	return &typeRegistry{
		sizes:  sizes,
		defs:   make(map[TypeID]*TypeDef),
		byType: make(map[types.Type]TypeID),
		imp:    map[TypeID]bool{},
	}
}

func (r *typeRegistry) register(t types.Type) (TypeID, error) {
	if t == nil {
		return "", unsupportedf(SourcePos{}, "nil Go type")
	}
	t = types.Unalias(t)
	if id, ok := r.byType[t]; ok {
		return id, nil
	}
	switch tt := t.(type) {
	case *types.Basic:
		return r.registerBasic(tt)
	case *types.Named:
		return r.registerNamed(tt)
	case *types.Pointer:
		elem, err := r.register(tt.Elem())
		if err != nil {
			return "", err
		}
		if r.referenceLike(elem, map[TypeID]bool{}) {
			return "", unsupportedf(SourcePos{}, "pointers to pointer/slice/map types are unsupported (aliasing)")
		}
		id := TypeID("pointer(" + string(elem) + ")")
		return r.addDef(&TypeDef{ID: id, Kind: KindPointer, Elem: elem}, t)
	case *types.Slice:
		elem, err := r.register(tt.Elem())
		if err != nil {
			return "", err
		}
		id := TypeID("slice(" + string(elem) + ")")
		return r.addDef(&TypeDef{ID: id, Kind: KindSlice, Elem: elem}, t)
	case *types.Map:
		key, err := r.register(tt.Key())
		if err != nil {
			return "", err
		}
		elem, err := r.register(tt.Elem())
		if err != nil {
			return "", err
		}
		if !r.supportedMapKey(key, map[TypeID]bool{}) {
			return "", unsupportedf(SourcePos{}, "map key type %s is unsupported; only bool, string, and signed 64-bit named/basic keys are supported", key)
		}
		id := TypeID("map(" + string(key) + "," + string(elem) + ")")
		return r.addDef(&TypeDef{ID: id, Kind: KindMap, Key: key, Elem: elem}, t)
	case *types.Struct:
		return "", unsupportedf(SourcePos{}, "anonymous struct types are unsupported")
	case *types.Array:
		return "", unsupportedf(SourcePos{}, "array types are unsupported")
	case *types.Interface:
		return "", unsupportedf(SourcePos{}, "interface types are unsupported")
	case *types.Signature:
		return "", unsupportedf(SourcePos{}, "function types and closures are unsupported")
	case *types.Chan:
		return "", unsupportedf(SourcePos{}, "channel types are unsupported")
	case *types.TypeParam:
		return "", unsupportedf(SourcePos{}, "generic type parameters are unsupported")
	default:
		return "", unsupportedf(SourcePos{}, "unsupported Go type %s", types.TypeString(t, nil))
	}
}

func (r *typeRegistry) addDef(def *TypeDef, t types.Type) (TypeID, error) {
	if existing, ok := r.defs[def.ID]; ok {
		r.byType[t] = def.ID
		return existing.ID, nil
	}
	r.defs[def.ID] = def
	r.byType[t] = def.ID
	r.order = append(r.order, def.ID)
	return def.ID, nil
}

func (r *typeRegistry) registerBasic(t *types.Basic) (TypeID, error) {
	switch t.Kind() {
	case types.Bool:
		return r.addDef(&TypeDef{ID: TypeBool, Kind: KindBool}, t)
	case types.String:
		return r.addDef(&TypeDef{ID: TypeString, Kind: KindString}, t)
	case types.Int, types.Int64:
		if size := r.sizes.Sizeof(t); size != 8 {
			return "", unsupportedf(SourcePos{}, "integer type %s has width %d; only 64-bit signed integers are supported", t, size*8)
		}
		return r.addDef(&TypeDef{ID: TypeInt64, Kind: KindInt, IntWidth: 64}, t)
	case types.Int8, types.Int16, types.Int32, types.Uint, types.Uint8, types.Uint16,
		types.Uint32, types.Uint64, types.Uintptr, types.Float32, types.Float64,
		types.Complex64, types.Complex128, types.UnsafePointer:
		return "", unsupportedf(SourcePos{}, "type %s is unsupported; only bool, string, and signed 64-bit integers are supported", t)
	default:
		return "", unsupportedf(SourcePos{}, "basic type %s is unsupported", t)
	}
}

func (r *typeRegistry) registerNamed(t *types.Named) (TypeID, error) {
	if t.TypeParams() != nil && t.TypeParams().Len() > 0 {
		return "", unsupportedf(SourcePos{}, "generic named type %s is unsupported", t.Obj().Name())
	}
	obj := t.Obj()
	if obj == nil || obj.Pkg() == nil {
		return "", unsupportedf(SourcePos{}, "named type without package identity is unsupported")
	}
	pkg := obj.Pkg().Path()
	if pkg == "" {
		return "", unsupportedf(SourcePos{}, "named type %s has empty package path", obj.Name())
	}
	id := TypeID("named:" + pkg + "." + obj.Name())
	if existing, ok := r.byType[t]; ok {
		return existing, nil
	}
	r.byType[t] = id

	underlying := types.Unalias(t.Underlying())
	def := &TypeDef{ID: id}
	r.defs[id] = def
	r.order = append(r.order, id)

	switch u := underlying.(type) {
	case *types.Basic:
		underID, err := r.registerBasic(u)
		if err != nil {
			return "", err
		}
		def.Kind = KindNamed
		def.Name = obj.Name()
		def.Package = pkg
		def.Underlying = underID
	case *types.Struct:
		def.Kind = KindStruct
		def.Name = obj.Name()
		def.Package = pkg
		for i := 0; i < u.NumFields(); i++ {
			field := u.Field(i)
			ft, err := r.register(field.Type())
			if err != nil {
				return "", err
			}
			def.Fields = append(def.Fields, Field{Name: field.Name(), Type: ft})
		}
	case *types.Slice, *types.Map, *types.Pointer:
		underID, err := r.register(underlying)
		if err != nil {
			return "", err
		}
		def.Kind = KindNamed
		def.Name = obj.Name()
		def.Package = pkg
		def.Underlying = underID
	default:
		return "", unsupportedf(SourcePos{}, "named type %s has unsupported underlying type %s", obj.Name(), types.TypeString(underlying, nil))
	}
	return id, nil
}

func (r *typeRegistry) referenceLike(id TypeID, seen map[TypeID]bool) bool {
	if seen[id] {
		return false
	}
	seen[id] = true
	def := r.defs[id]
	if def == nil {
		return false
	}
	switch def.Kind {
	case KindPointer, KindSlice, KindMap:
		return true
	case KindNamed:
		return r.referenceLike(def.Underlying, seen)
	default:
		return false
	}
}

func (r *typeRegistry) supportedMapKey(id TypeID, seen map[TypeID]bool) bool {
	if seen[id] {
		return false
	}
	seen[id] = true
	def := r.defs[id]
	if def == nil {
		return false
	}
	switch def.Kind {
	case KindBool, KindString, KindInt:
		return true
	case KindNamed:
		return r.supportedMapKey(def.Underlying, seen)
	default:
		return false
	}
}

// checkCycles rejects recursive aliases while allowing recursion through named
// structures (Lean structures/inductives support recursive occurrences under
// Option and container types).
func (r *typeRegistry) checkCycles() error {
	const (
		white = 0
		gray  = 1
		black = 2
	)
	color := make(map[TypeID]int, len(r.defs))
	var visit func(TypeID, []TypeID) error
	visit = func(id TypeID, stack []TypeID) error {
		if color[id] == gray {
			// Allow the cycle if it passes through a named struct definition;
			// such recursion is represented by Lean structural inductives.
			start := -1
			for i, sid := range stack {
				if sid == id {
					start = i
					break
				}
			}
			if start >= 0 {
				for _, sid := range stack[start:] {
					if def := r.defs[sid]; def != nil && def.Kind == KindStruct {
						return nil
					}
				}
			}
			return unsupportedf(SourcePos{}, "recursive type graph involving %s is unsupported", id)
		}
		if color[id] == black {
			return nil
		}
		color[id] = gray
		stack = append(stack, id)
		def := r.defs[id]
		if def != nil {
			edges := make([]TypeID, 0, 2+len(def.Fields))
			if def.Underlying != "" {
				edges = append(edges, def.Underlying)
			}
			if def.Elem != "" {
				edges = append(edges, def.Elem)
			}
			if def.Key != "" {
				edges = append(edges, def.Key)
			}
			for _, f := range def.Fields {
				edges = append(edges, f.Type)
			}
			for _, next := range edges {
				if err := visit(next, stack); err != nil {
					return err
				}
			}
		}
		color[id] = black
		return nil
	}
	ids := make([]TypeID, 0, len(r.defs))
	for id := range r.defs {
		ids = append(ids, id)
	}
	sort.Slice(ids, func(i, j int) bool { return ids[i] < ids[j] })
	for _, id := range ids {
		if err := visit(id, nil); err != nil {
			return err
		}
	}
	return nil
}

func (r *typeRegistry) sortedDefs() []TypeDef {
	ids := make([]TypeID, 0, len(r.defs))
	for id := range r.defs {
		ids = append(ids, id)
	}
	sort.Slice(ids, func(i, j int) bool { return ids[i] < ids[j] })
	out := make([]TypeDef, 0, len(ids))
	for _, id := range ids {
		def := *r.defs[id]
		def.Fields = append([]Field(nil), def.Fields...)
		out = append(out, def)
	}
	return out
}

func (r *typeRegistry) def(id TypeID) *TypeDef {
	return r.defs[id]
}

func (r *typeRegistry) mustBuiltin(id TypeID) bool {
	switch id {
	case TypeBool, TypeInt64, TypeString:
		return true
	default:
		return false
	}
}

// underlying unwraps named types to their primitive/composite shape.
func (r *typeRegistry) underlying(id TypeID) (*TypeDef, error) {
	seen := map[TypeID]bool{}
	for {
		if seen[id] {
			return nil, fmt.Errorf("gosem: cyclic named type %s", id)
		}
		seen[id] = true
		def := r.defs[id]
		if def == nil {
			return nil, fmt.Errorf("gosem: unknown type %s", id)
		}
		if def.Kind == KindNamed {
			id = def.Underlying
			continue
		}
		return def, nil
	}
}

func (r *typeRegistry) isInteger(id TypeID) bool {
	def, err := r.underlying(id)
	return err == nil && def.Kind == KindInt
}

func (r *typeRegistry) isBool(id TypeID) bool {
	def, err := r.underlying(id)
	return err == nil && def.Kind == KindBool
}

func (r *typeRegistry) isString(id TypeID) bool {
	def, err := r.underlying(id)
	return err == nil && def.Kind == KindString
}

func (r *typeRegistry) isStruct(id TypeID) bool {
	def, err := r.underlying(id)
	return err == nil && def.Kind == KindStruct
}

func (r *typeRegistry) isPointer(id TypeID) bool {
	def, err := r.underlying(id)
	return err == nil && def.Kind == KindPointer
}

func (r *typeRegistry) isSlice(id TypeID) bool {
	def, err := r.underlying(id)
	return err == nil && def.Kind == KindSlice
}

func (r *typeRegistry) isMap(id TypeID) bool {
	def, err := r.underlying(id)
	return err == nil && def.Kind == KindMap
}
