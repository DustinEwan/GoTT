package leanlower

import (
	"fmt"
	"sort"
	"strings"

	"github.com/DustinEwan/GoTT/internal/gosem"
)

type typeGen struct {
	mod        *gosem.Module
	byID       map[gosem.TypeID]*gosem.TypeDef
	declIDs    []gosem.TypeID // all named/struct declarations (non-builtin, non-anonymous composite)
	short      map[gosem.TypeID]string
	full       map[gosem.TypeID]string
	fields     map[gosem.TypeID][]string // struct/short decl -> Lean field names
	declOfType map[gosem.TypeID]gosem.TypeID
}

func newTypeGen(mod *gosem.Module) (*typeGen, error) {
	tg := &typeGen{
		mod:        mod,
		byID:       make(map[gosem.TypeID]*gosem.TypeDef, len(mod.Types)),
		short:      make(map[gosem.TypeID]string),
		full:       make(map[gosem.TypeID]string),
		fields:     make(map[gosem.TypeID][]string),
		declOfType: make(map[gosem.TypeID]gosem.TypeID),
	}
	for i := range mod.Types {
		d := &mod.Types[i]
		if d.ID == "" {
			return nil, unsupportedf("type with empty ID")
		}
		if tg.byID[d.ID] != nil {
			return nil, unsupportedf("duplicate type ID %q", d.ID)
		}
		tg.byID[d.ID] = d
	}
	// Check that all referenced types exist. Validate already does this, but
	// leanlower must also fail closed on manually assembled modules.
	for _, d := range mod.Types {
		switch d.Kind {
		case gosem.KindBool, gosem.KindString:
		case gosem.KindInt:
			if d.IntWidth != 64 {
				return nil, unsupportedf("unsupported integer width %d in type %s", d.IntWidth, d.ID)
			}
		case gosem.KindNamed:
			if tg.byID[d.Underlying] == nil {
				return nil, unsupportedf("type %s has unknown underlying %s", d.ID, d.Underlying)
			}
		case gosem.KindStruct:
			for _, f := range d.Fields {
				if tg.byID[f.Type] == nil {
					return nil, unsupportedf("struct %s field %s has unknown type %s", d.ID, f.Name, f.Type)
				}
			}
		case gosem.KindPointer, gosem.KindSlice:
			if tg.byID[d.Elem] == nil {
				return nil, unsupportedf("type %s has unknown element %s", d.ID, d.Elem)
			}
		case gosem.KindMap:
			if tg.byID[d.Key] == nil || tg.byID[d.Elem] == nil {
				return nil, unsupportedf("map type %s has unknown key/element", d.ID)
			}
		default:
			return nil, unsupportedf("type %s has unsupported kind %q", d.ID, d.Kind)
		}
	}

	// Named declarations are only named structs and named aliases. Builtins and
	// anonymous pointer/slice/map nodes are represented structurally in Lean.
	usedTypeNames := map[string]gosem.TypeID{}
	for _, d := range mod.Types {
		if d.Kind != gosem.KindStruct && d.Kind != gosem.KindNamed {
			continue
		}
		base := packageBaseFromPath(d.Package)
		if base == "" {
			base = packageBaseFromName(mod.Package.Name)
		}
		short := base + pascalIdent(d.Name)
		if prev, exists := usedTypeNames[short]; exists {
			return nil, unsupportedf("generated Lean type name collision %q for %s and %s", short, prev, d.ID)
		}
		usedTypeNames[short] = d.ID
		tg.declIDs = append(tg.declIDs, d.ID)
		tg.short[d.ID] = short
		tg.full[d.ID] = TypesNamespace + "." + short
	}
	sort.Slice(tg.declIDs, func(i, j int) bool { return tg.declIDs[i] < tg.declIDs[j] })

	// Deterministic field names and mapping from struct TypeID to declaration.
	for _, id := range tg.declIDs {
		d := tg.byID[id]
		if d.Kind != gosem.KindStruct {
			continue
		}
		used := map[string]bool{}
		names := make([]string, len(d.Fields))
		for i, f := range d.Fields {
			names[i] = sanitizeFieldName(f.Name, used)
		}
		tg.fields[id] = names
		tg.declOfType[id] = id
	}
	// Named aliases may alias structs; keep a map from any type to the struct
	// declaration reached through named aliases.
	for _, id := range tg.declIDs {
		cur := id
		seen := map[gosem.TypeID]bool{}
		for {
			if seen[cur] {
				break
			}
			seen[cur] = true
			d := tg.byID[cur]
			if d == nil {
				break
			}
			if d.Kind == gosem.KindStruct {
				tg.declOfType[id] = cur
				break
			}
			if d.Kind != gosem.KindNamed {
				break
			}
			cur = d.Underlying
		}
	}
	return tg, nil
}

func (tg *typeGen) typeExpr(id gosem.TypeID) (string, error) {
	d := tg.byID[id]
	if d == nil {
		return "", unsupportedf("unknown type %s", id)
	}
	switch d.Kind {
	case gosem.KindBool:
		return "Bool", nil
	case gosem.KindInt:
		return "GoTT.Runtime.GoInt64", nil
	case gosem.KindString:
		return "GoTT.Runtime.GoString", nil
	case gosem.KindPointer:
		elem, err := tg.typeExpr(d.Elem)
		if err != nil {
			return "", err
		}
		return "(Option " + elem + ")", nil
	case gosem.KindSlice:
		elem, err := tg.typeExpr(d.Elem)
		if err != nil {
			return "", err
		}
		return "(GoTT.Runtime.GoSlice " + elem + ")", nil
	case gosem.KindMap:
		key, err := tg.typeExpr(d.Key)
		if err != nil {
			return "", err
		}
		val, err := tg.typeExpr(d.Elem)
		if err != nil {
			return "", err
		}
		return "(GoTT.Runtime.GoMap " + key + " " + val + ")", nil
	case gosem.KindStruct, gosem.KindNamed:
		name := tg.full[id]
		if name == "" {
			return "", unsupportedf("type %s has no generated Lean name", id)
		}
		return name, nil
	default:
		return "", unsupportedf("type %s has unsupported kind %q", id, d.Kind)
	}
}

func (tg *typeGen) underlyingType(id gosem.TypeID) (gosem.TypeID, error) {
	seen := map[gosem.TypeID]bool{}
	cur := id
	for {
		if seen[cur] {
			return "", unsupportedf("cyclic type alias at %s", cur)
		}
		seen[cur] = true
		d := tg.byID[cur]
		if d == nil {
			return "", unsupportedf("unknown type %s", id)
		}
		if d.Kind == gosem.KindNamed {
			cur = d.Underlying
			continue
		}
		return cur, nil
	}
}

func (tg *typeGen) underlyingDef(id gosem.TypeID) (*gosem.TypeDef, error) {
	u, err := tg.underlyingType(id)
	if err != nil {
		return nil, err
	}
	return tg.byID[u], nil
}

func (tg *typeGen) structFields(typeID gosem.TypeID) (gosem.TypeID, *gosem.TypeDef, []string, error) {
	d := tg.byID[typeID]
	if d == nil {
		return "", nil, nil, unsupportedf("unknown type %s", typeID)
	}
	cur := typeID
	seen := map[gosem.TypeID]bool{}
	var structID gosem.TypeID
	for {
		if seen[cur] {
			return "", nil, nil, unsupportedf("cyclic named type %s", typeID)
		}
		seen[cur] = true
		def := tg.byID[cur]
		if def == nil {
			return "", nil, nil, unsupportedf("unknown type %s", cur)
		}
		if def.Kind == gosem.KindStruct {
			structID = cur
			break
		}
		if def.Kind != gosem.KindNamed {
			return "", nil, nil, unsupportedf("type %s is not a struct", typeID)
		}
		cur = def.Underlying
	}
	sd := tg.byID[structID]
	return structID, sd, tg.fields[structID], nil
}

func (tg *typeGen) zeroExpr(id gosem.TypeID) (string, error) {
	d := tg.byID[id]
	if d == nil {
		return "", unsupportedf("unknown type %s", id)
	}
	switch d.Kind {
	case gosem.KindBool:
		return "false", nil
	case gosem.KindInt:
		return "(GoTT.Runtime.GoInt64.ofInt 0)", nil
	case gosem.KindString:
		return "([] : GoTT.Runtime.GoString)", nil
	case gosem.KindPointer:
		elem, err := tg.typeExpr(d.Elem)
		if err != nil {
			return "", err
		}
		return fmt.Sprintf("(none : Option (%s))", elem), nil
	case gosem.KindSlice:
		elem, err := tg.typeExpr(d.Elem)
		if err != nil {
			return "", err
		}
		return fmt.Sprintf("(GoTT.Runtime.GoSlice.nil : GoTT.Runtime.GoSlice %s)", elem), nil
	case gosem.KindMap:
		key, err := tg.typeExpr(d.Key)
		if err != nil {
			return "", err
		}
		val, err := tg.typeExpr(d.Elem)
		if err != nil {
			return "", err
		}
		return fmt.Sprintf("(GoTT.Runtime.GoMap.nil : GoTT.Runtime.GoMap %s %s)", key, val), nil
	case gosem.KindStruct:
		structID, sd, names, err := tg.structFields(id)
		if err != nil {
			return "", err
		}
		typ, err := tg.typeExpr(structID)
		if err != nil {
			return "", err
		}
		if len(sd.Fields) == 0 {
			return fmt.Sprintf("(%s.mk)", typ), nil
		}
		parts := make([]string, len(sd.Fields))
		for i, f := range sd.Fields {
			z, err := tg.zeroExpr(f.Type)
			if err != nil {
				return "", err
			}
			parts[i] = names[i] + " := " + z
		}
		return fmt.Sprintf("({ %s } : %s)", strings.Join(parts, ", "), typ), nil
	case gosem.KindNamed:
		return tg.zeroExpr(d.Underlying)
	default:
		return "", unsupportedf("cannot construct zero value for type %s", id)
	}
}

// structFieldInfo returns the Lean field name and type for a struct value.
func (tg *typeGen) structFieldInfo(typeID gosem.TypeID, index int) (string, gosem.TypeID, error) {
	_, sd, names, err := tg.structFields(typeID)
	if err != nil {
		return "", "", err
	}
	if index < 0 || index >= len(sd.Fields) {
		return "", "", unsupportedf("field index %d out of range for %s", index, typeID)
	}
	return names[index], sd.Fields[index].Type, nil
}

// collectDeclRefs adds named/struct declaration IDs referenced by typeID.
func (tg *typeGen) collectDeclRefs(id gosem.TypeID, out map[gosem.TypeID]bool, seen map[gosem.TypeID]bool) {
	if seen[id] {
		return
	}
	seen[id] = true
	d := tg.byID[id]
	if d == nil {
		return
	}
	switch d.Kind {
	case gosem.KindStruct, gosem.KindNamed:
		out[id] = true
	case gosem.KindPointer, gosem.KindSlice:
		tg.collectDeclRefs(d.Elem, out, seen)
	case gosem.KindMap:
		tg.collectDeclRefs(d.Key, out, seen)
		tg.collectDeclRefs(d.Elem, out, seen)
	}
}

func (tg *typeGen) dependencies(decl gosem.TypeID) []gosem.TypeID {
	refs := map[gosem.TypeID]bool{}
	d := tg.byID[decl]
	if d == nil {
		return nil
	}
	seen := map[gosem.TypeID]bool{}
	switch d.Kind {
	case gosem.KindStruct:
		for _, f := range d.Fields {
			tg.collectDeclRefs(f.Type, refs, seen)
		}
	case gosem.KindNamed:
		tg.collectDeclRefs(d.Underlying, refs, seen)
	}
	delete(refs, decl)
	out := make([]gosem.TypeID, 0, len(refs))
	for id := range refs {
		out = append(out, id)
	}
	sort.Slice(out, func(i, j int) bool { return out[i] < out[j] })
	return out
}

type typeSCC struct {
	id    int
	nodes []gosem.TypeID
	deps  []int
}

func (tg *typeGen) sccs() ([]typeSCC, error) {
	nodes := append([]gosem.TypeID(nil), tg.declIDs...)
	index := 0
	indices := map[gosem.TypeID]int{}
	low := map[gosem.TypeID]int{}
	onStack := map[gosem.TypeID]bool{}
	var stack []gosem.TypeID
	var comps [][]gosem.TypeID
	var strong func(gosem.TypeID)
	strong = func(v gosem.TypeID) {
		indices[v] = index
		low[v] = index
		index++
		stack = append(stack, v)
		onStack[v] = true
		for _, w := range tg.dependencies(v) {
			if _, ok := indices[w]; !ok {
				strong(w)
				if low[w] < low[v] {
					low[v] = low[w]
				}
			} else if onStack[w] {
				if indices[w] < low[v] {
					low[v] = indices[w]
				}
			}
		}
		if low[v] == indices[v] {
			var comp []gosem.TypeID
			for {
				w := stack[len(stack)-1]
				stack = stack[:len(stack)-1]
				onStack[w] = false
				comp = append(comp, w)
				if w == v {
					break
				}
			}
			sort.Slice(comp, func(i, j int) bool { return comp[i] < comp[j] })
			comps = append(comps, comp)
		}
	}
	for _, n := range nodes {
		if _, ok := indices[n]; !ok {
			strong(n)
		}
	}
	sort.Slice(comps, func(i, j int) bool { return comps[i][0] < comps[j][0] })
	compsByNode := map[gosem.TypeID]int{}
	scs := make([]typeSCC, len(comps))
	for i, c := range comps {
		scs[i] = typeSCC{id: i, nodes: c}
		for _, n := range c {
			compsByNode[n] = i
		}
	}
	for i, c := range comps {
		depSet := map[int]bool{}
		for _, n := range c {
			for _, dep := range tg.dependencies(n) {
				ci, ok := compsByNode[dep]
				if !ok {
					return nil, unsupportedf("internal type dependency missing")
				}
				if ci != i {
					depSet[ci] = true
				}
			}
		}
		for ci := range depSet {
			scs[i].deps = append(scs[i].deps, ci)
		}
		sort.Ints(scs[i].deps)
	}
	return scs, nil
}

func (tg *typeGen) emitDecl(id gosem.TypeID, indent string) (string, error) {
	d := tg.byID[id]
	if d == nil {
		return "", unsupportedf("unknown declaration type %s", id)
	}
	switch d.Kind {
	case gosem.KindNamed:
		u, err := tg.typeExpr(d.Underlying)
		if err != nil {
			return "", err
		}
		return fmt.Sprintf("%sabbrev %s := %s\n", indent, tg.short[id], u), nil
	case gosem.KindStruct:
		names, ok := tg.fields[id]
		if !ok {
			return "", unsupportedf("missing field names for %s", id)
		}
		var b strings.Builder
		b.WriteString(indent + "structure " + tg.short[id] + " where\n")
		for i, f := range d.Fields {
			typ, err := tg.typeExpr(f.Type)
			if err != nil {
				return "", err
			}
			b.WriteString(indent + "  " + names[i] + " : " + typ + "\n")
		}
		return b.String(), nil
	default:
		return "", unsupportedf("internal: non-declaration %s", id)
	}
}

func (tg *typeGen) orderedSCCs() ([]typeSCC, error) {
	scs, err := tg.sccs()
	if err != nil {
		return nil, err
	}
	// Deterministic dependency-first order. DFS over SCC ids in declaration order.
	state := make([]int, len(scs))
	var order []int
	var visit func(int) error
	visit = func(i int) error {
		switch state[i] {
		case 1:
			return unsupportedf("cycle in type SCC condensation")
		case 2:
			return nil
		}
		state[i] = 1
		for _, dep := range scs[i].deps {
			if err := visit(dep); err != nil {
				return err
			}
		}
		state[i] = 2
		order = append(order, i)
		return nil
	}
	for i := range scs {
		if err := visit(i); err != nil {
			return nil, err
		}
	}
	out := make([]typeSCC, 0, len(order))
	for _, i := range order {
		out = append(out, scs[i])
	}
	return out, nil
}

// buildTypesModule emits GoTTGenerated.Types including the entry input struct.
// It returns the source and the generated input fields.
func (tg *typeGen) buildTypesModule(entry *gosem.Function, entryShort, inputShort string) (string, []InputField, error) {
	ordered, err := tg.orderedSCCs()
	if err != nil {
		return "", nil, err
	}
	// Detect input-type collision with generated declarations.
	for _, id := range tg.declIDs {
		if tg.short[id] == inputShort {
			return "", nil, unsupportedf("generated entry input type %q collides with type %s", inputShort, id)
		}
	}
	inputFull := TypesNamespace + "." + inputShort
	if len(entry.Params) > 0 {
		_ = inputFull
	}
	var b strings.Builder
	b.WriteString("import GoTTRuntime\n\n")
	b.WriteString("namespace " + TypesNamespace + "\n\n")
	for _, comp := range ordered {
		if len(comp.nodes) == 1 {
			id := comp.nodes[0]
			decl, err := tg.emitDecl(id, "")
			if err != nil {
				return "", nil, err
			}
			b.WriteString(decl)
			b.WriteString("\n")
			continue
		}
		for _, id := range comp.nodes {
			if tg.byID[id].Kind != gosem.KindStruct {
				return "", nil, unsupportedf("mutually recursive type SCC includes non-struct type %s", id)
			}
		}
		b.WriteString("mutual\n")
		for _, id := range comp.nodes {
			decl, err := tg.emitDecl(id, "  ")
			if err != nil {
				return "", nil, err
			}
			b.WriteString(decl)
		}
		b.WriteString("end\n\n")
	}

	used := map[string]bool{}
	fields := make([]InputField, len(entry.Params))
	b.WriteString("structure " + inputShort + " where\n")
	for i, p := range entry.Params {
		typ, err := tg.typeExpr(p.Type)
		if err != nil {
			return "", nil, err
		}
		fieldName := sanitizeFieldName(p.Name, used)
		fields[i] = InputField{
			ParamIndex: i,
			ParamName:  p.Name,
			FieldName:  fieldName,
			Type:       typ,
			Receiver:   p.Receiver,
		}
		b.WriteString("  " + fieldName + " : " + typ + "\n")
	}
	b.WriteString("\nend " + TypesNamespace + "\n")
	return b.String(), fields, nil
}
