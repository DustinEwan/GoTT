package leanlower

import (
	"fmt"
	"sort"
	"strings"

	"github.com/DustinEwan/GoTT/internal/gosem"
)

type generator struct {
	mod            *gosem.Module
	tg             *typeGen
	fnByID         map[string]*gosem.Function
	fnNames        map[string]string
	fnRecNames     map[string]string
	entryShort     string
	inputShortName string
	inputFields    []InputField
}

func (g *generator) resultType(results []gosem.TypeID) (string, error) {
	if len(results) == 0 {
		return "Unit", nil
	}
	if len(results) == 1 {
		return g.tg.typeExpr(results[0])
	}
	next, err := g.tg.typeExpr(results[len(results)-1])
	if err != nil {
		return "", err
	}
	prod := next
	for i := len(results) - 2; i >= 0; i-- {
		e, err := g.tg.typeExpr(results[i])
		if err != nil {
			return "", err
		}
		prod = "(Prod " + e + " " + prod + ")"
	}
	return prod, nil
}

func (g *generator) initialRecFuel(decExpr string) string {
	if decExpr == "" {
		decExpr = "(GoTT.Runtime.GoInt64.ofInt 0)"
	}
	return "(Nat.succ (Int.toNat (GoTT.Runtime.GoInt64.toInt (" + decExpr + "))))"
}

func (g *generator) loopInitialFuel(li *gosem.LoopInfo, boundExpr, indExpr string) (string, error) {
	if li == nil {
		return "", unsupportedf("nil loop info")
	}
	switch li.Compare {
	case gosem.OpLt:
		return "(Nat.succ (Int.toNat ((GoTT.Runtime.GoInt64.toInt (" + boundExpr + ")) - (GoTT.Runtime.GoInt64.toInt (" + indExpr + ")))))", nil
	case gosem.OpGt:
		return "(Nat.succ (Int.toNat ((GoTT.Runtime.GoInt64.toInt (" + indExpr + ")) - (GoTT.Runtime.GoInt64.toInt (" + boundExpr + ")))))", nil
	default:
		return "", unsupportedf("unsupported loop comparison %q", li.Compare)
	}
}

// Lower deterministically lowers a validated semantic module to Lean source
// for GoTTGenerated.Types and GoTTGenerated.Implementation.
func Lower(mod *gosem.Module) (*Result, error) {
	if mod == nil {
		return nil, unsupportedf("nil semantic module")
	}
	if err := mod.Validate(); err != nil {
		return nil, unsupportedf("invalid semantic module: %v", err)
	}
	tg, err := newTypeGen(mod)
	if err != nil {
		return nil, err
	}
	fnByID := make(map[string]*gosem.Function, len(mod.Functions))
	for i := range mod.Functions {
		f := &mod.Functions[i]
		if fnByID[f.ID] != nil {
			return nil, unsupportedf("duplicate function ID %q", f.ID)
		}
		fnByID[f.ID] = f
	}
	entry := fnByID[mod.Entry]
	if entry == nil {
		return nil, unsupportedf("entry function %q is missing", mod.Entry)
	}
	pkgBase := packageBaseFromPath(mod.Package.Path)
	if pkgBase == "" {
		pkgBase = packageBaseFromName(mod.Package.Name)
	}
	entryBase := pkgBase
	if entry.ReceiverType != "" {
		recv := strings.TrimPrefix(entry.ReceiverType, "*")
		entryBase += pascalIdent(recv)
	}
	entryShort := entryBase + pascalIdent(entry.Name)
	inputShort := entryShort + "Input"

	g := &generator{
		mod:            mod,
		tg:             tg,
		fnByID:         fnByID,
		fnNames:        make(map[string]string),
		fnRecNames:     make(map[string]string),
		entryShort:     entryShort,
		inputShortName: inputShort,
	}
	if err := g.assignNames(entryShort); err != nil {
		return nil, err
	}
	typesSrc, inputFields, err := tg.buildTypesModule(entry, entryShort, inputShort)
	if err != nil {
		return nil, err
	}
	g.inputFields = inputFields
	implSrc, err := g.buildImplementation(entry)
	if err != nil {
		return nil, err
	}
	entryResultType, err := g.resultType(entry.Results)
	if err != nil {
		return nil, err
	}
	entryFull := ImplementationNamespace + "." + entryShort
	inputFull := TypesNamespace + "." + inputShort
	typeNames := make(map[string]string, len(mod.Types))
	for _, d := range mod.Types {
		expr, err := tg.typeExpr(d.ID)
		if err != nil {
			return nil, err
		}
		typeNames[string(d.ID)] = expr
	}
	fnNames := make(map[string]string, len(g.fnNames))
	for id, n := range g.fnNames {
		fnNames[id] = ImplementationNamespace + "." + n
	}
	typesSHA := gosem.HashFileBytes([]byte(typesSrc))
	implSHA := gosem.HashFileBytes([]byte(implSrc))
	sourceHash, err := mod.Hash()
	if err != nil {
		return nil, err
	}
	meta := Metadata{
		Schema:                     Schema,
		SourceModuleHash:           sourceHash,
		Entry:                      entryFull,
		EntryName:                  entryShort,
		InputType:                  inputFull,
		InputTypeName:              inputShort,
		InputFields:                append([]InputField(nil), inputFields...),
		ResultType:                 entryResultType,
		FunctionNames:              fnNames,
		TypeNames:                  typeNames,
		TypesSourceSHA256:          typesSHA,
		ImplementationSourceSHA256: implSHA,
	}
	res := &Result{
		Types: Module{
			Name:   TypesModuleName,
			Source: typesSrc,
			SHA256: typesSHA,
		},
		Implementation: Module{
			Name:   ImplementationModule,
			Source: implSrc,
			SHA256: implSHA,
		},
		Entry:         entryFull,
		EntryName:     entryShort,
		InputType:     inputFull,
		InputTypeName: inputShort,
		InputFields:   append([]InputField(nil), inputFields...),
		ResultType:    entryResultType,
		Metadata:      meta,
	}
	return res, nil
}

func (g *generator) functionBaseName(f *gosem.Function) string {
	base := packageBaseFromPath(f.PackagePath)
	if base == "" {
		base = packageBaseFromName(g.mod.Package.Name)
	}
	if f.ReceiverType != "" {
		base += pascalIdent(strings.TrimPrefix(f.ReceiverType, "*"))
	}
	return base + pascalIdent(f.Name)
}

func (g *generator) assignNames(entryShort string) error {
	ids := make([]string, 0, len(g.mod.Functions))
	for id := range g.fnByID {
		ids = append(ids, id)
	}
	sort.Strings(ids)
	used := map[string]bool{}
	// Entry gets its derived name first.
	entryID := g.mod.Entry
	if prev, ok := g.fnNames[entryID]; ok {
		return unsupportedf("entry name already assigned (%q)", prev)
	}
	g.fnNames[entryID] = entryShort
	used[entryShort] = true
	for _, id := range ids {
		if id == entryID {
			continue
		}
		f := g.fnByID[id]
		base := g.functionBaseName(f)
		name := base
		if used[name] {
			for i := 2; ; i++ {
				cand := base + "_" + itoa(i)
				if !used[cand] {
					name = cand
					break
				}
			}
		}
		used[name] = true
		g.fnNames[id] = name
	}
	// Recursive helper names in deterministic ID order.
	for _, id := range ids {
		f := g.fnByID[id]
		if f.Recursion == nil {
			continue
		}
		base := g.fnNames[id] + "Rec"
		name := base
		if used[name] {
			for i := 2; ; i++ {
				cand := base + "_" + itoa(i)
				if !used[cand] {
					name = cand
					break
				}
			}
		}
		used[name] = true
		g.fnRecNames[id] = name
	}
	return nil
}

func (g *generator) functionOrder() ([]string, error) {
	ids := make([]string, 0, len(g.mod.Functions))
	for id := range g.fnByID {
		ids = append(ids, id)
	}
	sort.Strings(ids)
	state := map[string]int{}
	var order []string
	var visit func(string) error
	visit = func(id string) error {
		switch state[id] {
		case 1:
			return unsupportedf("mutually recursive/cyclic call graph at %s", id)
		case 2:
			return nil
		}
		f := g.fnByID[id]
		if f == nil {
			return unsupportedf("missing function %q", id)
		}
		state[id] = 1
		callees := map[string]bool{}
		for _, b := range f.Blocks {
			for _, ins := range b.Instrs {
				if ins.Kind != gosem.OpCall {
					continue
				}
				if ins.Callee == "" {
					return unsupportedf("call instruction without callee in %s", id)
				}
				if ins.Callee != id {
					if _, ok := g.fnByID[ins.Callee]; !ok {
						return unsupportedf("call to unknown function %q in %s", ins.Callee, id)
					}
					callees[ins.Callee] = true
				}
			}
		}
		cs := make([]string, 0, len(callees))
		for c := range callees {
			cs = append(cs, c)
		}
		sort.Strings(cs)
		for _, c := range cs {
			if err := visit(c); err != nil {
				return err
			}
		}
		state[id] = 2
		order = append(order, id)
		return nil
	}
	// Start from entry, then any remaining functions deterministically.
	if err := visit(g.mod.Entry); err != nil {
		return nil, err
	}
	for _, id := range ids {
		if state[id] == 0 {
			if err := visit(id); err != nil {
				return nil, err
			}
		}
	}
	return order, nil
}

func (g *generator) buildImplementation(entry *gosem.Function) (string, error) {
	order, err := g.functionOrder()
	if err != nil {
		return "", err
	}
	var defs []string
	foundEntry := false
	for _, id := range order {
		f := g.fnByID[id]
		if id == entry.ID {
			foundEntry = true
		}
		fg, err := g.newFuncGen(f)
		if err != nil {
			return "", err
		}
		code, err := fg.lower()
		if err != nil {
			return "", err
		}
		defs = append(defs, code...)
	}
	if !foundEntry {
		return "", unsupportedf("entry function was not emitted")
	}
	var b strings.Builder
	b.WriteString("import GoTTRuntime\n")
	b.WriteString("import GoTTGenerated.Types\n\n")
	b.WriteString("namespace " + ImplementationNamespace + "\n\n")
	for i, d := range defs {
		if i > 0 {
			b.WriteString("\n")
		}
		b.WriteString(strings.TrimRight(d, "\n"))
		b.WriteString("\n")
	}
	b.WriteString("\nend " + ImplementationNamespace + "\n")
	return b.String(), nil
}

// Format returns a compact diagnostic string for a lowering result.
func (r *Result) Format() string {
	if r == nil {
		return "<nil>"
	}
	return fmt.Sprintf("types=%s (%s) implementation=%s (%s) entry=%s input=%s",
		r.Types.Name, r.Types.SHA256, r.Implementation.Name, r.Implementation.SHA256, r.Entry, r.InputType)
}
