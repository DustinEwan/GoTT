package gosem

import (
	"go/constant"
	"go/token"
	"go/types"

	"golang.org/x/tools/go/ssa"
)

func rawStringConst(c *ssa.Const) string {
	if c == nil || c.Value == nil {
		return ""
	}
	return constant.StringVal(c.Value)
}

func constantInt64(c *ssa.Const) (int64, bool) {
	if c == nil || c.Value == nil {
		return 0, false
	}
	return constant.Int64Val(c.Value)
}

type locKind int

const (
	locUnknown locKind = iota
	locAlloc
	locPtr
	locSlice
	locArrayElem
)

type location struct {
	kind     locKind
	alloc    *ssa.Alloc
	ptr      ssa.Value
	slice    ssa.Value
	index    ssa.Value
	arrayIdx int
	fields   []int
}

func (t *translator) resolveAddress(v ssa.Value, p token.Pos) (location, error) {
	if v == nil {
		return location{}, t.unsup(p, "nil address")
	}
	switch a := v.(type) {
	case *ssa.Alloc:
		if t.internalArray[a] {
			return location{kind: locArrayElem, alloc: a, arrayIdx: -1}, nil
		}
		return location{kind: locAlloc, alloc: a}, nil
	case *ssa.FieldAddr:
		base, err := t.resolveAddress(a.X, p)
		if err != nil {
			return location{}, err
		}
		if base.kind == locUnknown {
			return location{}, t.unsup(p, "unsupported field address base")
		}
		base.fields = append(base.fields, a.Field)
		return base, nil
	case *ssa.IndexAddr:
		if alloc, ok := a.X.(*ssa.Alloc); ok && t.internalArray[alloc] {
			idx, err := t.constArrayIndex(a.Index, t.arrayLen[alloc], p)
			if err != nil {
				return location{}, err
			}
			return location{kind: locArrayElem, alloc: alloc, arrayIdx: idx}, nil
		}
		if t.isContainerType(a.X.Type()) && t.underlyingKind(a.X.Type()) == KindSlice {
			return location{kind: locSlice, slice: a.X, index: a.Index}, nil
		}
		return location{}, t.unsup(p, "indexing is supported only for slices and compiler-generated slice literals")
	case *ssa.Parameter:
		return location{kind: locPtr, ptr: a}, nil
	default:
		// Pointer-typed values from loads, calls, phis, etc. are read-only
		// pointer expressions (Option values).
		return location{kind: locPtr, ptr: v}, nil
	}
}

func (t *translator) constArrayIndex(v ssa.Value, length int, p token.Pos) (int, error) {
	c, ok := v.(*ssa.Const)
	if !ok || c == nil {
		return 0, t.unsup(p, "non-constant index into compiler-generated array literal is unsupported")
	}
	iv, ok := constantInt64(c)
	if !ok || iv < 0 || int(iv) >= length {
		return 0, t.unsup(p, "array literal index out of range")
	}
	return int(iv), nil
}

func (t *translator) valueTypeID(id ValueID, p token.Pos) (TypeID, error) {
	tid, ok := t.semValueType(id)
	if !ok {
		return "", t.unsup(p, "internal: unknown semantic value %q", id)
	}
	return tid, nil
}

func (t *translator) structFields(typeID TypeID, p token.Pos) ([]Field, error) {
	def, err := t.reg.underlying(typeID)
	if err != nil {
		return nil, t.unsup(p, "%v", err)
	}
	if def.Kind != KindStruct {
		return nil, t.unsup(p, "field access on non-struct type %s", typeID)
	}
	return def.Fields, nil
}

func (t *translator) pointerElem(typeID TypeID, p token.Pos) (TypeID, error) {
	def, err := t.reg.underlying(typeID)
	if err != nil {
		return "", t.unsup(p, "%v", err)
	}
	if def.Kind != KindPointer {
		return "", t.unsup(p, "dereference of non-pointer type %s", typeID)
	}
	return def.Elem, nil
}

func (t *translator) sliceElem(typeID TypeID, p token.Pos) (TypeID, error) {
	def, err := t.reg.underlying(typeID)
	if err != nil {
		return "", t.unsup(p, "%v", err)
	}
	if def.Kind != KindSlice {
		return "", t.unsup(p, "slice operation on non-slice type %s", typeID)
	}
	return def.Elem, nil
}

func (t *translator) mapParts(typeID TypeID, p token.Pos) (TypeID, TypeID, error) {
	def, err := t.reg.underlying(typeID)
	if err != nil {
		return "", "", t.unsup(p, "%v", err)
	}
	if def.Kind != KindMap {
		return "", "", t.unsup(p, "map operation on non-map type %s", typeID)
	}
	return def.Key, def.Elem, nil
}

func (t *translator) arrayElemType(alloc *ssa.Alloc, p token.Pos) (TypeID, error) {
	ptr := types.Unalias(alloc.Type()).(*types.Pointer)
	arr := types.Unalias(ptr.Elem()).(*types.Array)
	return t.typeIDOf(arr.Elem(), p)
}

func (t *translator) loadLocation(loc location, p token.Pos) (ValueID, error) {
	var cur ValueID
	var curType TypeID
	var err error
	switch loc.kind {
	case locAlloc:
		idx, ok := t.allocKey[loc.alloc]
		if !ok {
			return "", t.unsup(p, "unknown allocation in load")
		}
		cur, err = t.currentVersion(idx, p)
		if err != nil {
			return "", err
		}
		curType = t.keys[idx].typeID
	case locPtr:
		ptrID, err := t.valueForUse(loc.ptr, p)
		if err != nil {
			return "", err
		}
		ptrType, err := t.valueTypeID(ptrID, p)
		if err != nil {
			return "", err
		}
		elemType, err := t.pointerElem(ptrType, p)
		if err != nil {
			return "", err
		}
		res := t.newResult(elemType)
		t.emit(t.curSem, Instr{Kind: OpDeref, Args: []ValueID{ptrID}, Results: []ValueID{res}, Source: t.pos(p)})
		cur, curType = res, elemType
	case locSlice:
		sliceID, err := t.sliceValueForUse(loc.slice, p)
		if err != nil {
			return "", err
		}
		sliceType, err := t.valueTypeID(sliceID, p)
		if err != nil {
			return "", err
		}
		elemType, err := t.sliceElem(sliceType, p)
		if err != nil {
			return "", err
		}
		idxID, err := t.valueForUse(loc.index, p)
		if err != nil {
			return "", err
		}
		if !t.reg.isInteger(mustTypeOf(t, idxID)) {
			return "", t.unsup(p, "slice index is not an integer")
		}
		res := t.newResult(elemType)
		t.emit(t.curSem, Instr{Kind: OpSliceGet, Args: []ValueID{sliceID, idxID}, Results: []ValueID{res}, Source: t.pos(p)})
		cur, curType = res, elemType
	case locArrayElem:
		if loc.arrayIdx < 0 {
			return "", t.unsup(p, "array literal pointer cannot be loaded as a whole array")
		}
		elemType, err := t.arrayElemType(loc.alloc, p)
		if err != nil {
			return "", err
		}
		if val, ok := t.arrayElems[loc.alloc][loc.arrayIdx]; ok {
			cur = val
		} else {
			cur = t.newResult(elemType)
			t.emit(t.curSem, Instr{Kind: OpZero, Results: []ValueID{cur}, Source: t.pos(p)})
		}
		curType = elemType
	default:
		return "", t.unsup(p, "unsupported load address")
	}
	for i, fieldIdx := range loc.fields {
		fields, err := t.structFields(curType, p)
		if err != nil {
			return "", err
		}
		if fieldIdx < 0 || fieldIdx >= len(fields) {
			return "", t.unsup(p, "struct field index %d out of range", fieldIdx)
		}
		f := fields[fieldIdx]
		res := t.newResult(f.Type)
		t.emit(t.curSem, Instr{
			Kind:       OpStructGet,
			Args:       []ValueID{cur},
			Results:    []ValueID{res},
			FieldIndex: fieldIdx,
			FieldName:  f.Name,
			Source:     t.pos(p),
		})
		cur, curType = res, f.Type
		_ = i
	}
	return cur, nil
}

func mustTypeOf(t *translator, id ValueID) TypeID {
	tid, _ := t.semValueType(id)
	return tid
}

func (t *translator) updateStructAt(base ValueID, baseType TypeID, fields []int, newVal ValueID, p token.Pos) (ValueID, error) {
	if len(fields) == 0 {
		return newVal, nil
	}
	structFields, err := t.structFields(baseType, p)
	if err != nil {
		return "", err
	}
	fi := fields[0]
	if fi < 0 || fi >= len(structFields) {
		return "", t.unsup(p, "struct field index %d out of range", fi)
	}
	f := structFields[fi]
	getID := t.newResult(f.Type)
	t.emit(t.curSem, Instr{
		Kind:       OpStructGet,
		Args:       []ValueID{base},
		Results:    []ValueID{getID},
		FieldIndex: fi,
		FieldName:  f.Name,
		Source:     t.pos(p),
	})
	nested, err := t.updateStructAt(getID, f.Type, fields[1:], newVal, p)
	if err != nil {
		return "", err
	}
	updID := t.newResult(baseType)
	t.emit(t.curSem, Instr{
		Kind:       OpStructUpdate,
		Args:       []ValueID{base, nested},
		Results:    []ValueID{updID},
		FieldIndex: fi,
		FieldName:  f.Name,
		Source:     t.pos(p),
	})
	return updID, nil
}

func (t *translator) storeLocation(loc location, valID ValueID, p token.Pos) error {
	switch loc.kind {
	case locAlloc:
		idx, ok := t.allocKey[loc.alloc]
		if !ok {
			return t.unsup(p, "unknown allocation in store")
		}
		cur, err := t.currentVersion(idx, p)
		if err != nil {
			return err
		}
		baseType := t.keys[idx].typeID
		newVersion := valID
		if len(loc.fields) > 0 {
			newVersion, err = t.updateStructAt(cur, baseType, loc.fields, valID, p)
			if err != nil {
				return err
			}
		} else {
			// Exact type identity is expected from Go's type checker.
			valType, err := t.valueTypeID(valID, p)
			if err != nil {
				return err
			}
			if valType != baseType {
				return t.unsup(p, "store type %s does not match allocation type %s", valType, baseType)
			}
		}
		t.pushVersion(idx, newVersion)
		return nil
	case locSlice:
		if err := t.requireFresh(loc.slice, p); err != nil {
			return err
		}
		sliceID, err := t.sliceValueForUse(loc.slice, p)
		if err != nil {
			return err
		}
		sliceType, err := t.valueTypeID(sliceID, p)
		if err != nil {
			return err
		}
		elemType, err := t.sliceElem(sliceType, p)
		if err != nil {
			return err
		}
		idxID, err := t.valueForUse(loc.index, p)
		if err != nil {
			return err
		}
		if !t.reg.isInteger(mustTypeOf(t, idxID)) {
			return t.unsup(p, "slice index is not an integer")
		}
		newElem := valID
		if len(loc.fields) > 0 {
			getID := t.newResult(elemType)
			t.emit(t.curSem, Instr{Kind: OpSliceGet, Args: []ValueID{sliceID, idxID}, Results: []ValueID{getID}, Source: t.pos(p)})
			newElem, err = t.updateStructAt(getID, elemType, loc.fields, valID, p)
			if err != nil {
				return err
			}
		}
		newSlice := t.newResult(sliceType)
		t.emit(t.curSem, Instr{
			Kind:    OpSliceSet,
			Args:    []ValueID{sliceID, idxID, newElem},
			Results: []ValueID{newSlice},
			Source:  t.pos(p),
		})
		if idx, ok := t.containerKey[loc.slice]; ok {
			t.pushVersion(idx, newSlice)
		}
		return nil
	case locArrayElem:
		if loc.arrayIdx < 0 {
			return t.unsup(p, "store to whole array literal is unsupported")
		}
		elemType, err := t.arrayElemType(loc.alloc, p)
		if err != nil {
			return err
		}
		current, ok := t.arrayElems[loc.alloc][loc.arrayIdx]
		if !ok {
			current = t.newResult(elemType)
			t.emit(t.curSem, Instr{Kind: OpZero, Results: []ValueID{current}, Source: t.pos(p)})
		}
		newVal := valID
		if len(loc.fields) > 0 {
			newVal, err = t.updateStructAt(current, elemType, loc.fields, valID, p)
			if err != nil {
				return err
			}
		}
		t.arrayElems[loc.alloc][loc.arrayIdx] = newVal
		return nil
	case locPtr:
		return t.unsup(p, "mutation through pointers is unsupported (pointers are read-only)")
	default:
		return t.unsup(p, "unsupported store address")
	}
}

func (t *translator) emitUnary(kind Op, arg ValueID, resultType TypeID, p token.Pos) ValueID {
	res := t.newResult(resultType)
	t.emit(t.curSem, Instr{Kind: kind, Args: []ValueID{arg}, Results: []ValueID{res}, Source: t.pos(p)})
	return res
}

func (t *translator) emitBinary(kind Op, a, b ValueID, resultType TypeID, p token.Pos) ValueID {
	res := t.newResult(resultType)
	t.emit(t.curSem, Instr{Kind: kind, Args: []ValueID{a, b}, Results: []ValueID{res}, Source: t.pos(p)})
	return res
}

func (t *translator) translateInstrImpl(b *ssa.BasicBlock, sb *Block, instr ssa.Instruction) error {
	p := instr.Pos()
	switch ins := instr.(type) {
	case *ssa.Alloc:
		if t.internalArray[ins] {
			return nil
		}
		idx, ok := t.allocKey[ins]
		if !ok {
			return t.unsup(p, "unknown allocation")
		}
		zeroID := t.newResult(t.keys[idx].typeID)
		t.emit(sb, Instr{Kind: OpZero, Results: []ValueID{zeroID}, Source: t.pos(p)})
		t.pushVersion(idx, zeroID)
		return nil
	case *ssa.MakeSlice:
		resultType, err := t.typeIDOf(ins.Type(), p)
		if err != nil {
			return err
		}
		lenID, err := t.valueForUse(ins.Len, p)
		if err != nil {
			return err
		}
		capID := lenID
		if ins.Cap != nil {
			capID, err = t.valueForUse(ins.Cap, p)
			if err != nil {
				return err
			}
		}
		if !t.reg.isInteger(mustTypeOf(t, lenID)) || !t.reg.isInteger(mustTypeOf(t, capID)) {
			return t.unsup(p, "make slice length/capacity are not integers")
		}
		res := t.newResult(resultType)
		t.emit(sb, Instr{Kind: OpSliceMake, Args: []ValueID{lenID, capID}, Results: []ValueID{res}, Source: t.pos(p)})
		t.semVals[ins] = []ValueID{res}
		return nil
	case *ssa.MakeMap:
		resultType, err := t.typeIDOf(ins.Type(), p)
		if err != nil {
			return err
		}
		args := []ValueID{}
		if ins.Reserve != nil {
			rid, err := t.valueForUse(ins.Reserve, p)
			if err != nil {
				return err
			}
			if !t.reg.isInteger(mustTypeOf(t, rid)) {
				return t.unsup(p, "make map reserve is not an integer")
			}
			args = append(args, rid)
		}
		res := t.newResult(resultType)
		t.emit(sb, Instr{Kind: OpMapMake, Args: args, Results: []ValueID{res}, Source: t.pos(p)})
		t.semVals[ins] = []ValueID{res}
		return nil
	case *ssa.Slice:
		alloc, ok := ins.X.(*ssa.Alloc)
		if !ok || !t.internalArray[alloc] {
			return t.unsup(p, "general slice expressions are unsupported; only slice composite literals and constant make are supported")
		}
		resultType, err := t.typeIDOf(ins.Type(), p)
		if err != nil {
			return err
		}
		if ins.Max != nil {
			return t.unsup(p, "three-index slice expressions are unsupported")
		}
		sliceLen := t.arrayLen[alloc]
		if alloc.Comment == "makeslice" {
			if ins.Low != nil {
				lc, ok := ins.Low.(*ssa.Const)
				if !ok {
					return t.unsup(p, "make slice lower bound must be constant")
				}
				lv, ok := constantInt64(lc)
				if !ok || lv != 0 {
					return t.unsup(p, "make slice lower bound must be zero")
				}
			}
			if ins.High == nil {
				return t.unsup(p, "make slice length must be constant")
			}
			hc, ok := ins.High.(*ssa.Const)
			if !ok {
				return t.unsup(p, "make slice length must be constant")
			}
			hv, ok := constantInt64(hc)
			if !ok || hv < 0 || int(hv) > t.arrayLen[alloc] {
				return t.unsup(p, "make slice length is invalid")
			}
			sliceLen = int(hv)
		} else if ins.Low != nil || ins.High != nil {
			return t.unsup(p, "slice literal with explicit bounds is unsupported")
		}
		elemType, err := t.sliceElem(resultType, p)
		if err != nil {
			return err
		}
		args := make([]ValueID, 0, sliceLen)
		for i := 0; i < sliceLen; i++ {
			if val, ok := t.arrayElems[alloc][i]; ok {
				args = append(args, val)
			} else {
				z := t.newResult(elemType)
				t.emit(sb, Instr{Kind: OpZero, Results: []ValueID{z}, Source: t.pos(p)})
				args = append(args, z)
			}
		}
		res := t.newResult(resultType)
		t.emit(sb, Instr{Kind: OpSliceLit, Args: args, Results: []ValueID{res}, Source: t.pos(p)})
		t.semVals[ins] = []ValueID{res}
		return nil
	case *ssa.IndexAddr:
		if alloc, ok := ins.X.(*ssa.Alloc); ok && t.internalArray[alloc] {
			idx, err := t.constArrayIndex(ins.Index, t.arrayLen[alloc], p)
			if err != nil {
				return err
			}
			t.arrayAddrs[ins] = arrayElem{alloc: alloc, index: idx}
		}
		return nil
	case *ssa.FieldAddr:
		return nil
	case *ssa.Store:
		if ia, ok := ins.Addr.(*ssa.IndexAddr); ok {
			if alloc, ok := ia.X.(*ssa.Alloc); ok && t.internalArray[alloc] {
				elem, ok := t.arrayAddrs[ia]
				if !ok {
					idx, err := t.constArrayIndex(ia.Index, t.arrayLen[alloc], p)
					if err != nil {
						return err
					}
					elem = arrayElem{alloc: alloc, index: idx}
					t.arrayAddrs[ia] = elem
				}
				valID, err := t.valueForUse(ins.Val, p)
				if err != nil {
					return err
				}
				t.arrayElems[alloc][elem.index] = valID
				return nil
			}
		}
		loc, err := t.resolveAddress(ins.Addr, p)
		if err != nil {
			return err
		}
		valID, err := t.valueForUse(ins.Val, p)
		if err != nil {
			return err
		}
		return t.storeLocation(loc, valID, p)
	case *ssa.UnOp:
		switch ins.Op {
		case token.MUL:
			loc, err := t.resolveAddress(ins.X, p)
			if err != nil {
				return err
			}
			loaded, err := t.loadLocation(loc, p)
			if err != nil {
				return err
			}
			t.semVals[ins] = []ValueID{loaded}
			return nil
		case token.NOT:
			argID, err := t.valueForUse(ins.X, p)
			if err != nil {
				return err
			}
			rt, err := t.typeIDOf(ins.Type(), p)
			if err != nil {
				return err
			}
			res := t.emitUnary(OpNot, argID, rt, p)
			t.semVals[ins] = []ValueID{res}
			return nil
		case token.SUB:
			argID, err := t.valueForUse(ins.X, p)
			if err != nil {
				return err
			}
			if !t.reg.isInteger(t.semTypeOf(argID)) {
				return t.unsup(p, "unary minus on non-integer")
			}
			rt, err := t.typeIDOf(ins.Type(), p)
			if err != nil {
				return err
			}
			res := t.emitUnary(OpNeg, argID, rt, p)
			t.semVals[ins] = []ValueID{res}
			return nil
		default:
			return t.unsup(p, "unary operator %s is unsupported", ins.Op)
		}
	case *ssa.BinOp:
		return t.translateBinOp(sb, ins, p)
	case *ssa.Convert, *ssa.ChangeType:
		var x ssa.Value
		if c, ok := ins.(*ssa.Convert); ok {
			x = c.X
		} else {
			x = ins.(*ssa.ChangeType).X
		}
		argID, err := t.valueForUse(x, p)
		if err != nil {
			return err
		}
		destType, err := t.typeIDOf(instr.(ssa.Value).Type(), p)
		if err != nil {
			return err
		}
		srcType, err := t.valueTypeID(argID, p)
		if err != nil {
			return err
		}
		if err := t.validateConversion(srcType, destType, p); err != nil {
			return err
		}
		res := t.newResult(destType)
		t.emit(sb, Instr{Kind: OpConvert, Args: []ValueID{argID}, Results: []ValueID{res}, Source: t.pos(p)})
		t.semVals[instr.(ssa.Value)] = []ValueID{res}
		return nil
	case *ssa.Lookup:
		mapType, err := t.typeIDOf(ins.X.Type(), p)
		if err != nil {
			return err
		}
		keyType, elemType, err := t.mapParts(mapType, p)
		if err != nil {
			return err
		}
		mapID, err := t.mapValueForUse(ins.X, p)
		if err != nil {
			return err
		}
		keyID, err := t.valueForUse(ins.Index, p)
		if err != nil {
			return err
		}
		keySemType, err := t.valueTypeID(keyID, p)
		if err != nil {
			return err
		}
		if keySemType != keyType {
			return t.unsup(p, "map key type %s does not match map key type %s", keySemType, keyType)
		}
		zeroID := t.newResult(elemType)
		t.emit(sb, Instr{Kind: OpMapLookupZero, Args: []ValueID{mapID, keyID}, Results: []ValueID{zeroID}, Source: t.pos(p)})
		if ins.CommaOk {
			okID := t.newResult(TypeBool)
			t.emit(sb, Instr{Kind: OpMapContains, Args: []ValueID{mapID, keyID}, Results: []ValueID{okID}, Source: t.pos(p)})
			t.semVals[ins] = []ValueID{zeroID, okID}
		} else {
			t.semVals[ins] = []ValueID{zeroID}
		}
		return nil
	case *ssa.MapUpdate:
		mapType, err := t.typeIDOf(ins.Map.Type(), p)
		if err != nil {
			return err
		}
		keyType, elemType, err := t.mapParts(mapType, p)
		if err != nil {
			return err
		}
		if _, isConst := ins.Map.(*ssa.Const); !isConst {
			if err := t.requireFresh(ins.Map, p); err != nil {
				return err
			}
		}
		mapID, err := t.mapValueForUse(ins.Map, p)
		if err != nil {
			return err
		}
		keyID, err := t.valueForUse(ins.Key, p)
		if err != nil {
			return err
		}
		valID, err := t.valueForUse(ins.Value, p)
		if err != nil {
			return err
		}
		if kt, _ := t.valueTypeID(keyID, p); kt != keyType {
			return t.unsup(p, "map update key type mismatch")
		}
		if vt, _ := t.valueTypeID(valID, p); vt != elemType {
			return t.unsup(p, "map update value type mismatch")
		}
		newMap := t.newResult(mapType)
		t.emit(sb, Instr{Kind: OpMapInsert, Args: []ValueID{mapID, keyID, valID}, Results: []ValueID{newMap}, Source: t.pos(p)})
		if idx, ok := t.containerKey[ins.Map]; ok {
			t.pushVersion(idx, newMap)
		}
		return nil
	case *ssa.Extract:
		vals, ok := t.semVals[ins.Tuple]
		if !ok || ins.Index < 0 || ins.Index >= len(vals) {
			return t.unsup(p, "extract from unsupported tuple value %s", ins.Tuple.String())
		}
		t.semVals[ins] = []ValueID{vals[ins.Index]}
		return nil
	case *ssa.Call:
		return t.translateCall(sb, ins, p)
	case *ssa.Phi:
		return nil
	case *ssa.DebugRef:
		return nil
	default:
		return t.unsup(p, "unsupported SSA instruction %T (%s)", instr, instr.String())
	}
}

func (t *translator) semTypeOf(id ValueID) TypeID {
	tid, _ := t.semValueType(id)
	return tid
}

func (t *translator) validateConversion(src, dst TypeID, p token.Pos) error {
	sd, err := t.reg.underlying(src)
	if err != nil {
		return t.unsup(p, "%v", err)
	}
	dd, err := t.reg.underlying(dst)
	if err != nil {
		return t.unsup(p, "%v", err)
	}
	if sd.Kind != dd.Kind {
		return t.unsup(p, "conversion from %s to %s is unsupported", src, dst)
	}
	switch sd.Kind {
	case KindBool, KindInt, KindString:
		return nil
	case KindPointer, KindSlice:
		if sd.Elem != dd.Elem {
			return t.unsup(p, "conversion between %s and %s with different element types is unsupported", src, dst)
		}
		return nil
	case KindMap:
		if sd.Key != dd.Key || sd.Elem != dd.Elem {
			return t.unsup(p, "conversion between %s and %s with different map types is unsupported", src, dst)
		}
		return nil
	default:
		return t.unsup(p, "conversion involving %s is unsupported", src)
	}
}

func isNilConst(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c != nil && c.IsNil()
}

func (t *translator) translateBinOp(sb *Block, ins *ssa.BinOp, p token.Pos) error {
	if ins.Op == token.EQL || ins.Op == token.NEQ {
		xNil, yNil := isNilConst(ins.X), isNilConst(ins.Y)
		if xNil || yNil {
			other := ins.X
			if xNil {
				other = ins.Y
			}
			kind := t.underlyingKind(other.Type())
			if kind != KindPointer && kind != KindSlice && kind != KindMap {
				return t.unsup(p, "comparison with nil on unsupported type")
			}
			otherID, err := t.valueForUse(other, p)
			if err != nil {
				return err
			}
			op := OpIsNil
			if ins.Op == token.NEQ {
				op = OpIsNotNil
			}
			rt, err := t.typeIDOf(ins.Type(), p)
			if err != nil {
				return err
			}
			res := t.emitUnary(op, otherID, rt, p)
			t.semVals[ins] = []ValueID{res}
			return nil
		}
		xKind, yKind := t.underlyingKind(ins.X.Type()), t.underlyingKind(ins.Y.Type())
		if xKind == KindPointer || yKind == KindPointer || xKind == KindSlice || yKind == KindSlice || xKind == KindMap || yKind == KindMap {
			return t.unsup(p, "pointer/slice/map identity comparison is unsupported (only nil checks are allowed)")
		}
	}
	xID, err := t.valueForUse(ins.X, p)
	if err != nil {
		return err
	}
	yID, err := t.valueForUse(ins.Y, p)
	if err != nil {
		return err
	}
	xType := t.semTypeOf(xID)
	rt, err := t.typeIDOf(ins.Type(), p)
	if err != nil {
		return err
	}
	var op Op
	isCmp := false
	switch {
	case t.reg.isInteger(xType):
		switch ins.Op {
		case token.ADD:
			op = OpAdd
		case token.SUB:
			op = OpSub
		case token.MUL:
			op = OpMul
		case token.QUO:
			op = OpDiv
		case token.REM:
			op = OpRem
		case token.EQL:
			op, isCmp = OpEq, true
		case token.NEQ:
			op, isCmp = OpNe, true
		case token.LSS:
			op, isCmp = OpLt, true
		case token.LEQ:
			op, isCmp = OpLe, true
		case token.GTR:
			op, isCmp = OpGt, true
		case token.GEQ:
			op, isCmp = OpGe, true
		default:
			return t.unsup(p, "integer binary operator %s is unsupported", ins.Op)
		}
	case t.reg.isString(xType):
		switch ins.Op {
		case token.ADD:
			op = OpStringConcat
		case token.EQL:
			op, isCmp = OpEq, true
		case token.NEQ:
			op, isCmp = OpNe, true
		case token.LSS:
			op, isCmp = OpLt, true
		case token.LEQ:
			op, isCmp = OpLe, true
		case token.GTR:
			op, isCmp = OpGt, true
		case token.GEQ:
			op, isCmp = OpGe, true
		default:
			return t.unsup(p, "string binary operator %s is unsupported", ins.Op)
		}
	case t.reg.isBool(xType):
		switch ins.Op {
		case token.EQL:
			op, isCmp = OpEq, true
		case token.NEQ:
			op, isCmp = OpNe, true
		case token.AND:
			op = OpAnd
		case token.OR:
			op = OpOr
		case token.XOR:
			op = OpXor
		default:
			return t.unsup(p, "bool binary operator %s is unsupported", ins.Op)
		}
	default:
		return t.unsup(p, "binary operator on unsupported operand type %s", xType)
	}
	if isCmp && !t.reg.isBool(rt) {
		return t.unsup(p, "comparison result type %s is not bool", rt)
	}
	res := t.emitBinary(op, xID, yID, rt, p)
	t.semVals[ins] = []ValueID{res}
	return nil
}

func (t *translator) translateCall(sb *Block, ins *ssa.Call, p token.Pos) error {
	common := ins.Call
	if common.IsInvoke() {
		return t.unsup(p, "interface method invocation is unsupported")
	}
	if builtin, ok := common.Value.(*ssa.Builtin); ok {
		switch builtin.Name() {
		case "len":
			if len(common.Args) != 1 {
				return t.unsup(p, "len builtin arity")
			}
			arg := common.Args[0]
			var argID ValueID
			var err error
			var kind Op
			switch t.underlyingKind(arg.Type()) {
			case KindString:
				argID, err = t.valueForUse(arg, p)
				kind = OpStringLen
			case KindSlice:
				argID, err = t.sliceValueForUse(arg, p)
				kind = OpSliceLen
			case KindMap:
				argID, err = t.mapValueForUse(arg, p)
				kind = OpMapLen
			default:
				return t.unsup(p, "len on unsupported type %s", arg.Type())
			}
			if err != nil {
				return err
			}
			rt, err := t.typeIDOf(ins.Type(), p)
			if err != nil {
				return err
			}
			res := t.emitUnary(kind, argID, rt, p)
			t.semVals[ins] = []ValueID{res}
			return nil
		case "append":
			if len(common.Args) != 2 {
				return t.unsup(p, "append builtin expects base slice and packed variadic slice")
			}
			base := common.Args[0]
			elems := common.Args[1]
			if t.underlyingKind(base.Type()) != KindSlice || t.underlyingKind(elems.Type()) != KindSlice {
				return t.unsup(p, "append on non-slice is unsupported")
			}
			baseID, err := t.sliceValueForUse(base, p)
			if err != nil {
				return err
			}
			elemsID, err := t.sliceValueForUse(elems, p)
			if err != nil {
				return err
			}
			rt, err := t.typeIDOf(ins.Type(), p)
			if err != nil {
				return err
			}
			res := t.newResult(rt)
			t.emit(sb, Instr{Kind: OpSliceAppendSlice, Args: []ValueID{baseID, elemsID}, Results: []ValueID{res}, Source: t.pos(p)})
			t.semVals[ins] = []ValueID{res}
			return nil
		case "delete":
			if len(common.Args) != 2 {
				return t.unsup(p, "delete builtin arity")
			}
			mapArg := common.Args[0]
			if t.underlyingKind(mapArg.Type()) != KindMap {
				return t.unsup(p, "delete on non-map")
			}
			if _, isConst := mapArg.(*ssa.Const); !isConst {
				if err := t.requireFresh(mapArg, p); err != nil {
					return err
				}
			}
			mapID, err := t.mapValueForUse(mapArg, p)
			if err != nil {
				return err
			}
			keyID, err := t.valueForUse(common.Args[1], p)
			if err != nil {
				return err
			}
			mapType, err := t.typeIDOf(mapArg.Type(), p)
			if err != nil {
				return err
			}
			newMap := t.newResult(mapType)
			t.emit(sb, Instr{Kind: OpMapDelete, Args: []ValueID{mapID, keyID}, Results: []ValueID{newMap}, Source: t.pos(p)})
			if idx, ok := t.containerKey[mapArg]; ok {
				t.pushVersion(idx, newMap)
			}
			t.semVals[ins] = []ValueID{}
			return nil
		case "panic":
			return t.unsup(p, "panic builtin call form is unsupported; use a panic terminator")
		default:
			return t.unsup(p, "builtin %q is unsupported", builtin.Name())
		}
	}
	callee := common.StaticCallee()
	if callee == nil {
		return t.unsup(p, "dynamic function call is unsupported")
	}
	origin := callee.Origin()
	if origin == nil {
		origin = callee
	}
	if origin.Pkg != nil && origin.Pkg.Pkg != nil && origin.Pkg.Pkg.Path() != t.pkg.PkgPath {
		obj, ok := origin.Object().(*types.Func)
		if !ok || obj.Pkg() == nil {
			return t.unsup(p, "external call %s is unsupported", callee.String())
		}
		path, name := obj.Pkg().Path(), obj.Name()
		if path == "slices" && name == "Clone" {
			if len(common.Args) != 1 {
				return t.unsup(p, "slices.Clone arity")
			}
			argID, err := t.sliceValueForUse(common.Args[0], p)
			if err != nil {
				return err
			}
			rt, err := t.typeIDOf(ins.Type(), p)
			if err != nil {
				return err
			}
			res := t.emitUnary(OpSliceClone, argID, rt, p)
			t.semVals[ins] = []ValueID{res}
			return nil
		}
		if path == "strings" {
			var op Op
			want := 2
			switch name {
			case "TrimSpace":
				op, want = OpStringTrimSpace, 1
			case "EqualFold":
				op = OpStringEqualFold
			case "HasPrefix":
				op = OpStringHasPrefix
			case "ToLower":
				op, want = OpStringToLower, 1
			case "Contains":
				op = OpStringContains
			default:
				return t.unsup(p, "strings.%s is unsupported", name)
			}
			if len(common.Args) != want {
				return t.unsup(p, "strings.%s arity", name)
			}
			args := make([]ValueID, 0, want)
			for _, a := range common.Args {
				id, err := t.valueForUse(a, p)
				if err != nil {
					return err
				}
				if !t.reg.isString(t.semTypeOf(id)) {
					return t.unsup(p, "strings.%s argument is not string", name)
				}
				args = append(args, id)
			}
			rt, err := t.typeIDOf(ins.Type(), p)
			if err != nil {
				return err
			}
			res := t.newResult(rt)
			t.emit(sb, Instr{Kind: op, Args: args, Results: []ValueID{res}, Source: t.pos(p)})
			t.semVals[ins] = []ValueID{res}
			return nil
		}
		return t.unsup(p, "external call %s.%s is unsupported", path, name)
	}
	info, ok := t.allInfos[callee]
	if !ok {
		return t.unsup(p, "callee %s is outside the extracted pure closure", callee.String())
	}
	if common.IsInvoke() {
		return t.unsup(p, "interface invocation is unsupported")
	}
	if len(common.Args) != len(callee.Params) {
		return t.unsup(p, "call to %s has %d args, want %d", info.id, len(common.Args), len(callee.Params))
	}
	argIDs := make([]ValueID, 0, len(common.Args))
	for _, a := range common.Args {
		id, err := t.valueForUse(a, p)
		if err != nil {
			return err
		}
		argIDs = append(argIDs, id)
	}
	sig := callee.Signature
	resultIDs := make([]ValueID, 0, sig.Results().Len())
	for i := 0; i < sig.Results().Len(); i++ {
		rt, err := t.typeIDOf(sig.Results().At(i).Type(), p)
		if err != nil {
			return err
		}
		res := t.newResult(rt)
		resultIDs = append(resultIDs, res)
	}
	t.emit(sb, Instr{Kind: OpCall, Callee: info.id, Args: argIDs, Results: resultIDs, Source: t.pos(p)})
	t.semVals[ins] = resultIDs
	return nil
}
