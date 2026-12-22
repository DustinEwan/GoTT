package leanlower

import (
	"fmt"
	"sort"
	"strconv"
	"strings"

	"github.com/DustinEwan/GoTT/internal/gosem"
)

func indentText(s, prefix string) string {
	if s == "" {
		return prefix
	}
	lines := strings.Split(s, "\n")
	for i := range lines {
		if lines[i] == "" {
			lines[i] = prefix
		} else {
			lines[i] = prefix + lines[i]
		}
	}
	return strings.Join(lines, "\n")
}

func (fg *funcGen) exprOfValue(id gosem.ValueID, env map[gosem.ValueID]string) (string, error) {
	if e, ok := env[id]; ok {
		return e, nil
	}
	if c := fg.consts[id]; c != nil {
		typ := fg.valTypes[id]
		return fg.constExpr(c, typ)
	}
	if _, ok := fg.valIndex[id]; !ok {
		return "", unsupportedf("unknown value %q in %s", id, fg.fn.ID)
	}
	var keys []string
	for k := range env {
		keys = append(keys, string(k))
	}
	sort.Strings(keys)
	return "", unsupportedf("value %q is not available at this point in %s (env: %v)", id, fg.fn.ID, keys)
}

func (fg *funcGen) constExpr(c *gosem.Const, typ gosem.TypeID) (string, error) {
	if c == nil {
		return "", unsupportedf("nil constant payload in %s", fg.fn.ID)
	}
	switch c.Kind {
	case gosem.ConstBool:
		if c.Bool {
			return "true", nil
		}
		return "false", nil
	case gosem.ConstInt:
		lit := strconv.FormatInt(c.Int, 10)
		if strings.HasPrefix(lit, "-") {
			lit = "(" + lit + ")"
		}
		return "(GoTT.Runtime.GoInt64.ofInt " + lit + ")", nil
	case gosem.ConstString:
		b := []byte(c.String)
		if len(b) == 0 {
			return "([] : GoTT.Runtime.GoString)", nil
		}
		parts := make([]string, len(b))
		for i, x := range b {
			parts[i] = strconv.Itoa(int(x))
		}
		return "([" + strings.Join(parts, ", ") + "] : GoTT.Runtime.GoString)", nil
	case gosem.ConstNil:
		d, err := fg.g.tg.underlyingDef(typ)
		if err != nil {
			return "", err
		}
		switch d.Kind {
		case gosem.KindPointer, gosem.KindSlice, gosem.KindMap:
		default:
			return "", unsupportedf("nil constant has non-nilable type %s in %s", typ, fg.fn.ID)
		}
		return fg.g.tg.zeroExpr(typ)
	case gosem.ConstZero:
		return fg.g.tg.zeroExpr(typ)
	default:
		return "", unsupportedf("unknown constant kind %q in %s", c.Kind, fg.fn.ID)
	}
}

func (fg *funcGen) argTypes(ins *gosem.Instr) ([]gosem.TypeID, error) {
	out := make([]gosem.TypeID, len(ins.Args))
	for i, a := range ins.Args {
		t, ok := fg.valTypes[a]
		if !ok {
			return nil, unsupportedf("instruction argument %q has unknown type in %s", a, fg.fn.ID)
		}
		out[i] = t
	}
	return out, nil
}

func (fg *funcGen) resultTypeID(ins *gosem.Instr) (gosem.TypeID, error) {
	if len(ins.Results) != 1 {
		return "", unsupportedf("instruction %q expects exactly one result in %s", ins.Kind, fg.fn.ID)
	}
	t, ok := fg.valTypes[ins.Results[0]]
	if !ok {
		return "", unsupportedf("instruction result %q has unknown type in %s", ins.Results[0], fg.fn.ID)
	}
	return t, nil
}

func (fg *funcGen) needArgs(ins *gosem.Instr, n int) error {
	if len(ins.Args) != n {
		return unsupportedf("instruction %q has %d args, want %d in %s", ins.Kind, len(ins.Args), n, fg.fn.ID)
	}
	return nil
}

func (fg *funcGen) kindOf(id gosem.TypeID) (gosem.TypeKind, error) {
	d, err := fg.g.tg.underlyingDef(id)
	if err != nil {
		return "", err
	}
	return d.Kind, nil
}

func (fg *funcGen) evalInstrs(instrs []gosem.Instr, env map[gosem.ValueID]string) ([]instrWrap, error) {
	var wraps []instrWrap
	for i := range instrs {
		ins := &instrs[i]
		if ins.Kind == gosem.OpCall {
			w, updates, err := fg.evalCall(ins, env)
			if err != nil {
				return nil, err
			}
			for k, v := range updates {
				env[k] = v
			}
			wraps = append(wraps, w)
			continue
		}
		expr, bind, err := fg.instrExpr(ins, env)
		if err != nil {
			return nil, err
		}
		rt, err := fg.resultTypeID(ins)
		if err != nil {
			return nil, err
		}
		_ = rt
		binder := fg.valueVar(ins.Results[0])
		env[ins.Results[0]] = binder
		wraps = append(wraps, instrWrap{bind: bind, expr: expr, binder: binder})
	}
	return wraps, nil
}

func (fg *funcGen) evalCall(ins *gosem.Instr, env map[gosem.ValueID]string) (instrWrap, map[gosem.ValueID]string, error) {
	callee := fg.g.fnByID[ins.Callee]
	if callee == nil {
		return instrWrap{}, nil, unsupportedf("call to unknown function %q in %s", ins.Callee, fg.fn.ID)
	}
	if len(ins.Args) != len(callee.Params) {
		return instrWrap{}, nil, unsupportedf("call to %s has %d args, want %d", callee.ID, len(ins.Args), len(callee.Params))
	}
	if len(ins.Results) != len(callee.Results) {
		return instrWrap{}, nil, unsupportedf("call to %s produces %d results, call site has %d", callee.ID, len(callee.Results), len(ins.Results))
	}
	argExprs := make([]string, len(ins.Args))
	for i, a := range ins.Args {
		e, err := fg.exprOfValue(a, env)
		if err != nil {
			return instrWrap{}, nil, err
		}
		argExprs[i] = e
	}
	var callExpr string
	if fg.fn.Recursion != nil && ins.Callee == fg.fn.ID {
		next := fg.fresh("fuelSelf")
		all := append([]string{next}, argExprs...)
		callExpr = "(match " + fg.fuelName + " with\n  | 0 => GoTT.Runtime.Outcome.panic\n  | Nat.succ " + next + " =>\n    (" + fg.recName + " " + strings.Join(all, " ") + "))"
	} else {
		name := fg.g.fnNames[ins.Callee]
		if name == "" {
			return instrWrap{}, nil, unsupportedf("callee %s has no Lean name", ins.Callee)
		}
		if ins.Callee == fg.g.mod.Entry {
			return instrWrap{}, nil, unsupportedf("non-recursive call to entry function %s is unsupported", ins.Callee)
		}
		all := append([]string{}, argExprs...)
		callExpr = "(" + name
		if len(all) > 0 {
			callExpr += " " + strings.Join(all, " ")
		}
		callExpr += ")"
	}
	updates := map[gosem.ValueID]string{}
	if len(ins.Results) == 0 {
		binder := fg.fresh("call")
		return instrWrap{bind: true, expr: callExpr, binder: binder}, updates, nil
	}
	if len(ins.Results) == 1 {
		binder := fg.valueVar(ins.Results[0])
		updates[ins.Results[0]] = binder
		return instrWrap{bind: true, expr: callExpr, binder: binder}, updates, nil
	}
	tmp := fg.fresh("call")
	for i, r := range ins.Results {
		updates[r] = prodProj(tmp, i, len(ins.Results))
	}
	return instrWrap{bind: true, expr: callExpr, binder: tmp}, updates, nil
}

func prodProj(expr string, i, n int) string {
	if n == 2 {
		if i == 0 {
			return "(Prod.fst " + expr + ")"
		}
		return "(Prod.snd " + expr + ")"
	}
	if i == 0 {
		return "(Prod.fst " + expr + ")"
	}
	return prodProj("(Prod.snd "+expr+")", i-1, n-1)
}

func (fg *funcGen) instrExpr(ins *gosem.Instr, env map[gosem.ValueID]string) (string, bool, error) {
	rt, err := fg.resultTypeID(ins)
	if err != nil {
		return "", false, err
	}
	arg := func(i int) (string, error) {
		if i < 0 || i >= len(ins.Args) {
			return "", unsupportedf("instruction %q missing argument %d in %s", ins.Kind, i, fg.fn.ID)
		}
		return fg.exprOfValue(ins.Args[i], env)
	}
	switch ins.Kind {
	case gosem.OpZero:
		if err := fg.needArgs(ins, 0); err != nil {
			return "", false, err
		}
		e, err := fg.g.tg.zeroExpr(rt)
		return e, false, err
	case gosem.OpConvert:
		if err := fg.needArgs(ins, 1); err != nil {
			return "", false, err
		}
		a, err := arg(0)
		if err != nil {
			return "", false, err
		}
		ats, err := fg.argTypes(ins)
		if err != nil {
			return "", false, err
		}
		ak, err := fg.kindOf(ats[0])
		if err != nil {
			return "", false, err
		}
		rk, err := fg.kindOf(rt)
		if err != nil {
			return "", false, err
		}
		if ak != rk || ak == gosem.KindStruct || ak == gosem.KindPointer || ak == gosem.KindSlice || ak == gosem.KindMap {
			return "", false, unsupportedf("conversion from %s to %s is unsupported in %s", ats[0], rt, fg.fn.ID)
		}
		te, err := fg.g.tg.typeExpr(rt)
		if err != nil {
			return "", false, err
		}
		return "((" + a + ") : " + te + ")", false, nil
	case gosem.OpAdd, gosem.OpSub:
		if err := fg.needArgs(ins, 2); err != nil {
			return "", false, err
		}
		ats, err := fg.argTypes(ins)
		if err != nil {
			return "", false, err
		}
		if len(ats) != 2 {
			return "", false, unsupportedf("arithmetic arity in %s", fg.fn.ID)
		}
		for _, t := range ats {
			k, err := fg.kindOf(t)
			if err != nil {
				return "", false, err
			}
			if k != gosem.KindInt {
				return "", false, unsupportedf("arithmetic operand %s is not integer in %s", t, fg.fn.ID)
			}
		}
		a, err := arg(0)
		if err != nil {
			return "", false, err
		}
		b, err := arg(1)
		if err != nil {
			return "", false, err
		}
		rtName := "add"
		if ins.Kind == gosem.OpSub {
			rtName = "sub"
		}
		e := "(GoTT.Runtime.GoInt64." + rtName + " (" + a + ") (" + b + "))"
		return e, false, nil
	case gosem.OpMul, gosem.OpDiv, gosem.OpRem:
		return "", false, unsupportedf("integer arithmetic operation %q is unsupported in %s", ins.Kind, fg.fn.ID)
	case gosem.OpNeg:
		return "", false, unsupportedf("unary integer negation is unsupported in %s", fg.fn.ID)
	case gosem.OpAnd, gosem.OpOr, gosem.OpXor:
		if err := fg.needArgs(ins, 2); err != nil {
			return "", false, err
		}
		ats, err := fg.argTypes(ins)
		if err != nil {
			return "", false, err
		}
		for _, t := range ats {
			k, err := fg.kindOf(t)
			if err != nil {
				return "", false, err
			}
			if k != gosem.KindBool {
				return "", false, unsupportedf("bool op operand %s is not bool in %s", t, fg.fn.ID)
			}
		}
		a, err := arg(0)
		if err != nil {
			return "", false, err
		}
		b, err := arg(1)
		if err != nil {
			return "", false, err
		}
		switch ins.Kind {
		case gosem.OpAnd:
			return "((" + a + ") && (" + b + "))", false, nil
		case gosem.OpOr:
			return "((" + a + ") || (" + b + "))", false, nil
		default:
			return "(if (" + a + ") then !(" + b + ") else (" + b + "))", false, nil
		}
	case gosem.OpNot:
		if err := fg.needArgs(ins, 1); err != nil {
			return "", false, err
		}
		ats, err := fg.argTypes(ins)
		if err != nil {
			return "", false, err
		}
		k, err := fg.kindOf(ats[0])
		if err != nil {
			return "", false, err
		}
		if k != gosem.KindBool {
			return "", false, unsupportedf("not operand is not bool in %s", fg.fn.ID)
		}
		a, err := arg(0)
		if err != nil {
			return "", false, err
		}
		return "(!(" + a + "))", false, nil
	case gosem.OpEq, gosem.OpNe, gosem.OpLt, gosem.OpLe, gosem.OpGt, gosem.OpGe:
		if err := fg.needArgs(ins, 2); err != nil {
			return "", false, err
		}
		ats, err := fg.argTypes(ins)
		if err != nil {
			return "", false, err
		}
		k0, err := fg.kindOf(ats[0])
		if err != nil {
			return "", false, err
		}
		k1, err := fg.kindOf(ats[1])
		if err != nil {
			return "", false, err
		}
		if k0 != k1 {
			return "", false, unsupportedf("comparison operands have different kinds in %s", fg.fn.ID)
		}
		rk, err := fg.kindOf(rt)
		if err != nil {
			return "", false, err
		}
		if rk != gosem.KindBool {
			return "", false, unsupportedf("comparison result is not bool in %s", fg.fn.ID)
		}
		a, err := arg(0)
		if err != nil {
			return "", false, err
		}
		b, err := arg(1)
		if err != nil {
			return "", false, err
		}
		switch k0 {
		case gosem.KindBool:
			eq := "(decide ((" + a + ") = (" + b + ")))"
			switch ins.Kind {
			case gosem.OpEq:
				return eq, false, nil
			case gosem.OpNe:
				return "(!(" + eq + "))", false, nil
			default:
				return "", false, unsupportedf("ordered comparison on bool in %s", fg.fn.ID)
			}
		case gosem.KindInt:
			switch ins.Kind {
			case gosem.OpEq:
				return "(GoTT.Runtime.GoInt64.eq (" + a + ") (" + b + "))", false, nil
			case gosem.OpNe:
				return "(!(GoTT.Runtime.GoInt64.eq (" + a + ") (" + b + ")))", false, nil
			case gosem.OpLt:
				return "(GoTT.Runtime.GoInt64.lt (" + a + ") (" + b + "))", false, nil
			case gosem.OpLe:
				return "(GoTT.Runtime.GoInt64.le (" + a + ") (" + b + "))", false, nil
			case gosem.OpGt:
				return "(GoTT.Runtime.GoInt64.gt (" + a + ") (" + b + "))", false, nil
			case gosem.OpGe:
				return "(GoTT.Runtime.GoInt64.ge (" + a + ") (" + b + "))", false, nil
			}
		case gosem.KindString:
			switch ins.Kind {
			case gosem.OpEq:
				return "(GoTT.Runtime.GoString.eq (" + a + ") (" + b + "))", false, nil
			case gosem.OpNe:
				return "(!(GoTT.Runtime.GoString.eq (" + a + ") (" + b + ")))", false, nil
			default:
				return "", false, unsupportedf("ordered string comparison %q is unsupported in %s", ins.Kind, fg.fn.ID)
			}
		default:
			return "", false, unsupportedf("comparison on unsupported type %s in %s", ats[0], fg.fn.ID)
		}
	case gosem.OpStringConcat, gosem.OpStringEqualFold:
		if err := fg.needArgs(ins, 2); err != nil {
			return "", false, err
		}
		ats, err := fg.argTypes(ins)
		if err != nil {
			return "", false, err
		}
		for _, t := range ats {
			k, err := fg.kindOf(t)
			if err != nil {
				return "", false, err
			}
			if k != gosem.KindString {
				return "", false, unsupportedf("string op operand %s is not string in %s", t, fg.fn.ID)
			}
		}
		a, err := arg(0)
		if err != nil {
			return "", false, err
		}
		b, err := arg(1)
		if err != nil {
			return "", false, err
		}
		if ins.Kind == gosem.OpStringConcat {
			return "((" + a + ") ++ (" + b + "))", false, nil
		}
		return "(GoTT.Runtime.GoString.equalFold (" + a + ") (" + b + "))", false, nil
	case gosem.OpStringTrimSpace:
		if err := fg.needArgs(ins, 1); err != nil {
			return "", false, err
		}
		ats, err := fg.argTypes(ins)
		if err != nil {
			return "", false, err
		}
		k, err := fg.kindOf(ats[0])
		if err != nil {
			return "", false, err
		}
		if k != gosem.KindString {
			return "", false, unsupportedf("string op operand is not string in %s", fg.fn.ID)
		}
		a, err := arg(0)
		if err != nil {
			return "", false, err
		}
		return "(GoTT.Runtime.GoString.trimSpace (" + a + "))", false, nil
	case gosem.OpStringLen, gosem.OpStringHasPrefix, gosem.OpStringToLower, gosem.OpStringContains:
		return "", false, unsupportedf("string operation %q is unsupported in %s", ins.Kind, fg.fn.ID)
	case gosem.OpStructGet:
		if err := fg.needArgs(ins, 1); err != nil {
			return "", false, err
		}
		ats, err := fg.argTypes(ins)
		if err != nil {
			return "", false, err
		}
		field, fieldType, err := fg.g.tg.structFieldInfo(ats[0], ins.FieldIndex)
		if err != nil {
			return "", false, err
		}
		if fieldType != rt {
			return "", false, unsupportedf("structGet field type mismatch in %s", fg.fn.ID)
		}
		a, err := arg(0)
		if err != nil {
			return "", false, err
		}
		return "((" + a + ")." + field + ")", false, nil
	case gosem.OpStructUpdate:
		if err := fg.needArgs(ins, 2); err != nil {
			return "", false, err
		}
		ats, err := fg.argTypes(ins)
		if err != nil {
			return "", false, err
		}
		field, fieldType, err := fg.g.tg.structFieldInfo(ats[0], ins.FieldIndex)
		if err != nil {
			return "", false, err
		}
		if ats[1] != fieldType {
			return "", false, unsupportedf("structUpdate value type mismatch in %s", fg.fn.ID)
		}
		base, err := arg(0)
		if err != nil {
			return "", false, err
		}
		val, err := arg(1)
		if err != nil {
			return "", false, err
		}
		te, err := fg.g.tg.typeExpr(rt)
		if err != nil {
			return "", false, err
		}
		return "({ (" + base + ") with " + field + " := (" + val + ") } : " + te + ")", false, nil
	case gosem.OpPointer:
		if err := fg.needArgs(ins, 1); err != nil {
			return "", false, err
		}
		d, err := fg.g.tg.underlyingDef(rt)
		if err != nil {
			return "", false, err
		}
		if d.Kind != gosem.KindPointer {
			return "", false, unsupportedf("pointer instruction result %s is not pointer in %s", rt, fg.fn.ID)
		}
		elemTe, err := fg.g.tg.typeExpr(d.Elem)
		if err != nil {
			return "", false, err
		}
		a, err := arg(0)
		if err != nil {
			return "", false, err
		}
		return "((some (" + a + ")) : Option (" + elemTe + "))", false, nil
	case gosem.OpDeref:
		if err := fg.needArgs(ins, 1); err != nil {
			return "", false, err
		}
		a, err := arg(0)
		if err != nil {
			return "", false, err
		}
		m := fg.fresh("deref")
		e := "(match (" + a + ") with\n  | some " + m + " => GoTT.Runtime.Outcome.ok " + m + "\n  | none => GoTT.Runtime.Outcome.panic)"
		return e, true, nil
	case gosem.OpIsNil, gosem.OpIsNotNil:
		if err := fg.needArgs(ins, 1); err != nil {
			return "", false, err
		}
		ats, err := fg.argTypes(ins)
		if err != nil {
			return "", false, err
		}
		k, err := fg.kindOf(ats[0])
		if err != nil {
			return "", false, err
		}
		a, err := arg(0)
		if err != nil {
			return "", false, err
		}
		switch k {
		case gosem.KindPointer:
			if ins.Kind == gosem.OpIsNil {
				return "(match (" + a + ") with\n  | none => true\n  | some _ => false)", false, nil
			}
			return "(match (" + a + ") with\n  | none => false\n  | some _ => true)", false, nil
		case gosem.KindSlice, gosem.KindMap:
			if ins.Kind == gosem.OpIsNil {
				return "((" + a + ").isNil)", false, nil
			}
			return "(!((" + a + ").isNil))", false, nil
		default:
			return "", false, unsupportedf("nil check on non-nilable type %s in %s", ats[0], fg.fn.ID)
		}
	case gosem.OpSliceLit:
		d, err := fg.g.tg.underlyingDef(rt)
		if err != nil {
			return "", false, err
		}
		if d.Kind != gosem.KindSlice {
			return "", false, unsupportedf("sliceLit result is not slice in %s", fg.fn.ID)
		}
		elems := make([]string, len(ins.Args))
		for i := range ins.Args {
			e, err := arg(i)
			if err != nil {
				return "", false, err
			}
			elems[i] = "(" + e + ")"
		}
		te, err := fg.g.tg.typeExpr(rt)
		if err != nil {
			return "", false, err
		}
		return "((GoTT.Runtime.GoSlice.mk false [" + strings.Join(elems, ", ") + "]) : " + te + ")", false, nil
	case gosem.OpSliceMake:
		return "", false, unsupportedf("slice allocation %q is unsupported in %s", ins.Kind, fg.fn.ID)
	case gosem.OpSliceAppend, gosem.OpSliceAppendSlice:
		if err := fg.needArgs(ins, 2); err != nil {
			return "", false, err
		}
		base, err := arg(0)
		if err != nil {
			return "", false, err
		}
		second, err := arg(1)
		if err != nil {
			return "", false, err
		}
		te, err := fg.g.tg.typeExpr(rt)
		if err != nil {
			return "", false, err
		}
		var elemsExpr string
		if ins.Kind == gosem.OpSliceAppend {
			elemsExpr = "[(" + second + ")]"
		} else {
			elemsExpr = "((" + second + ").elems)"
		}
		return "((" + "GoTT.Runtime.GoSlice.append (" + base + ") " + elemsExpr + ") : " + te + ")", false, nil
	case gosem.OpSliceClone:
		if err := fg.needArgs(ins, 1); err != nil {
			return "", false, err
		}
		a, err := arg(0)
		if err != nil {
			return "", false, err
		}
		te, err := fg.g.tg.typeExpr(rt)
		if err != nil {
			return "", false, err
		}
		return "((GoTT.Runtime.GoSlice.clone (" + a + ")) : " + te + ")", false, nil
	case gosem.OpSliceLen:
		if err := fg.needArgs(ins, 1); err != nil {
			return "", false, err
		}
		a, err := arg(0)
		if err != nil {
			return "", false, err
		}
		return "(GoTT.Runtime.GoInt64.ofInt (GoTT.Runtime.GoSlice.len (" + a + ")))", false, nil
	case gosem.OpSliceGet:
		if err := fg.needArgs(ins, 2); err != nil {
			return "", false, err
		}
		s, err := arg(0)
		if err != nil {
			return "", false, err
		}
		idx, err := arg(1)
		if err != nil {
			return "", false, err
		}
		m := fg.fresh("sliceGet")
		e := "(match GoTT.Runtime.GoSlice.get? (" + s + ") (GoTT.Runtime.GoInt64.toInt (" + idx + ")) with\n" +
			"  | some " + m + " => GoTT.Runtime.Outcome.ok " + m + "\n" +
			"  | none => GoTT.Runtime.Outcome.panic)"
		return e, true, nil
	case gosem.OpSliceSet:
		return "", false, unsupportedf("slice element assignment %q is unsupported in %s", ins.Kind, fg.fn.ID)
	case gosem.OpMapMake:
		if len(ins.Args) > 1 {
			return "", false, unsupportedf("mapMake has too many args in %s", fg.fn.ID)
		}
		te, err := fg.g.tg.typeExpr(rt)
		if err != nil {
			return "", false, err
		}
		return "((GoTT.Runtime.GoMap.empty : " + te + "))", false, nil
	case gosem.OpMapLookupZero:
		if err := fg.needArgs(ins, 2); err != nil {
			return "", false, err
		}
		m, err := arg(0)
		if err != nil {
			return "", false, err
		}
		k, err := arg(1)
		if err != nil {
			return "", false, err
		}
		z, err := fg.g.tg.zeroExpr(rt)
		if err != nil {
			return "", false, err
		}
		b := fg.fresh("mapVal")
		e := "(match GoTT.Runtime.GoMap.lookup (" + m + ") (" + k + ") with\n" +
			"  | some " + b + " => " + b + "\n" +
			"  | none => " + z + ")"
		return e, false, nil
	case gosem.OpMapContains:
		return "", false, unsupportedf("map lookup with presence result %q is unsupported in %s", ins.Kind, fg.fn.ID)
	case gosem.OpMapInsert:
		if err := fg.needArgs(ins, 3); err != nil {
			return "", false, err
		}
		m, err := arg(0)
		if err != nil {
			return "", false, err
		}
		k, err := arg(1)
		if err != nil {
			return "", false, err
		}
		v, err := arg(2)
		if err != nil {
			return "", false, err
		}
		te, err := fg.g.tg.typeExpr(rt)
		if err != nil {
			return "", false, err
		}
		return "((GoTT.Runtime.GoMap.insert (" + m + ") (" + k + ") (" + v + ")) : " + te + ")", false, nil
	case gosem.OpMapDelete:
		return "", false, unsupportedf("map deletion %q is unsupported in %s", ins.Kind, fg.fn.ID)
	case gosem.OpMapLen:
		if err := fg.needArgs(ins, 1); err != nil {
			return "", false, err
		}
		m, err := arg(0)
		if err != nil {
			return "", false, err
		}
		return "(GoTT.Runtime.GoInt64.ofInt (GoTT.Runtime.GoMap.len (" + m + ")))", false, nil
	default:
		return "", false, unsupportedf("unsupported instruction %q in %s", ins.Kind, fg.fn.ID)
	}
	return "", false, unsupportedf("unsupported instruction %q in %s", ins.Kind, fg.fn.ID)
}

func (fg *funcGen) wrapInstrs(wraps []instrWrap, term string) (string, error) {
	expr := term
	for i := len(wraps) - 1; i >= 0; i-- {
		w := wraps[i]
		if w.bind {
			expr = "GoTT.Runtime.Outcome.bind (" + w.expr + ") (fun " + w.binder + " =>\n" + indentText(expr, "  ") + ")"
		} else {
			expr = "let " + w.binder + " := " + w.expr + "\n" + expr
		}
	}
	return expr, nil
}

// compile-time assertion that fmt remains used if future edits trim formatting.
var _ = fmt.Sprintf
