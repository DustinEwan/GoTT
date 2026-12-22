// Package gosem extracts a versioned, source-identified semantic IR for a
// deliberately small, pure Go subset. It uses go/packages and go/ssa for
// loading and control-flow extraction, then normalizes memory operations and
// partial operations into an explicit functional semantic representation.
//
// The package is fail-closed: unsupported Go features are rejected with an
// error wrapping ErrUnsupported rather than being approximated.
package gosem

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"sort"
)

// Schema identifies the semantic IR schema version. Any incompatible change to
// the IR representation must change this string.
const Schema = "gottt.gosem.v1"

// ErrUnsupported is wrapped by every rejection of an unsupported Go construct
// or unproven semantic property.
var ErrUnsupported = errors.New("gosem: unsupported Go semantic feature")

// TypeID identifies a type in a Module's type graph. IDs are deterministic,
// canonical strings.
type TypeID string

// Builtin type IDs.
const (
	TypeBool   TypeID = "bool"
	TypeInt64  TypeID = "int64"
	TypeString TypeID = "string"
)

// TypeKind identifies the shape of a type definition.
type TypeKind string

const (
	KindBool    TypeKind = "bool"
	KindInt     TypeKind = "int"
	KindString  TypeKind = "string"
	KindNamed   TypeKind = "named"
	KindStruct  TypeKind = "struct"
	KindPointer TypeKind = "pointer"
	KindSlice   TypeKind = "slice"
	KindMap     TypeKind = "map"
)

// Field describes one field of a named struct type. Fields are in declaration
// order, which is also the Go and generated Lean constructor order.
type Field struct {
	Name string `json:"name"`
	Type TypeID `json:"type"`
}

// TypeDef describes one reachable type. Primitive, composite, and named types
// are all present in Module.Types. Named structs use KindStruct with Name and
// Package set. Named basics, named slices, named maps, and named pointers use
// KindNamed with Underlying set.
type TypeDef struct {
	ID         TypeID   `json:"id"`
	Kind       TypeKind `json:"kind"`
	Name       string   `json:"name,omitempty"`
	Package    string   `json:"package,omitempty"`
	Underlying TypeID   `json:"underlying,omitempty"`
	IntWidth   int      `json:"intWidth,omitempty"`
	Elem       TypeID   `json:"elem,omitempty"`
	Key        TypeID   `json:"key,omitempty"`
	Fields     []Field  `json:"fields,omitempty"`
}

// SourcePos identifies a source location. File is a package-relative base
// file name so canonical hashes do not embed temporary absolute paths.
type SourcePos struct {
	File   string `json:"file,omitempty"`
	Line   int    `json:"line,omitempty"`
	Column int    `json:"column,omitempty"`
}

// SourceFile records exact source bytes by content hash.
type SourceFile struct {
	Name   string `json:"name"`
	SHA256 string `json:"sha256"`
	// Path is diagnostic metadata and is deliberately excluded from canonical
	// serialization and hashing.
	Path string `json:"-"`
}

// PackageInfo identifies the Go package containing the extracted closure.
type PackageInfo struct {
	Path string `json:"path"`
	Name string `json:"name"`
}

// ValueID identifies a function-local semantic value.
type ValueID string

// BlockID identifies a function-local basic block.
type BlockID string

// ValueKind describes how a semantic value is produced.
type ValueKind string

const (
	ValueParam  ValueKind = "param"
	ValueConst  ValueKind = "const"
	ValueResult ValueKind = "result"
	ValuePhi    ValueKind = "phi"
)

// ConstKind identifies the payload of a Const.
type ConstKind string

const (
	ConstBool   ConstKind = "bool"
	ConstInt    ConstKind = "int"
	ConstString ConstKind = "string"
	ConstNil    ConstKind = "nil"
	ConstZero   ConstKind = "zero"
)

// Const is a constant payload. Only the field selected by Kind is meaningful.
type Const struct {
	Kind   ConstKind `json:"kind"`
	Bool   bool      `json:"bool,omitempty"`
	Int    int64     `json:"int,omitempty"`
	String string    `json:"string,omitempty"`
}

// Value is a typed function-local value.
type Value struct {
	ID         ValueID   `json:"id"`
	Type       TypeID    `json:"type"`
	Kind       ValueKind `json:"kind"`
	Const      *Const    `json:"const,omitempty"`
	ParamIndex int       `json:"paramIndex,omitempty"`
}

// Op is a semantic instruction operation. The set is intentionally small and
// maps directly to explicit Go semantics in the Lean lowering.
type Op string

const (
	OpPhi Op = "phi"

	OpZero    Op = "zero"
	OpConvert Op = "convert"

	OpAdd Op = "add"
	OpSub Op = "sub"
	OpMul Op = "mul"
	OpDiv Op = "div"
	OpRem Op = "rem"
	OpNeg Op = "neg"

	OpEq Op = "eq"
	OpNe Op = "ne"
	OpLt Op = "lt"
	OpLe Op = "le"
	OpGt Op = "gt"
	OpGe Op = "ge"

	OpAnd Op = "and"
	OpOr  Op = "or"
	OpXor Op = "xor"
	OpNot Op = "not"

	OpStringConcat    Op = "stringConcat"
	OpStringLen       Op = "stringLen"
	OpStringTrimSpace Op = "stringTrimSpace"
	OpStringEqualFold Op = "stringEqualFold"
	OpStringHasPrefix Op = "stringHasPrefix"
	OpStringToLower   Op = "stringToLower"
	OpStringContains  Op = "stringContains"

	OpStructGet    Op = "structGet"
	OpStructUpdate Op = "structUpdate"
	OpPointer      Op = "pointer"
	OpDeref        Op = "deref"
	OpIsNil        Op = "isNil"
	OpIsNotNil     Op = "isNotNil"

	OpSliceLit         Op = "sliceLit"
	OpSliceMake        Op = "sliceMake"
	OpSliceAppend      Op = "sliceAppend"
	OpSliceAppendSlice Op = "sliceAppendSlice"
	OpSliceClone       Op = "sliceClone"
	OpSliceLen         Op = "sliceLen"
	OpSliceGet         Op = "sliceGet"
	OpSliceSet         Op = "sliceSet"

	OpMapMake       Op = "mapMake"
	OpMapLookupZero Op = "mapLookupZero"
	OpMapContains   Op = "mapContains"
	OpMapInsert     Op = "mapInsert"
	OpMapDelete     Op = "mapDelete"
	OpMapLen        Op = "mapLen"

	OpCall Op = "call"
)

// PhiInput names one predecessor edge of a phi value.
type PhiInput struct {
	Block BlockID `json:"block"`
	Value ValueID `json:"value"`
}

// Instr is one semantic instruction. Most operations have exactly one result;
// calls may have zero or multiple results (one per Go result value), in which
// case Results is ordered by Go result position. FieldIndex is used by
// OpStructGet and OpStructUpdate. Callee is the target Function.ID for OpCall.
type Instr struct {
	Kind       Op         `json:"kind"`
	Results    []ValueID  `json:"results,omitempty"`
	Args       []ValueID  `json:"args,omitempty"`
	Callee     string     `json:"callee,omitempty"`
	FieldIndex int        `json:"fieldIndex,omitempty"`
	FieldName  string     `json:"fieldName,omitempty"`
	PhiInputs  []PhiInput `json:"phiInputs,omitempty"`
	Source     SourcePos  `json:"source"`
}

// TermKind describes a basic block terminator.
type TermKind string

const (
	TermJump   TermKind = "jump"
	TermBranch TermKind = "branch"
	TermReturn TermKind = "return"
	TermPanic  TermKind = "panic"
)

// Terminator ends a basic block.
type Terminator struct {
	Kind    TermKind  `json:"kind"`
	Cond    ValueID   `json:"cond,omitempty"`
	IfTrue  BlockID   `json:"ifTrue,omitempty"`
	IfFalse BlockID   `json:"ifFalse,omitempty"`
	Target  BlockID   `json:"target,omitempty"`
	Results []ValueID `json:"results,omitempty"`
	Source  SourcePos `json:"source"`
}

// Block is one basic block of a function CFG. Phis are at block entry and are
// edge-substituted by their predecessor BlockID.
type Block struct {
	ID     BlockID    `json:"id"`
	Phis   []Instr    `json:"phis,omitempty"`
	Instrs []Instr    `json:"instrs,omitempty"`
	Term   Terminator `json:"term"`
	Source SourcePos  `json:"source"`
}

// Param describes a function parameter. For a method, the explicit receiver is
// Params[0] with Receiver set.
type Param struct {
	Name     string `json:"name"`
	Type     TypeID `json:"type"`
	Receiver bool   `json:"receiver,omitempty"`
}

// LoopInfo describes a recognized finite counted loop. The header block has a
// single outside predecessor and a single back-edge predecessor. The loop
// condition is a strict comparison (Lt with step +1, or Gt with step -1) of
// ConditionValue against Bound. The induction header phi is advanced by Step
// on each back edge.
type LoopInfo struct {
	Header         BlockID   `json:"header"`
	Latch          BlockID   `json:"latch"`
	Latches        []BlockID `json:"latches"`
	BodyEntry      BlockID   `json:"bodyEntry"`
	Exit           BlockID   `json:"exit"`
	InductionPhi   ValueID   `json:"inductionPhi"`
	ConditionValue ValueID   `json:"conditionValue"`
	Bound          ValueID   `json:"bound"`
	Compare        Op        `json:"compare"`        // OpLt or OpGt
	Step           int       `json:"step"`           // +1 or -1
	ConditionDelta int       `json:"conditionDelta"` // offset from InductionPhi to ConditionValue (0, Step)
}

// Recursion describes a recognized structurally decreasing self-recursion.
// DecreasingParam is the parameter index whose value is strictly decreased by
// every self call and is guarded against non-positive values before recursion.
type Recursion struct {
	DecreasingParam int `json:"decreasingParam"`
	SelfCalls       int `json:"selfCalls"`
}

// Function is one extracted Go function or method declaration. Method
// receivers are explicit Params[0] entries.
type Function struct {
	ID           string     `json:"id"`
	PackagePath  string     `json:"packagePath"`
	Name         string     `json:"name"`
	ReceiverType string     `json:"receiverType,omitempty"`
	Params       []Param    `json:"params"`
	Results      []TypeID   `json:"results"`
	Values       []Value    `json:"values"`
	Blocks       []Block    `json:"blocks"`
	Entry        BlockID    `json:"entry"`
	Source       SourcePos  `json:"source"`
	Loops        []LoopInfo `json:"loops,omitempty"`
	Recursion    *Recursion `json:"recursion,omitempty"`
}

// Module is the complete extracted semantic module for an entrypoint and its
// statically reachable same-package pure helper closure.
type Module struct {
	Schema    string       `json:"schema"`
	Package   PackageInfo  `json:"package"`
	Sources   []SourceFile `json:"sources"`
	Types     []TypeDef    `json:"types"`
	Entry     string       `json:"entry"`
	Functions []Function   `json:"functions"`
}

// CanonicalBytes returns a deterministic JSON encoding of the module. Paths
// that are diagnostic-only are excluded by the SourceFile json tag.
func (m *Module) CanonicalBytes() ([]byte, error) {
	if m == nil {
		return nil, fmt.Errorf("gosem: nil module")
	}
	copyForHash := *m
	// Ensure slices are in canonical order without mutating the caller.
	fns := append([]Function(nil), m.Functions...)
	sort.Slice(fns, func(i, j int) bool { return fns[i].ID < fns[j].ID })
	copyForHash.Functions = fns
	types := append([]TypeDef(nil), m.Types...)
	sort.Slice(types, func(i, j int) bool { return types[i].ID < types[j].ID })
	copyForHash.Types = types
	sources := append([]SourceFile(nil), m.Sources...)
	sort.Slice(sources, func(i, j int) bool {
		if sources[i].Name != sources[j].Name {
			return sources[i].Name < sources[j].Name
		}
		return sources[i].SHA256 < sources[j].SHA256
	})
	copyForHash.Sources = sources
	return json.Marshal(&copyForHash)
}

// Hash returns the SHA-256 of CanonicalBytes as lower-case hex.
func (m *Module) Hash() (string, error) {
	data, err := m.CanonicalBytes()
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(data)
	return hex.EncodeToString(sum[:]), nil
}

// HashFileBytes returns the lower-case hex SHA-256 digest of data.
func HashFileBytes(data []byte) string {
	sum := sha256.Sum256(data)
	return hex.EncodeToString(sum[:])
}

// Validate performs structural validation of a semantic module. It rejects
// dangling references, malformed phis/terminators, unknown operations, and
// duplicate IDs.
func (m *Module) Validate() error {
	if m == nil {
		return fmt.Errorf("gosem: nil module")
	}
	if m.Schema != Schema {
		return fmt.Errorf("gosem: unsupported module schema %q", m.Schema)
	}
	if m.Package.Path == "" || m.Package.Name == "" {
		return fmt.Errorf("gosem: missing package identity")
	}
	typeIDs := make(map[TypeID]bool, len(m.Types))
	for i := range m.Types {
		t := m.Types[i]
		if t.ID == "" {
			return fmt.Errorf("gosem: type with empty ID")
		}
		if typeIDs[t.ID] {
			return fmt.Errorf("gosem: duplicate type ID %q", t.ID)
		}
		typeIDs[t.ID] = true
	}
	for i := range m.Types {
		t := m.Types[i]
		checkTypeRef := func(kind string, id TypeID) error {
			if id == "" || !typeIDs[id] {
				return fmt.Errorf("gosem: type %q has dangling %s %q", t.ID, kind, id)
			}
			return nil
		}
		switch t.Kind {
		case KindBool, KindString:
		case KindInt:
			if t.IntWidth != 64 {
				return fmt.Errorf("gosem: type %q has unsupported integer width %d", t.ID, t.IntWidth)
			}
		case KindNamed:
			if t.Name == "" || t.Package == "" {
				return fmt.Errorf("gosem: named type %q lacks name/package", t.ID)
			}
			if err := checkTypeRef("underlying", t.Underlying); err != nil {
				return err
			}
		case KindStruct:
			if t.Name == "" || t.Package == "" {
				return fmt.Errorf("gosem: struct type %q lacks name/package", t.ID)
			}
			seen := map[string]bool{}
			for _, f := range t.Fields {
				if f.Name == "" || seen[f.Name] {
					return fmt.Errorf("gosem: struct type %q has invalid field name %q", t.ID, f.Name)
				}
				seen[f.Name] = true
				if err := checkTypeRef("field "+f.Name, f.Type); err != nil {
					return err
				}
			}
		case KindPointer, KindSlice:
			if err := checkTypeRef("element", t.Elem); err != nil {
				return err
			}
		case KindMap:
			if err := checkTypeRef("key", t.Key); err != nil {
				return err
			}
			if err := checkTypeRef("element", t.Elem); err != nil {
				return err
			}
		default:
			return fmt.Errorf("gosem: type %q has unknown kind %q", t.ID, t.Kind)
		}
	}
	if len(m.Functions) == 0 {
		return fmt.Errorf("gosem: module has no functions")
	}
	fnIDs := make(map[string]bool, len(m.Functions))
	for i := range m.Functions {
		f := &m.Functions[i]
		if f.ID == "" {
			return fmt.Errorf("gosem: function with empty ID")
		}
		if fnIDs[f.ID] {
			return fmt.Errorf("gosem: duplicate function ID %q", f.ID)
		}
		fnIDs[f.ID] = true
	}
	if !fnIDs[m.Entry] {
		return fmt.Errorf("gosem: entry %q is not a module function", m.Entry)
	}
	for i := range m.Functions {
		f := &m.Functions[i]
		if err := validateFunction(f, typeIDs, fnIDs); err != nil {
			return err
		}
	}
	return nil
}

func validateFunction(f *Function, typeIDs map[TypeID]bool, fnIDs map[string]bool) error {
	checkType := func(id TypeID) error {
		if !typeIDs[id] {
			return fmt.Errorf("gosem: function %q references unknown type %q", f.ID, id)
		}
		return nil
	}
	values := make(map[ValueID]Value, len(f.Values))
	for _, p := range f.Params {
		if err := checkType(p.Type); err != nil {
			return err
		}
	}
	for _, r := range f.Results {
		if err := checkType(r); err != nil {
			return err
		}
	}
	for i, v := range f.Values {
		if v.ID == "" {
			return fmt.Errorf("gosem: function %q has value with empty ID", f.ID)
		}
		if _, dup := values[v.ID]; dup {
			return fmt.Errorf("gosem: function %q has duplicate value %q", f.ID, v.ID)
		}
		if err := checkType(v.Type); err != nil {
			return err
		}
		if v.Kind == ValueParam && (v.ParamIndex < 0 || v.ParamIndex >= len(f.Params)) {
			return fmt.Errorf("gosem: function %q param value %q has bad index %d", f.ID, v.ID, v.ParamIndex)
		}
		if v.Kind == ValueConst && v.Const == nil {
			return fmt.Errorf("gosem: function %q const value %q lacks payload", f.ID, v.ID)
		}
		if v.Kind != ValueConst && v.Const != nil {
			return fmt.Errorf("gosem: function %q non-const value %q has const payload", f.ID, v.ID)
		}
		if v.Kind == ValueParam && i != v.ParamIndex {
			return fmt.Errorf("gosem: function %q params must be the first values in order", f.ID)
		}
		values[v.ID] = v
	}
	if len(f.Values) < len(f.Params) {
		return fmt.Errorf("gosem: function %q has fewer values than params", f.ID)
	}
	blocks := make(map[BlockID]*Block, len(f.Blocks))
	for i := range f.Blocks {
		b := &f.Blocks[i]
		if b.ID == "" {
			return fmt.Errorf("gosem: function %q has block with empty ID", f.ID)
		}
		if _, dup := blocks[b.ID]; dup {
			return fmt.Errorf("gosem: function %q has duplicate block %q", f.ID, b.ID)
		}
		blocks[b.ID] = b
	}
	if f.Entry == "" || blocks[f.Entry] == nil {
		return fmt.Errorf("gosem: function %q has invalid entry %q", f.ID, f.Entry)
	}
	defined := make(map[ValueID]BlockID)
	checkInstr := func(b *Block, ins *Instr, phi bool) error {
		if !knownOp(ins.Kind) {
			return fmt.Errorf("gosem: function %q block %q has unknown op %q", f.ID, b.ID, ins.Kind)
		}
		if phi != (ins.Kind == OpPhi) {
			return fmt.Errorf("gosem: function %q block %q has misplaced phi op", f.ID, b.ID)
		}
		for _, arg := range ins.Args {
			if _, ok := values[arg]; !ok {
				return fmt.Errorf("gosem: function %q block %q op %q references unknown arg %q", f.ID, b.ID, ins.Kind, arg)
			}
		}
		if ins.Kind == OpCall {
			if !fnIDs[ins.Callee] {
				return fmt.Errorf("gosem: function %q calls unknown callee %q", f.ID, ins.Callee)
			}
		} else if ins.Callee != "" {
			return fmt.Errorf("gosem: function %q non-call op %q has callee", f.ID, ins.Kind)
		}
		if ins.Kind == OpPhi {
			if len(ins.Results) != 1 {
				return fmt.Errorf("gosem: function %q phi must have one result", f.ID)
			}
			if len(ins.PhiInputs) == 0 {
				return fmt.Errorf("gosem: function %q phi %q has no inputs", f.ID, ins.Results[0])
			}
			for _, in := range ins.PhiInputs {
				if blocks[in.Block] == nil {
					return fmt.Errorf("gosem: function %q phi references unknown block %q", f.ID, in.Block)
				}
				if _, ok := values[in.Value]; !ok {
					return fmt.Errorf("gosem: function %q phi references unknown value %q", f.ID, in.Value)
				}
			}
		}
		for _, result := range ins.Results {
			v, ok := values[result]
			if !ok {
				return fmt.Errorf("gosem: function %q block %q produces unknown result %q", f.ID, b.ID, result)
			}
			if _, dup := defined[result]; dup {
				return fmt.Errorf("gosem: function %q value %q has multiple definitions", f.ID, result)
			}
			if phi && v.Kind != ValuePhi {
				return fmt.Errorf("gosem: function %q phi result %q has kind %s", f.ID, result, v.Kind)
			}
			if !phi && v.Kind != ValueResult {
				// Call results may have kind ValueResult; non-call results too.
				return fmt.Errorf("gosem: function %q instruction result %q has kind %s", f.ID, result, v.Kind)
			}
			defined[result] = b.ID
		}
		return nil
	}
	for i := range f.Blocks {
		b := &f.Blocks[i]
		for j := range b.Phis {
			if err := checkInstr(b, &b.Phis[j], true); err != nil {
				return err
			}
		}
		for j := range b.Instrs {
			if err := checkInstr(b, &b.Instrs[j], false); err != nil {
				return err
			}
		}
		switch b.Term.Kind {
		case TermJump:
			if blocks[b.Term.Target] == nil {
				return fmt.Errorf("gosem: function %q block %q jumps to unknown %q", f.ID, b.ID, b.Term.Target)
			}
		case TermBranch:
			if _, ok := values[b.Term.Cond]; !ok {
				return fmt.Errorf("gosem: function %q block %q branch references unknown cond %q", f.ID, b.ID, b.Term.Cond)
			}
			if blocks[b.Term.IfTrue] == nil || blocks[b.Term.IfFalse] == nil {
				return fmt.Errorf("gosem: function %q block %q branch has unknown successor", f.ID, b.ID)
			}
		case TermReturn:
			for _, r := range b.Term.Results {
				if _, ok := values[r]; !ok {
					return fmt.Errorf("gosem: function %q block %q return references unknown value %q", f.ID, b.ID, r)
				}
			}
		case TermPanic:
		default:
			return fmt.Errorf("gosem: function %q block %q has unknown terminator %q", f.ID, b.ID, b.Term.Kind)
		}
	}
	// Every non-param value must be defined by a block.
	for id, v := range values {
		if v.Kind == ValueParam || v.Kind == ValueConst {
			continue
		}
		if _, ok := defined[id]; !ok {
			return fmt.Errorf("gosem: function %q value %q has no definition", f.ID, id)
		}
	}
	return nil
}

func knownOp(op Op) bool {
	switch op {
	case OpPhi, OpZero, OpConvert,
		OpAdd, OpSub, OpMul, OpDiv, OpRem, OpNeg,
		OpEq, OpNe, OpLt, OpLe, OpGt, OpGe,
		OpAnd, OpOr, OpXor, OpNot,
		OpStringConcat, OpStringLen, OpStringTrimSpace, OpStringEqualFold,
		OpStringHasPrefix, OpStringToLower, OpStringContains,
		OpStructGet, OpStructUpdate, OpPointer, OpDeref, OpIsNil, OpIsNotNil,
		OpSliceLit, OpSliceMake, OpSliceAppend, OpSliceAppendSlice, OpSliceClone,
		OpSliceLen, OpSliceGet, OpSliceSet,
		OpMapMake, OpMapLookupZero, OpMapContains, OpMapInsert, OpMapDelete, OpMapLen,
		OpCall:
		return true
	default:
		return false
	}
}
