/-!
GoTTRuntime: the pinned, pure Lean runtime library that models the Go values
and operations supported by GoTT's generalized verifier.

Every declaration in this file is plain Lean and is checked by the kernel.
The file imports no modules and uses only the core prelude. The string helpers
are exact for ASCII byte strings; applications that use them must constrain
their proof domain to ASCII and state that assumption explicitly.
-/

namespace GoTT.Runtime

/-! ## Outcome -/

inductive Outcome (α : Type) where
  | ok (value : α)
  | panic
  deriving Repr, DecidableEq

namespace Outcome

protected def bind {α β : Type} (o : Outcome α) (f : α → Outcome β) : Outcome β :=
  match o with
  | .ok value => f value
  | .panic => .panic

@[simp] theorem bind_ok {α β : Type} (value : α) (f : α → Outcome β) :
    Outcome.bind (Outcome.ok value) f = f value := rfl

end Outcome

/-! ## Internal list helpers -/

private def listGet? {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: as, n + 1 => listGet? as n

/-! ## GoInt64 -/

structure GoInt64 where
  bits : BitVec 64
  deriving DecidableEq, Repr, Inhabited

namespace GoInt64

private def modulus : Int := 18446744073709551616

def ofInt (n : Int) : GoInt64 :=
  ⟨BitVec.ofNat 64 (Int.emod n modulus).toNat⟩

def toInt (x : GoInt64) : Int :=
  x.bits.toInt

def add (a b : GoInt64) : GoInt64 :=
  ⟨a.bits + b.bits⟩

def sub (a b : GoInt64) : GoInt64 :=
  ⟨a.bits - b.bits⟩

def eq (a b : GoInt64) : Bool :=
  decide (a = b)

def lt (a b : GoInt64) : Bool :=
  decide (a.toInt < b.toInt)

def le (a b : GoInt64) : Bool :=
  decide (a.toInt ≤ b.toInt)

def gt (a b : GoInt64) : Bool :=
  decide (a.toInt > b.toInt)

def ge (a b : GoInt64) : Bool :=
  decide (a.toInt ≥ b.toInt)

@[simp] theorem lt_iff (a b : GoInt64) :
    GoInt64.lt a b = true ↔ a.toInt < b.toInt := by
  unfold GoInt64.lt
  exact ⟨of_decide_eq_true, decide_eq_true⟩

end GoInt64

/-! ## GoString -/

abbrev GoString := List UInt8

namespace GoString

private def isSpaceByte (b : UInt8) : Bool :=
  b.toNat == 32 || b.toNat == 9 || b.toNat == 10 ||
    b.toNat == 11 || b.toNat == 12 || b.toNat == 13

private def asciiLowerByte (b : UInt8) : UInt8 :=
  if 65 ≤ b.toNat ∧ b.toNat ≤ 90 then UInt8.ofNat (b.toNat + 32) else b

private def trimLeftAux : GoString → GoString
  | [] => []
  | b :: bs => if isSpaceByte b then trimLeftAux bs else b :: bs

def eq (a b : GoString) : Bool :=
  decide (a = b)

private def trimRightAux (s : GoString) : GoString :=
  (trimLeftAux s.reverse).reverse

/-- Trims leading and trailing ASCII whitespace bytes (tab, LF, VT, FF, CR, space). -/
def trimSpace (s : GoString) : GoString :=
  trimLeftAux (trimRightAux s)

def equalFold : GoString → GoString → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      (asciiLowerByte a).toNat == (asciiLowerByte b).toNat && equalFold as bs

end GoString

/-! ## GoSlice -/

structure GoSlice (α : Type) where
  isNil : Bool := false
  elems : List α := []
  deriving Inhabited

namespace GoSlice

variable {α : Type}

def nil : GoSlice α :=
  { isNil := true, elems := [] }

def len (s : GoSlice α) : Int :=
  Int.ofNat s.elems.length

def get? (s : GoSlice α) (i : Int) : Option α :=
  if i < 0 then none else listGet? s.elems i.toNat

/-- Appends elements. A nil slice with no elements stays nil; any element makes the result non-nil. -/
def append (s : GoSlice α) (xs : List α) : GoSlice α :=
  match xs with
  | [] => s
  | _ :: _ => { isNil := false, elems := s.elems ++ xs }

def clone (s : GoSlice α) : GoSlice α :=
  { isNil := s.isNil, elems := s.elems }

@[simp] theorem len_nil : len (nil : GoSlice α) = 0 := rfl

@[simp] theorem len_mk (isNil : Bool) (elems : List α) :
    len (GoSlice.mk isNil elems) = Int.ofNat elems.length := rfl

private theorem listGet?_map (f : α → β) : ∀ (xs : List α) (n : Nat),
    listGet? (xs.map f) n = (listGet? xs n).map f
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, n + 1 => listGet?_map f xs n

theorem get?_map (s : GoSlice α) (f : α → β) (i : Int) :
    get? { isNil := s.isNil, elems := s.elems.map f } i =
      (get? s i).map f := by
  unfold get?
  by_cases h : i < 0
  · rw [ite_eq_left h, ite_eq_left h]
    rfl
  · rw [ite_eq_right (by simpa using h), ite_eq_right (by simpa using h)]
    exact listGet?_map f s.elems i.toNat

@[simp] theorem len_map (s : GoSlice α) (f : α → β) :
    len { isNil := s.isNil, elems := s.elems.map f } = len s := by
  simp [len]

end GoSlice

/-! ## GoMap -/

structure GoMap (K V : Type) [DecidableEq K] where
  isNil : Bool := false
  entries : List (K × V) := []
  deriving Inhabited

namespace GoMap

variable {K V : Type} [DecidableEq K]

def nil : GoMap K V :=
  { isNil := true, entries := [] }

def empty : GoMap K V :=
  { isNil := false, entries := [] }

def lookup (m : GoMap K V) (k : K) : Option V :=
  match m.entries.find? (fun p => decide (p.1 = k)) with
  | some p => some p.2
  | none => none

/-- Inserts or replaces one key. The result is non-nil; inserting into a nil map allocates one. -/
def insert (m : GoMap K V) (k : K) (v : V) : GoMap K V :=
  { isNil := false,
    entries := (k, v) :: m.entries.filter (fun p => decide (p.1 ≠ k)) }

def len (m : GoMap K V) : Int :=
  Int.ofNat m.entries.length

@[simp] theorem len_empty : len (empty : GoMap K V) = 0 := rfl


end GoMap

end GoTT.Runtime
