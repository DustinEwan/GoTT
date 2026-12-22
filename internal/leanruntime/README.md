# internal/leanruntime

GoTT-owned, pinned Lean 4.37 runtime module embedded as exact bytes.

## Files

- `GoTTRuntime.lean` — Lean module `GoTTRuntime`, root namespace `GoTT.Runtime`.
  No imports; every declaration is kernel-checked.
- `runtime.go` — Go embed and accessors.
- `runtime_test.go` — non-Lean unit tests (exact bytes, pinned SHA-256,
  declaration surface, forbidden-construct scan, accessor isolation).
- `runtime_real_test.go` — `//go:build leanbridge && linux` real-Lean test:
  compiles with `ELAN_TOOLCHAIN=leanprover/lean4:v4.37.0`, audits
  `#print axioms` for all public symbols, and checks runtime semantics.

## Go API

Constants: `ModuleName` (`GoTTRuntime`), `FileName` (`GoTTRuntime.lean`),
`Namespace` (`GoTT.Runtime`), `PinnedLeanToolchain`
(`leanprover/lean4:v4.37.0`).

Functions:

- `Source() []byte` — fresh copy of the exact embedded Lean bytes.
- `SourceString() string` — exact embedded source text.
- `SourceSHA256() string` — lowercase hex SHA-256 of the source.
- `SourceSHA256Bytes() [sha256.Size]byte` — raw digest.
- `SourceAndSHA256() ([]byte, string)` — source copy and hex digest.

## Lean API (`GoTT.Runtime`)

- `inductive Outcome (α : Type) | ok (value : α) | panic`
  - `Outcome.bind` plus the `[simp]` lemma `bind_ok`.
- `structure GoInt64 where bits : BitVec 64`
  deriving `DecidableEq, Repr, Inhabited`.
  - `GoInt64.ofInt : Int -> GoInt64` (mod 2^64 then signed `BitVec.toInt`).
  - `GoInt64.toInt : GoInt64 -> Int` (signed 64-bit value).
  - `add`, `sub` (two's-complement wrapping).
  - `eq`, `lt`, `le`, `gt`, `ge : GoInt64 -> GoInt64 -> Bool`.
- `abbrev GoString := List UInt8`
  - `eq` (decidable byte equality).
  - `trimSpace` (ASCII tab/LF/VT/FF/CR/space at both ends).
  - `equalFold` (ASCII `A`-`Z` folding only).
  - The ASCII helpers are exact on ASCII byte strings; applications that use
    them must explicitly constrain their proof domain to ASCII and state that
    assumption in their app-owned specification/proof.
- `structure GoSlice (α : Type) where isNil : Bool := false; elems : List α := []`
  deriving `Inhabited`.
  - `nil` has `isNil := true`.
  - `len`, `get?` (negative/out-of-range -> `none`), `clone` (preserves
    `isNil`).
  - `append : GoSlice α -> List α -> GoSlice α`: appending to a nil slice with
    no elements keeps it nil; any element makes the result non-nil.
- `structure GoMap (K V : Type) [DecidableEq K] where isNil : Bool := false; entries : List (K × V) := []`
  deriving `Inhabited`.
  - `nil`, `empty`; `lookup : GoMap K V -> K -> Option V`.
  - `insert` replaces an existing key and returns a non-nil map (inserting into
    a nil map allocates one); `len : Int`.
  - No iteration helpers.

The runtime deliberately omits speculative operations, types, and lemmas that
no self-contained driver, proof, or lowering path uses; the lowerer rejects the
removed semantic IR counterparts with `ErrUnsupported`. The only retained proof
lemmas are those used by the self-contained proofs/witnesses:
`Outcome.bind_ok`, `GoInt64.lt_iff`, `GoSlice.len_nil`, `GoSlice.len_mk`,
`GoSlice.get?_map`, `GoSlice.len_map`, and `GoMap.len_empty`.

## Axiom audit

The real-Lean test asserts that every audited public declaration has zero
axiom dependencies (standard core axioms only through ordinary proof terms).
