# Rollout example

This self-contained GoTT driver example exercises a pure state transition
returning a new state value: cloned slices, fresh slice appends, a local
non-iterated map, a range loop, and structurally shrinking recursive helpers.
The Go implementation and Lean model/specification/proof are app-owned; GoTT
owns extraction, lowering, runtime semantics, and verification.

## Go entrypoint

Package: `github.com/DustinEwan/GoTT/examples/selfcontained/rollout`

```go
type Unit struct {
    ID       string
    Ready    bool
    Revision int
}

type State struct {
    Epoch   int
    Units   []Unit
    Failed  []string
    Blocked bool
}

func ApplyRollout(state State, updates []Unit, blockedID string) State
```

`ApplyRollout` returns a new state and never mutates its inputs:

- `Units` starts as `slices.Clone(state.Units)`, so updating an existing unit
  writes only to the fresh copy.
- New units and newly failed IDs append to fresh slices (`Failed` starts as a
  fresh non-nil `[]string{}`).
- `seen := map[string]bool{}` is a local map used only for lookup, insertion,
  and `len(seen)`; it is never ranged over.
- `containsID` is countdown-recursive on the slice length (`remaining`), and
  `upsertUnit` uses a fuel/remaining recursive scan to update or append.
- `ApplyRollout` uses a counted/range loop over `updates` to deduplicate and
  apply updates; direct Go tests in `app_test.go` cover updates, deduplication,
  blocking, freshness, and non-mutation.

## App-owned Lean model, specification, and proof

`gottspec/model/RolloutModel.lean` imports `GoTTRuntime` and
`GoTTGenerated.Types` value types directly (this is an approved
value-representation choice to avoid an unverified conversion bridge). It
defines:

- `RolloutModel` helpers `updatedUnit`, structurally fuel-decreasing
  `containsFromAux`/`upsertFromAux`, their `*Safe` partiality predicates,
  `containsID`, `upsertUnit`, `finalize`, `applyRolloutLoop`,
  `applyRolloutLoopSafe`, `applyRollout`, and `applyRolloutSafe`.
- Axiom-free model properties `applyRollout_empty` and
  `applyRollout_preserves_blocked`.
- Working over `GoTTGenerated.Types` shapes (`GoSlice`, `GoMap`, `GoInt64`,
  `GoString`) preserves exact runtime semantics for the proof.

`gottspec/GoTTAppSpec.lean` defines `domain := RolloutModel.applyRolloutSafe
inputs.state inputs.updates inputs.blockedID`, provides a concrete
`domainWitness`, and defines `specification := RolloutModel.applyRollout ...`.
`gottspec/GoTTAppSpecProof.lean` proves `GoTTAppSpecProof.proof` by induction
over the recursive helper/loop fuel and domain safety, and derives the
implementation-level preservation theorem:

```lean
theorem implementation_preserves_blocked
    (inputs : GoTTAppSpec.Input) (hdomain : GoTTAppSpec.domain inputs)
    (hblocked : inputs.state.Blocked = true) :
    ∃ state, GoTTGenerated.Implementation.RolloutApplyRollout inputs = Outcome.ok state ∧
      state.Blocked = true
```

from `proof`, `GoTTAppSpec.specification`, and the model property
`RolloutModel.applyRollout_preserves_blocked`.

## Domain and partiality assumptions

`GoTTAppSpec.domain` (`applyRolloutSafe`) is the structural safety condition
covering loop/recursion fuel, index bounds, and nested `contains`/`upsert`
safety; it does not silently accept a fuel-exhausted recursion as success.
Slices are cloned/literal-initialized where mutated and the local map is never
iterated, so no caller aliasing or input mutation is claimed. String equality
is byte-exact; `GoInt64` wrapping arithmetic/comparisons match Go's signed
64-bit `int` (`strconv.IntSize == 64`). No hidden conversion bridge or unverified
assumption is used.

## Verification test and negative coverage

`specs.go` embeds the exact Lean modules with `//go:embed` and pins their
SHA-256 digests. `verify_test.go` asserts the embedded bytes match those pins,
builds bindings from the embedded modules and pinned digests, calls
`leanbridge.VerifySpecBundleWithEvidence`, requires `LeanImplementationLevel`,
and checks the evidence spec ID, entrypoint, exact module bytes/digests,
compile order, contract closure, helper closure in generated
implementation, and `GoTTAppSpecProof.proof` standard-only axioms.

```sh
go test ./examples/selfcontained/rollout -run VerifySpecBundle -count=1
```

Unsupported mutation/alias/non-termination rejection is covered by isolated
`internal/gosem` regression tests (`TestRejectionsIsolatedSemanticFeatures`),
and loop/version-stack behavior by `TestNestedContainerMutationVersionIsolation`
and `TestLoopExitUsesLoopHeaderVersionPhi`.
