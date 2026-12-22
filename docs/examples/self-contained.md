# Self-contained Lean examples

> **Status:** implemented and verified with real pinned Lean 4.37.0 checks for
> the named entrypoints below on Linux. Each result is entrypoint-scoped and
> does not claim whole-application verification or overall project completion.

## Scope and ownership

"Self-contained" means contained within this GoTT repository (or, for the two
external modules, importing GoTT only through its public API) with app-owned Go
implementations and app-owned Lean models, specifications, and proofs. No
external application repository is consulted and no specification is copied
from another project.

Each example owns:

- one Go entrypoint (plus its same-package pure helper closure);
- one independent Lean model (single module or multi-module bundle);
- an explicit `GoTTAppSpec` domain, `domainWitness`, and `specification`; and
- a `GoTTAppSpecProof.proof` theorem equating the generated implementation to
  the app specification on that domain.

GoTT generates `GoTTGenerated.Types` and `GoTTGenerated.Implementation` in an
ephemeral workspace. App model and specification modules may import
`GoTTGenerated.Types` or `GoTTRuntime` value types/operations, but the bundle
checker rejects any import of `GoTTGenerated.Implementation` (including
transitively) from `GoTTAppSpec` or its imported model closure, rejects
reserved generated module names, and rejects type/proof modules outside their
contract roles. The proof module imports `GoTTGenerated.Implementation` to
state the equality it proves; it is not part of the specification closure.
There is no caller registry, persistent manifest, duplicate specification, or
synthetic proof.

## Supported app-bundle model

The generalized public API binds a list of app-owned Lean source modules:

```go
type SpecBundleModule struct {
    Name   string // Lean module name, e.g. "model.Policy"
    Source string // exact UTF-8 source bytes
    SHA256 string // lowercase hex SHA-256 of Source
}

type SpecBundleBinding struct {
    ID      string
    Modules []SpecBundleModule
}
```

The binding compiles as a real multi-module Lean library in topological order.
A model module may import other modules in the same bundle (for example
`model.Policy` imports `model.Base`). Duplicate names, missing declarations,
cycles, digest/source mismatches, implementation imports in the specification
closure, and malformed module names fail closed before Lean runs. After the
specification closure compiles, a generated shape check compiles against that
closure alone and requires `GoTTAppSpec.domain`, `domainWitness`, and
`specification` to already exist before the implementation or proof modules
are compiled.

The Lean source scanner rejects app-module string/character literals (use
explicit byte lists, as the examples do), `#` commands, meta/elaborator/macro
commands, axioms, `sorry`, `unsafe`, `partial`, `extern`/`implemented_by`, and
compiler-trust options. This prevents compile-time command execution and source
lexer bypasses before compilation.

The generated contract expects:

- `GoTTAppSpec.domain : Input -> Prop`, total over the generated input values;
- `GoTTAppSpec.domainWitness : { x : Input // domain x }`, a concrete
  non-vacuous witness proving the domain is inhabited;
- `GoTTAppSpec.specification : Input -> Result`, the independent app property;
- `GoTTAppSpecProof.proof : ∀ inputs, domain inputs -> Implementation inputs =
  Outcome.ok (specification inputs)`.

The app can derive additional implementation-level preservation properties from
`proof` and model theorems; see the rollout example's
`GoTTAppSpecProof.implementation_preserves_blocked`.

### Runtime/generated value representation

App Lean models are matched to GoTT's semantic value representation to avoid
unverified conversion bridges:

- `GoTT.Runtime.GoInt64` has exact signed 64-bit wrapping addition,
  subtraction, equality, and ordering. Unsupported arithmetic is rejected
  fail-closed by the lowerer.
- `GoTT.Runtime.GoString` is a byte-faithful string representation supporting
  equality, ASCII `trimSpace`, and ASCII `equalFold`. Applications relying on
  Go Unicode case-folding/trimming must explicitly state the ASCII domain
  restriction (for example, an `asciiString` predicate over all reachable
  strings) in their model/specification and proof, as the dependencies example
  does. Other string operations are rejected fail-closed.
- `GoTT.Runtime.GoSlice`, `GoTT.Runtime.GoMap`, `Option`, and `GoTTGenerated.Types`
  structs match the generated value shapes. Slice support covers nil values,
  length, indexed reads, append, and clone (not allocation or mutation); map
  support covers nil/empty maps, key lookup/insertion, and length (not deletion
  or presence-comma-ok lowering). `GoTTGenerated.Types` contains value types
  only; importing it does not import the implementation.

Some examples define small explicit conversion functions between generated
value structs and an app model struct (for example `toModel`/`toTask`); the
rollout model uses the generated value shapes directly. Neither approach uses a
global or unverified conversion axiom.

## Example matrix

| Directory | Entrypoint | App-owned model / property | Verification test |
| --- | --- | --- | --- |
| `backoff` | `BackoffReady(attempts int) bool` | Single-file legacy signed-Int64 bound `attempts >= 5` | Tagged `TestBackoffReadySpec` (`VerifySpec`) |
| `external` | `ExternalThresholdReached(value int) bool` | Separate-module legacy single-file bound `value >= 11` | Tagged external-module test (`VerifySpec`) |
| `dependencies` | `DependenciesSatisfied(tasks []Task, task Task) bool` | Structs, named status strings, optional pointers, slices, `strings.TrimSpace`/`EqualFold` helpers, range loops | `TestDependenciesSatisfied_VerifySpecBundle` |
| `strategy` | `Config.Decide(attempts int, tag string) bool` method expression | Receiver config, `GoInt64` arithmetic, string checks, `switch`, early returns | `TestConfigDecide_VerifySpecBundle` |
| `modelbundle` | `PolicyAllows(role string, attempts int, locked bool) bool` | Imported `model.Base`/`model.Policy`/`model.Properties`, reused model theorem | `TestPolicyAllows_VerifySpecBundle` |
| `rollout` | `ApplyRollout(state State, updates []Unit, blockedID string) State` | Pure transition, cloned/fresh slices, local map, range loop, recursive `containsFrom`/`upsertFrom`, preservation theorem | `TestApplyRollout_VerifySpecBundle` |
| `external-rich` | `QuotaAllows(tier string, quota Quota, request int) bool` | Separate external module importing GoTT path; imported `model.Base`/`Quota`/`Properties` | `TestQuotaAllows_VerifySpecBundle` |
| `restartcap` | `RestartCapReached(restarts int) bool` | Relocated fixed internal compatibility binding; no duplicate spec | `TestVerifySpecRealRestartCapReached` |

The two legacy examples use `VerifySpec` with one embedded Lean source string
and pin its SHA-256. The generalized examples use `VerifySpecBundle` with
`specs.go` files that `//go:embed` the exact app-owned Lean modules and pin
their SHA-256 digests; their tests build bindings from those embedded bytes and
pinned digests (never by reading spec files or hashing them at test runtime)
and run under the default `go test` command when the pinned Lean toolchain is
available.

## Evidence returned by a successful bundle check

`VerifySpecBundleWithEvidence` returns a `BundleEvidence` only on
`LeanImplementationLevel` success. It includes:

- spec ID, binding digest, Go entrypoint identity, package/name/input/result
  metadata, and exact extracted source files with digests;
- canonical semantic IR, runtime source, generated types, generated
  implementation, lowering metadata, and their digests;
- canonical app module bytes/digests, app-bundle digest, contract, manifest,
  compile order, closure, and per-declaration axiom reports;
- pinned Lean toolchain/executable identity, runner binding, standard/observed
  standard axioms, ELAN home, and workspace binding.

Before returning, the public boundary reauthenticates evidence against a fresh
resolution/extraction/lowering run and the supplied binding. Failures always
return `Unsupported`, zero evidence, and an error wrapping `ErrUnsupported`.

The runner requires an axiom report for every closure declaration. Standard
axioms `propext`, `Classical.choice`, and `Quot.sound` are recorded; `sorryAx`,
unknown axioms, missing/duplicate/extra reports, or non-standard proof axioms
fail closed.

## Domain and partiality assumptions by example

- **dependencies:** `GoTTAppSpec.domain` conjoins
  `DependenciesModel.tasksASCII` and `DependenciesModel.taskASCII` (the
  explicit ASCII restriction over all generated task/owner/dependency strings
  reachable by the runtime's ASCII `trimSpace`/`equalFold`) with
  `DependenciesModel.dependenciesSatisfiedSafe`, the structural partiality
  condition for loop fuel/indexing and recursive/helper safety. The proof is
  therefore stated under the documented ASCII assumption where Go's Unicode
  `strings` behavior can differ from the runtime model. Pointers are read-only,
  so aliasing is unobserved. `Status` is compared by exact bytes to `done`;
  invalid enum strings are handled defensively and are not a panic case. `int`
  is signed 64-bit with `GoInt64` wrapping semantics.
- **strategy:** the model uses `GoInt64` and byte-faithful `GoString` directly,
  so `GoTTAppSpec.domain` is `True` (the operation is total and signed-64-bit
  wrapping matches Go's 64-bit `int`). The receiver is passed as an explicit
  method-expression parameter.
- **modelbundle:** the model imports `model.Base` into `model.Policy`; the
  shared definitions/theorems are reused in `model.Properties`. The domain is
  universal (`True`) because the predicate is total over all byte strings,
  `GoInt64`, and `bool`; unknown roles follow the model's default denial.
- **rollout:** `RolloutModel` imports `GoTTGenerated.Types` value types
  directly. Its auxiliary definitions are structurally fuel-decreasing on
  slices (`containsFromAux`, `upsertFromAux`) and the range loop is proved by
  its `Safe` predicate. `GoTTAppSpec.domain` is `applyRolloutSafe`, covering
  loop fuel/index safety and nested recursive-helper safety. Slices start from
  fresh clones/literals where mutation occurs, and the local `seen` map is used
  without iteration; no input mutation or aliasing is claimed. Strings are
  compared byte-for-byte; `GoInt64` operations match Go signed-64-bit wrapping.
  `proof` equates implementation and model; `implementation_preserves_blocked`
  derives a preservation property from that equality plus
  `RolloutModel.applyRollout_preserves_blocked`.
- **external-rich:** a separate Go module (`example.com/gott-external-rich`)
  replaces GoTT to the repository root in development; it owns its model
  modules and supplies their exact embedded source bytes and pinned SHA-256
  digests through `specs.go`. The domain is universal (`True`)
  for this total predicate over `GoInt64`, byte-faithful strings, and struct
  values, with `model.Base` shared through real Lean imports.
- **backoff / external:** legacy single-file signed-Int64 comparison examples;
  the generated contract uses explicit signed-int64 bounds, and the public
  `VerifySpec` path remains compatibility-only for these simple threshold
  specs.
- **restartcap:** relocated fixed internal compatibility binding, pinned to its
  exact existing source/IR/spec/implementation hashes; no second specification
  is created for the same property.

## Running focused verification

From the repository root, with the pinned Lean toolchain on `PATH` (Linux):

```sh
go test ./examples/selfcontained/dependencies ./examples/selfcontained/strategy \
  ./examples/selfcontained/modelbundle ./examples/selfcontained/rollout \
  -run VerifySpecBundle -count=1

(cd examples/selfcontained/external-rich && go test . -run VerifySpecBundle -count=1)

go test -tags leanbridge ./examples/selfcontained/backoff -count=1
go test -tags leanbridge ./internal/leanbridge \
  -run '^TestVerifySpecRealRestartCapReached$' -count=1
(cd examples/selfcontained/external && go test -tags leanbridge ./... -count=1)
```

Negative/tamper coverage for the public bundle API lives in
`leanbridge/spec_bundle_test.go` and `internal/leanbridge/general_test.go`;
unsupported-shape and feature-isolated rejection coverage lives in
`internal/gosem/regression_test.go`, with real Lean compilation coverage in
`internal/leanlower/lower_test.go` and bundle runner tests.

## Fail-closed boundary

Invalid or nil test/binding inputs, empty/duplicate modules, missing/malformed
hashes, source digest tampering, import cycles or specification-closure
implementation imports, unsupported Go shapes, missing tools, Lean compile/contract/axiom failures,
evidence reauthentication mismatches, and cleanup failures all return
`Unsupported` with an error wrapping `ErrUnsupported` and zero evidence. No
synthetic proof, TT fallback, persistent registry, or skipped real check is
permitted.
