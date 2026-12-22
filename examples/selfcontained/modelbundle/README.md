# Model bundle example

This self-contained GoTT driver example pairs a small Go policy predicate with
an app-owned multi-file Lean model that uses real Lean imports and reuses model
theorems. It exercises exact multi-module Lean bundles (module graph, per-file
bytes/hashes, topological compilation) through the public generalized
`VerifySpecBundle` API.

## Go entrypoint

Package: `github.com/DustinEwan/GoTT/examples/selfcontained/modelbundle`

```go
func PolicyAllows(role string, attempts int, locked bool) bool
```

The predicate is pure and small: locked requests are rejected early; `admin`
is allowed when unlocked; `editor` is allowed iff `attempts < 3`; `guest` and
unknown roles are denied. `app_test.go` contains direct Go tests.

## App-owned Lean model bundle

The bundle root is `gottspec/`:

| File | Module | Contents |
| --- | --- | --- |
| `gottspec/model/Base.lean` | `model.Base` | `editorAttemptBudget`, `withinEditorBudget`, `withinEditorBudget_iff` |
| `gottspec/model/Policy.lean` | `model.Policy` | imports `model.Base`; `Role`, `parseRole`, `allowed`, `allowed_locked_false`, `editor_allowed_iff` |
| `gottspec/model/Properties.lean` | `model.Properties` | imports `model.Base` and `model.Policy`; reuses `allowed_locked_false` in `locked_denies_every_role` and states admin/editor/guest properties |
| `gottspec/GoTTAppSpec.lean` | `GoTTAppSpec` | generated input type, universal `domain`, concrete `domainWitness`, `specification` delegating to `ModelBundle.Policy.allowed` |
| `gottspec/GoTTAppSpecProof.lean` | `GoTTAppSpecProof` | `proof` equating generated implementation with the specification for all inputs |

The model modules import only `GoTTRuntime` / each other; the spec imports
`GoTTGenerated.Types`, and the proof imports `GoTTGenerated.Implementation` as
required to state the equality. The specification closure contains no
implementation import. `specs.go` embeds the exact module files with
`//go:embed` and pins their SHA-256 digests. `verify_test.go` asserts the
embedded bytes match those pinned digests, supplies the embedded modules and
pinned digests in the binding, and checks evidence digests; GoTT compiles the
bundle in dependency order (`Base` before `Policy`/`Properties`,
then spec, implementation, proof).

## Domain and partiality assumptions

The model uses `GoTT.Runtime.GoInt64` wrapping comparisons and byte-faithful
`GoString` equality, so the predicate is total for all inputs and
`GoTTAppSpec.domain` is `True`. Unknown roles follow the default denial path in
both Go and the model. Go `int` is assumed signed 64-bit
(`strconv.IntSize == 64`).

## Verification test

`verify_test.go` builds bindings from the embedded modules in `specs.go`, calls
`leanbridge.VerifySpecBundleWithEvidence`, requires
`LeanImplementationLevel`, and checks the evidence spec ID, entrypoint, exact
module bytes/digests, and `GoTTAppSpecProof.proof` axiom report.

```sh
go test ./examples/selfcontained/modelbundle -run VerifySpecBundle -count=1
```
