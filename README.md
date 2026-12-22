# GoTT

GoTT is a Go test-integrated verification harness for small, explicitly
supported application entrypoints. It extracts a function's exact source and
semantic IR from its compiled Go representation, lowers it to a Lean
implementation, compiles an app-owned Lean specification/proof bundle in an
ephemeral workspace, and checks implementation-level equivalence with the
pinned Lean toolchain. Verification is invoked directly from `go test`; no
separate plugin, daemon, or persistent manifest is required.

## How verification works

1. **Resolve one entrypoint.** A test names a package-level function or method
   expression. GoTT resolves the exact source files, types, and semantic
   control/data flow for that entrypoint and its same-package helper closure.
2. **Lower to Lean.** The supported semantic subset is lowered to
   deterministic `GoTTGenerated.Types` and `GoTTGenerated.Implementation`
   modules over the pinned `GoTT.Runtime` value semantics.
3. **Authenticate the app bundle.** The app supplies its Lean model,
   specification, and proof as exact source bytes with SHA-256 digests. The
   bundle is checked for an independent specification closure (the
   specification module and every module it imports cannot import or alias the
   generated implementation), real imports between its modules, and topological
   compile order. A generated specification-phase shape check requires
   `GoTTAppSpec.domain`, `domainWitness`, and `specification` to exist in that
   independent closure before the implementation or proof is compiled. The
   proof module imports the generated implementation only to state and prove
   the contract equality.
4. **Generate an ephemeral workspace.** GoTT writes the generated modules,
   runtime, app modules, contract, and manifest into a private temporary
   workspace, compiles them with Lean 4.37.0, and cleans up on every path.
5. **Check the contract and audit axioms.** Lean checks the app proof against
   the generated implementation and an explicit domain witness. A separate
   import-only `#print axioms` audit requires a complete report for every
   contract declaration; unexpected axioms, `sorryAx`, or missing reports fail.
6. **Return authenticated evidence.** Structured evidence is exposed only after
   a successful implementation-level check and public-boundary
   reauthentication.

Only `LeanImplementationLevel` with a nil error is success. Every failure
returns `Unsupported`, zero evidence, and an error wrapping `ErrUnsupported`.
There is no TT, buyer-supplied proof registry, persistent manifest, or weakened
fallback path.

## Supported Go subset

The semantic extractor and Lean lowering currently support:

- Signed 64-bit `int` (`GoInt64` wrapping addition/subtraction and
  comparisons), `bool`, `string` (byte-faithful equality, concatenation, and
  ASCII `TrimSpace`/`EqualFold` with an explicit app domain restriction), named
  basic types, and value structs.
- Read-only pointers as `Option`, struct field updates, and nil checks.
- Slices, including nil/non-nil identity, literals, `len`, indexing, `append`,
  and `slices.Clone`; allocation via `make` and indexed mutation are rejected.
- Maps used with nil/empty checks, `len`, lookup, and `insert` without map
  iteration; deletion and comma-ok presence checks are rejected.
- Same-package helper calls, receiver method expressions, short-circuit
  conditions, `switch`, counted loops, range-over-slice loops with structural
  fuel, early loop exits, and structurally shrinking recursion.

Constructs outside the supported subset fail closed before Lean runs. Examples
include globals, interfaces, closures, variadics, goroutines/channels, map or
string range loops, external calls, unsafe/reflect imports, writes through
pointer parameters, parameter alias mutation, and loops/recursion whose
termination/fuel cannot be derived.

## Public API

The generalized app-bundle API is in `github.com/DustinEwan/GoTT/leanbridge`:

```go
result, err := leanbridge.VerifySpecBundle(t, fn, leanbridge.SpecBundleBinding{
    ID: "GOTT-EXAMPLE-001",
    Modules: []leanbridge.SpecBundleModule{
        {Name: "model.Example", Source: modelSource, SHA256: modelSHA},
        {Name: "GoTTAppSpec", Source: specSource, SHA256: specSHA},
        {Name: "GoTTAppSpecProof", Source: proofSource, SHA256: proofSHA},
    },
})
```

`VerifySpecBundleWithEvidence` returns structured evidence only on success,
including exact source/module digests, generated types/implementation,
lowering metadata, contract, manifest, compile order, closure, axiom reports,
and pinned toolchain identity. `VerifySpec` remains available as the legacy
single-file binding used by the original threshold and backoff examples; new
apps should use `VerifySpecBundle`.

## Self-contained examples

All examples under `examples/selfcontained/` own their Go implementation and
authoritative Lean model/specification/proof. They are entrypoint-scoped
drivers, not whole-application proofs:

| Directory | Entrypoint | App-owned property / model shape |
| --- | --- | --- |
| `backoff` | `BackoffReady(attempts int) bool` | Legacy single-file signed-Int64 threshold (`attempts >= 5`) |
| `external` | `ExternalThresholdReached(value int) bool` | Separate-module legacy single-file threshold (`value >= 11`) |
| `dependencies` | `DependenciesSatisfied(tasks []Task, task Task) bool` | Structs, named enum strings, optional pointers, slices, ASCII-restricted `strings` helpers, range loops, helpers |
| `strategy` | `Config.Decide(attempts int, tag string) bool` (method expression) | Receiver value, bounded addition/subtraction, byte strings, `switch`, early returns |
| `modelbundle` | `PolicyAllows(role string, attempts int, locked bool) bool` | Multi-module imported model (`Base`, `Policy`, `Properties`) reusing model theorems |
| `rollout` | `ApplyRollout(state State, updates []Unit, blockedID string) State` | Pure state transition, cloned/fresh slices, local map, range loop, recursive helpers, preservation theorem derived from the verified equality |
| `external-rich` | `QuotaAllows(tier string, quota Quota, request int) bool` | Separate-module external consumer with a multi-module imported model bundle |
| `restartcap` | `RestartCapReached(restarts int) bool` | Relocated fixed internal compatibility slice; no duplicate specification |

Lean specification closure modules may import `GoTTGenerated.Types` (the value
representation) and `GoTTRuntime` (runtime values/operations), but not
`GoTTGenerated.Implementation`; the proof module imports the implementation as
required to state the verified equality. App models either use runtime value
types directly or define small explicit conversion wrappers; there is no
unverified global conversion bridge.

## Existing TT/legacy example claims

The older TT/structural examples remain separate from the Lean implementation
path and retain their original narrow claims:

| Entrypoint | Property or model | Current claim |
| --- | --- | --- |
| `guard.Allow(active, pending bool) bool` | `Allow(active, pending) == (active && !pending)` | Implementation-level only for this pinned, acyclic entrypoint and supported Boolean refinement subset. |
| `fsm.Step(state, event bool) bool` | `Step(state, event) == (state && event)`; fixed initial state safety | Implementation-level only for the pinned acyclic transition and fixed-initial-state claim. |
| `branch.Toggle(condition, value bool) bool` | Boolean branch/phi model | Implementation-level only for this pinned acyclic entrypoint. |
| `todo.Next` / `todo.Reset` | Boolean todo transitions | Per-entrypoint implementation-level only; Todo CLI/adapter behavior is direct tests only. |
| `loop.Run(state, fuel bool) bool` | One-bit-fuel TT model | TT model only; not an implementation-level loop/termination proof. |
| `arith.Clamp(n int) int` | `forall int n, 0 <= Clamp(n)` | TT model only; no upper-bound or SSA-to-TT refinement claim. |
| `calls.Outer` / `calls.Inner` | Boolean composition | Model-only plus raw-SSA/static-call-graph checks for the pinned two-function subset. |

The TT system itself is unmaintained and incomplete; it is not a fallback for
failed Lean verification.

## Tests

Run the default suite with the pinned Lean toolchain (Linux):

```sh
go test ./... -count=1
```

Run the focused generalized example verifications:

```sh
go test ./examples/selfcontained/dependencies ./examples/selfcontained/strategy ./examples/selfcontained/modelbundle ./examples/selfcontained/rollout -run VerifySpecBundle -count=1
(cd examples/selfcontained/external-rich && go test . -run VerifySpecBundle -count=1)
```

Run the legacy tagged compatible checks:

```sh
go test -tags leanbridge ./examples/selfcontained/backoff -count=1
go test -tags leanbridge ./internal/leanbridge -run '^TestVerifySpecRealRestartCapReached$' -count=1
(cd examples/selfcontained/external && go test -tags leanbridge ./... -count=1)
```

Run the direct older example and internal suites:

```sh
go test ./examples/guard ./examples/fsm ./examples/branch ./examples/loop ./examples/arith ./examples/calls
go test ./internal/proofs/... ./internal/ssaextract ./internal/integration
```

### Todo CLI quickstart

```sh
tmpdir="$(mktemp -d)"
state="$tmpdir/todo.json"
go run ./cmd/todo -state "$state" add "Buy milk"
go run ./cmd/todo -state "$state" list
go run ./cmd/todo -state "$state" toggle task-1
go run ./cmd/todo -state "$state" reset task-1
go run ./cmd/todo -state "$state" clear
go run ./cmd/todo -state "$state" list
```

A passing `go test` command establishes only that the selected tests passed; a
named-entrypoint verification is not a whole-application or overall completion
claim.

## Design documents

- [Self-contained examples](docs/examples/self-contained.md)
- [Lean bridge architecture](docs/design/lean-bridge.md)
- [Verification plan](docs/design/lean-verification-plan.md)
- [Verification board](docs/design/verification-board.md)
- [Internal bridge package](internal/leanbridge/README.md)
