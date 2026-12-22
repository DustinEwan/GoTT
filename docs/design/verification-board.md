# GoTT verification board

## Current entrypoint scopes

"Self-contained" means contained within this GoTT repository with app-owned Go
implementations and Lean models/specifications/proofs, or separate modules
consuming only the public GoTT API. Verification is entrypoint-scoped by design;
whole-application/CLI verification and RestartCap specification re-ownership are
out of scope.

### Generalized bundle examples (default `go test`)

| Entrypoint | Binding/model | Required result |
| --- | --- | --- |
| `examples/selfcontained/dependencies.DependenciesSatisfied` | App-owned single-module runtime-value model/proof bundle | `LeanImplementationLevel` |
| `examples/selfcontained/strategy.Config.Decide` (method expression) | App-owned model/spec/proof bundle | `LeanImplementationLevel` |
| `examples/selfcontained/modelbundle.PolicyAllows` | App-owned imported `model.Base`/`model.Policy`/`model.Properties` bundle | `LeanImplementationLevel` |
| `examples/selfcontained/rollout.ApplyRollout` | App-owned `RolloutModel` importing `GoTTGenerated.Types` value types + recursive/range-loop proof + preservation theorem | `LeanImplementationLevel` |
| `example.com/gott-external-rich.QuotaAllows` | Separate external module with own multi-module imported model/spec/proof bundle | `LeanImplementationLevel` |

### Legacy single-file and compatibility examples

| Entrypoint | Binding | Required result |
| --- | --- | --- |
| `examples/selfcontained/backoff.BackoffReady` | App-owned embedded Lean spec via legacy `VerifySpec` | `LeanImplementationLevel` |
| `example.com/gott-external.ExternalThresholdReached` | Separate external module via legacy `VerifySpec` | `LeanImplementationLevel` |
| `examples/selfcontained/restartcap.RestartCapReached` | Relocated fixed internal compatibility binding (no duplicate spec) | `LeanImplementationLevel` |

These are named entrypoint results only. They do not assert whole-application or
overall verification. Older TT examples (`guard`, `fsm`, `branch`, `todo`,
`loop`, `arith`, `calls`) retain their separate narrow claims in `README.md`.

## Focused evidence commands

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

Each command must run on Linux with the pinned Lean 4.37.0 toolchain; tests fail
closed on missing prerequisites rather than skipping or falling back.

## Required quality gates

```sh
go test ./... -count=1
go test -race ./... -count=1
go vet ./...
test -z "$(gofmt -l .)"
go mod tidy
git diff --check
# repository self-containment scan: no references to external reference repositories
```

The nested external modules (`external`, `external-rich`) are tested separately
because root `./...` does not include them. Scoped review must cover the changed
bridges, lowering/extraction, examples, negative tests, and documentation before
any commit or push is considered.

## Failure board

Invalid/nil inputs, empty/duplicate/missing modules, tampered module/source/
contract/manifest/evidence bytes, import cycles or implementation imports in
the specification closure, proof-phase injection of `GoTTAppSpec` declarations,
unsupported Go shapes, parameter alias/append mutation, globals,
interfaces, closures, external/unsafe/reflect imports, non-advancing or
unproved loops/recursion, wrong entrypoints/proof types, forbidden axioms
(`sorryAx`, declared axioms, unknown/missing reports), missing Lean tools,
runner/backend errors, evidence reauthentication mismatches, and cleanup
failures must all return `Unsupported` with no public evidence. No fallback may
turn these cases into success.
