# GoTT verification board

## Current entrypoint scopes

"Self-contained" means contained within this GoTT repository with app-owned
specifications for the new examples and no external repository dependency.
Verification is entrypoint-scoped by design; whole-application/CLI verification
and RestartCap specification re-ownership are explicitly out of scope.

The two app-owned self-contained examples are `BackoffReady` and the external
module's `ExternalThresholdReached`. `RestartCapReached` is a relocated fixed
internal compatibility slice, not a newly app-owned self-contained example: its
internal specification/binding must remain passing and no second specification is
created for the same property.

| Entrypoint | Binding | Required result |
| --- | --- | --- |
| `examples/selfcontained/backoff.BackoffReady` | App-owned embedded spec | `LeanImplementationLevel` |
| `example.com/gott-external.ExternalThresholdReached` | Public facade from a separate module | `LeanImplementationLevel` |
| `examples/selfcontained/restartcap.RestartCapReached` | Relocated fixed internal compatibility binding | `LeanImplementationLevel` |

These are named entrypoint results only. They do not assert whole-application or
overall verification.

## Focused evidence commands

```sh
go test -tags leanbridge ./examples/selfcontained/backoff -count=1
go test -tags leanbridge ./internal/leanbridge \
  -run '^TestVerifySpecRealRestartCapReached$' -count=1
cd examples/selfcontained/external && go test -tags leanbridge ./... -count=1
```

Each command must run on Linux with the pinned Lean 4.37.0 toolchain. The tests
are fatal on missing prerequisites; they do not skip fallback verification.

## Required quality gates

```sh
go test ./... -count=1
go test -race ./... -count=1
go vet ./...
test -z "$(gofmt -l .)"
git diff --check
```

The nested external module is tested separately because root `./...` does not
include it. Scoped review must cover the changed binding, manifest, runner,
examples, and documentation before any commit or push is considered.

## Failure board

Tampered source/spec/domain/metadata, missing declarations or bounds, unsupported
operations, wrong signatures, synthetic or self-rooted proofs, missing Lean
tools, malformed reports, audit failures, cleanup failures, `sorryAx`, unknown
axioms, and weaker backend results must all return `Unsupported` with no public
evidence. No fallback may turn these cases into success.
