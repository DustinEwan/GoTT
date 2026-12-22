# GoTT

GoTT is a Go test-integrated verification harness for small, explicitly supported
application entrypoints. It extracts a function's exact source and SSA shape,
binds it to an embedded Lean specification, generates a temporary Lean module,
and checks the implementation with the pinned Lean compiler. The normal result
is available directly from `go test`; no separate plugin or service is required.

## Verification scope

The current supported lowering is deliberately narrow: one signed 64-bit Go
`int` parameter, one integer constant, one `>=` comparison returning `bool`, and
a final return. Other shapes, missing tools, tampered metadata, unsupported
results, and invalid evidence fail closed as `Unsupported`.

A successful result is exactly `LeanImplementationLevel`. Structural checks,
differential tests, model checks, synthetic proofs, and caller-supplied expected
outcomes are not substitutes for that result.

## Self-contained examples

"Self-contained" here means contained within this GoTT repository, with an
app-owned specification/proof for the new examples and no external repository
dependency. Verification is deliberately entrypoint-scoped: whole-application or
CLI verification and re-owning the restart-cap specification are explicitly out
of scope.

The two app-owned self-contained examples are:

- `examples/selfcontained/backoff`: `BackoffReady(attempts int) bool` uses
  `attempts >= 5` and owns `gottspec/backoff.lean`.
- `examples/selfcontained/external`: a separate Go module consuming the public
  `github.com/DustinEwan/GoTT/leanbridge` package and owning its Lean spec.

`examples/selfcontained/restartcap` is a relocated fixed internal compatibility
slice, not a newly app-owned self-contained example: `RestartCapReached(restarts
int) bool` retains its fixed internal specification and binding, which must
remain passing, and no second specification is created for the same property.

Each example's real verification is scoped to its named entrypoint and stated
trust boundary; no whole-program or overall completion claim is implied.

## Existing GoTT example claims

| Entrypoint | Property or model | Current claim |
| --- | --- | --- |
| `guard.Allow(active, pending bool) bool` | `Allow(active, pending) == (active && !pending)` | Implementation-level only for this pinned, acyclic entrypoint and the supported Boolean refinement subset. |
| `fsm.Step(state, event bool) bool` | `Step(state, event) == (state && event)`; with `fsm.InitialState == false`, safety is `!state` only for states reachable from that fixed initial state | Implementation-level only for the pinned, acyclic transition and fixed-initial-state safety claim. |
| `branch.Toggle(condition, value bool) bool` | `Toggle(condition, value) == (if condition then !value else value)` for the four Boolean input pairs | Implementation-level only for this pinned, acyclic branch/phi entrypoint. |
| `todo.Next(done, toggle bool) bool` | `Next(done,toggle) == (if toggle then !done else done)` for all four Boolean input pairs | Implementation-level only for `Next` itself, with its exact source, signature, CFG, value/root/path mappings, spec ID, certificates, and per-entrypoint TCB. |
| `todo.Reset(done, reset bool) bool` | `Reset(done,reset) == (if reset then false else done)` for all four Boolean input pairs | Implementation-level only for `Reset` itself, separately from `Next`, with the same kinds of exact-source and certificate evidence. |
| Todo CLI adapter in `examples/todo/app.go`, `examples/todo/store.go`, and `cmd/todo` | Direct behavior of `add`, `list`, `toggle`, `reset`, and `clear` | Direct behavioral tests only for tested invocations; CLI parsing, JSON persistence, filesystem, collections, process I/O, and application composition are otherwise unverified by GoTT. No whole-application verification is claimed. |
| `loop.Run(state, fuel bool) bool` | One-bit-fuel TT model: `fuel` permits at most one toggle | TT model only, alongside direct Go tests over the four Boolean inputs. This is not an implementation-level loop or termination proof. |
| `arith.Clamp(n int) int` | `forall int n, 0 <= Clamp(n)` | TT model only: a checked symbolic decision proof over exhaustive sign regions; no upper-bound or integer SSA-to-TT refinement claim. |
| `calls.Outer(value bool) bool` with `calls.Inner(value bool) bool` | `Inner(value) == !value` and, by composition, `Outer(value) == value` | Model-only: checked TT models plus independently checked raw-SSA/static-call-graph closure and source/entrypoint identity for the pinned, acyclic two-function subset. |

These claims do not extend to other entrypoints or programs. The FSM result is
not safety from an arbitrary initial state, and the branch result is not a
general branch/phi theorem. The arithmetic result is limited to the one-sided
TT property; differential samples are behavioral oracles, not a finite proof.

## Public API

A test binds an embedded Lean source string and its SHA-256 to one function:

```go
result, err := leanbridge.VerifySpec(t, BackoffReady, leanbridge.SpecBinding{
    ID:         BackoffReadySpecID,
    SpecFile:   string(backoffReadySpec),
    SpecSHA256: backoffReadySpecSHA256,
})
```

`SpecFile` contains the exact Lean source bytes, not a filesystem path. GoTT
resolves the function, validates its source and domain, creates an ephemeral
manifest in a temporary directory, and runs Lean with `leanprover/lean4:v4.37.0`.

## Tests

Run the default Go suite with:

```sh
go test ./... -count=1
```

Run the direct example, extraction, proof, and integration suites separately:

```sh
go test ./examples/guard ./examples/fsm ./examples/branch ./examples/loop ./examples/arith ./examples/calls
go test ./internal/proofs/... ./internal/ssaextract ./internal/integration
```

### Todo CLI quickstart

Use a temporary state path to exercise all five commands:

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

A passing `go test` command establishes only that the selected tests passed.
When using `-run` or package filters, confirm that the intended tests actually
ran.

Run the named real Lean verifications on Linux with the pinned toolchain:

```sh
go test -tags leanbridge ./examples/selfcontained/backoff -count=1
go test -tags leanbridge ./internal/leanbridge \
  -run '^TestVerifySpecRealRestartCapReached$' -count=1
cd examples/selfcontained/external && go test -tags leanbridge ./... -count=1
```

## Design documents

- [Application examples](docs/examples/self-contained.md)
- [Architecture](docs/design/lean-bridge.md)
- [Verification plan](docs/design/lean-verification-plan.md)
- [Verification board](docs/design/verification-board.md)
- [Internal package](internal/leanbridge/README.md)
