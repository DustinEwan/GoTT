# GoTT

GoTT is a Go-native research prototype for checking declared properties of supported Go programs. It loads Go source and type information, extracts `x/tools` SSA into a typed IR, translates supported functions into a small typed theory (TT), and checks proof terms with a Go TT checker. Verification tests run in process with ordinary `go test`; no plugin, daemon, or separate verification service is required.

GoTT is entrypoint-specific, not a general Go verifier. Each claim below is limited to its stated example, supported subset, and trusted computing base (TCB).

## Quick start

Use the Go toolchain and dependency versions declared in [`go.mod`](go.mod). From a repository checkout:

```sh
go mod download
go test ./...
```

Use `-count=1` to bypass the test result cache when needed:

```sh
go test -count=1 ./...
```

Run the direct example tests or the extraction, proof, and integration suites separately:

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

A passing `go test` command establishes only that the selected tests passed. When using `-run` or package filters, confirm that the intended extraction, refinement, and proof-checking tests actually ran.

## Examples and current claims

| Entrypoint | Property or model | Current claim |
| --- | --- | --- |
| `guard.Allow(active, pending bool) bool` in [`examples/guard/guard.go`](examples/guard/guard.go) | `Allow(active, pending) == (active && !pending)` | Implementation-level only for this pinned, acyclic entrypoint and the supported Boolean refinement subset. |
| `fsm.Step(state, event bool) bool` in [`examples/fsm/fsm.go`](examples/fsm/fsm.go) | `Step(state, event) == (state && event)`; with `fsm.InitialState == false`, safety is `!state` only for states reachable from that fixed initial state | Implementation-level only for the pinned, acyclic transition and fixed-initial-state safety claim. |
| `branch.Toggle(condition, value bool) bool` in [`examples/branch/branch.go`](examples/branch/branch.go) | `Toggle(condition, value) == (if condition then !value else value)` for the four Boolean input pairs | Implementation-level only for this pinned, acyclic branch/phi entrypoint. |
| `todo.Next(done, toggle bool) bool` in [`examples/todo/core.go`](examples/todo/core.go) | `Next(done,toggle) == (if toggle then !done else done)` for all four Boolean input pairs | **Implementation-level only for Next itself**, separately from Reset: exact pinned source (SHA-256 `f5d56a97162f6ea98aa26f2b2ef0401f6e5fc1d0bd43072bec553968a3291aa7`), signature, CFG, value/root/path mappings, `GoTT-TODO-NEXT-001`, independent `ExpectedNextTerm`/`NextCertificate`, and the stated per-entrypoint TCB. |
| `todo.Reset(done, reset bool) bool` in [`examples/todo/core.go`](examples/todo/core.go) | `Reset(done,reset) == (if reset then false else done)` for all four Boolean input pairs | **Implementation-level only for Reset itself**, separately from Next: exact pinned source (the same SHA-256), signature, CFG, value/root/path mappings, `GoTT-TODO-RESET-001`, independent `ExpectedResetTerm`/`ResetCertificate`, and the stated per-entrypoint TCB. |
| Todo CLI adapter in `examples/todo/app.go`, `examples/todo/store.go`, and `cmd/todo` | Direct behavior of `add`, `list`, `toggle`, `reset`, and `clear` | Direct behavioral tests only for tested invocations; CLI parsing, JSON persistence, filesystem, collections, process I/O, and application composition are otherwise unverified by GoTT. **No whole-application verification is claimed.** |
| `loop.Run(state, fuel bool) bool` in [`examples/loop/loop.go`](examples/loop/loop.go) | Explicit one-bit-fuel TT model: `fuel` permits at most one toggle, so the model result is `if fuel then !state else state` | **TT model only**, alongside direct Go tests over the four Boolean inputs. |
| `arith.Clamp(n int) int` in [`examples/arith/arith.go`](examples/arith/arith.go) | `forall int n, 0 <= Clamp(n)` | **TT model only**: checked symbolic decision proof over two exhaustive sign regions; no upper-bound or integer SSA-to-TT refinement claim. |
| `calls.Outer(value bool) bool` with `calls.Inner(value bool) bool` in [`examples/calls/calls.go`](examples/calls/calls.go) | `Inner(value) == !value` and, by composition, `Outer(value) == value` for both Boolean inputs | **`model-only`**: checked TT models plus independently checked raw-SSA/static-call-graph closure and source/entrypoint identity for this pinned, acyclic two-function subset. |

These claims do not extend to other entrypoints or programs. In particular, the FSM result is not safety from an arbitrary initial state or a general induction proof, and the branch result is not a general branch/phi theorem.

The `arith.Clamp` result is limited to the one-sided TT model property above. Its finite differential samples are post-proof behavioral oracles only, not a finite-enumeration proof.

`loop.Run` is not an implementation-level loop proof. Its actual cyclic SSA is inspected by tests and rejected by the existing refinement APIs; there is **no cyclic SSA-to-TT refinement**, no proof of Go termination, and no general or unbounded-loop claim. The TT obligations are checked by `CheckLoopProof` in `internal/proofs/loop`, while direct execution and structural CFG checks are supporting evidence rather than a substitute for cyclic refinement.

## Supported in-repository APIs

The exported APIs below are under `internal/` packages and are intended for in-repository tests, not as a stable external import API. Extraction and translation use:

```go
func LoadAndExtract(pattern, functionName string) (*ir.Function, error)
func ExtractFunction(pkg *packages.Package, functionName string) (*ir.Function, error)
func Translate(fn *ir.Function, params []ParameterBinding) (*Mapping, error)
```

`Translate` constructs a path-specific `Mapping` for the supported subset. Generic and synthetic certificate checking use:

```go
func CheckRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error
func CheckSyntheticRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error
```

The pinned production checkers use the same arguments and do not fall back to generic or synthetic checking:

```go
func CheckAllowRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error
func CheckFSMRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error
func CheckBranchRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error
func CheckTodoNextRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error
func CheckTodoResetRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error
```

Each pinned checker requires its documented independent `ssaextract.Property`: `guardproof.ExpectedTerm()` with `guardproof.AllowCertificate()`, `fsmproof.StepTerm()` with `fsmproof.TransitionProof()`, `branchproof.ExpectedTerm()` with `branchproof.ToggleCertificate()`, `todoproof.ExpectedNextTerm()` with `todoproof.NextCertificate()`, or `todoproof.ExpectedResetTerm()` with `todoproof.ResetCertificate()`, respectively. Retained Todo identity or `core.go` provenance selects the Todo pinned checkers before Guard/generic/synthetic handling; malformed, conflicting, partial, or resolver-failing claims fail closed. Next alone has an order/ID-invariant erased-shape sentinel; Reset is never selected from the `guard.Allow` shape alone because `todo.Reset == guard.Allow`. The fully metadata-free synthetic exception is restricted to genuinely different, non-production handcrafted shapes and is not production evidence.

Production proof checking uses `tt.CheckProof`:

```go
func CheckProof(env TypeEnv, left, right Term, proof Proof) error
```

`internal/proofs/calls` also provides `CheckCallChainProof()` and `CheckReachableClosure(edges, root, declared)` for the pinned call-chain model and declared closure. The closure check is structural evidence, not SSA-to-TT refinement. Tests may use `tt.Eval` as a behavioral or differential oracle, but evaluation is not the production proof-checking mechanism.

## Supported subset and non-claims

The verified refinement subset is deliberately smaller than the full SSA extractor input surface. It covers a pure, single-function, acyclic Boolean CFG with Boolean parameters/constants and exactly one Boolean result. Supported operations are `And`, `Or`, `Xor`, `Not`, `Eq`, and `Ne`, together with jumps, ordered two-way branches, returns, and path-specific phi handling. Every block must be reachable. Unsupported operations, types, cycles, unreachable blocks, malformed certificates, and inconsistent identities or mappings are rejected rather than silently approximated or skipped.

**Blank source parameters versus synthetic bindings:** a Go source parameter declared with the blank identifier `_` is unsupported. `ssaextract.CheckRefinement` and source-backed `ssaextract.CheckSyntheticRefinement` return `ssaextract.ErrUnsupported`, including when fresh extraction wraps the error. This is distinct from metadata-free synthetic IR with a literal `_` TT binding: that case remains accepted by `ssaextract.CheckSyntheticRefinement`, while `ssaextract.CheckRefinement` rejects it with `ssaextract.ErrIdentity`. The synthetic acceptance is not a source-declaration exception or production evidence.

The pinned call-chain example is separate from this refinement subset: its TT model and declared static closure checks do not add general call support to `ssaextract.Translate` or establish SSA-to-TT refinement.

No claim is made for arbitrary Go, general pure interprocedural calls or general call-closure verification, general arithmetic, integer arithmetic/overflow semantics, or integer/unit SSA-to-TT refinement, methods, generics, variadic functions, concurrency, `unsafe`, runtime behavior without explicit semantics, loops outside the stated one-bit TT model, or whole-program verification. The pinned call-chain result is limited to its two declared functions and composed postcondition. A structural extraction check or direct behavioral test does not by itself establish SSA-to-TT refinement or a program property.

Implementation-level claims depend on the Go toolchain, `go/packages`/`go/types`, the pinned `x/tools` SSA builder, GoTT extraction and typed IR, source/entrypoint identity checks, translation and refinement rules, TT terms and proof certificates, the Go-native checker, and tests that ensure required checks fail closed when artifacts are missing or tampered with. These components form the TCB; passing tests do not prove the TCB correct. The source-backed refinement TCB includes the blank `_` source-parameter rejection described above; the metadata-free synthetic literal-`_` TT-binding case is separate and is not production evidence.

## Implementation details and roadmap

- [`docs/design/ssa-tt.md`](docs/design/ssa-tt.md) documents the SSA/TT pipeline, supported-subset rules, trust boundary, and implementation-level result categories.
- [`docs/design/proof-roadmap.md`](docs/design/proof-roadmap.md) records proof-slice scope, historical status, and planned work.

These documents contain the detailed implementation and historical records. This README makes no whole-program or overall completion claim.
