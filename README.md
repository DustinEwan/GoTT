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

## Lean entrypoint verification (scoped production result recorded)

Mandatory standalone Lean verification targets **specific implemented Go example entrypoints**, not entire applications or the GoTT compiler. Each production verification test names one supported Go function and one authoritative specification, extracts that function's source/SSA, and checks the implementation against that specification. Claims remain limited to the entrypoint, supported subset, and TCB. Existing TT claims below are separate and unchanged.

**Current status:** D0's original documentation update was independently approved by `sub169` (`VERDICT: PASS`); the final B1/E1 documentation gate is `sub180`, and both are distinct from `sub168`'s constrained A1 architecture approval. B1/E1 are complete **only for standalone binding/manifest mechanics**. S1 retains `internal/leanbridge/gottspec/restartcap.lean` with artifact-local PARTIAL evidence (`sub176` semantic approval and `sub175` pinned Lean positive/tamper checks); that artifact-local evidence is not itself the public production result. X1's internal pinned-runner/backend integration now has final static `APPROVE` from `sub193`, and `sub192` independently executed the default focused runner tests with PASS and the real tagged `RunnerReal` test with PASS in two runs. The Linux build-tag fix was verified. P1 now has final static `APPROVE` from `sub197` and executed PASS from `sub196` for the named entrypoint. The real public call described below returned `LeanImplementationLevel` with nil error. This is a scoped named-entrypoint production result only. The authorized T1/F1/A2 slices are now **complete for this named entrypoint**, with static reviews and independent focused test runs distinguished below. **R1**, **C1**, and **V1** are also **complete for this named entrypoint only**: `sub219`'s sequential regression matrix passed, `sub221` gave a slice-local static `APPROVE`, and `sub220` gave a slice-local scoped `PASS` with the exact focused public test run recorded below. These are not whole-application/GoTT-compiler verification, overall completion, or a `team_victory_audit`; no commit or push is authorized or claimed, and microPi remains unchanged.

**Standalone evidence — static reviews and executed tests are separate:**

- **B1:** `internal/leanbridge/entrypoint_binding.go` and `entrypoint_binding_test.go` exist. Static challenger `sub184` gave final `APPROVE` but ran no tests. Verifier `sub183` separately ran `go test ./internal/leanbridge -run 'TestRestartCap.*Binding' -count=1` with PASS, plus focused verbose confirmation; gofmt was clean.
- **E1:** `internal/leanbridge/entrypoint_manifest.go` and `entrypoint_manifest_test.go` exist. Static challenger `sub187` gave `APPROVE` but ran no tests. Verifier `sub186` separately ran `go test ./internal/leanbridge -run 'TestRestartCap.*Manifest' -count=1` with PASS, plus verbose confirmation; gofmt was clean. The reviewed implementation SHA-256 is `ab49b0d5de75b3a548eaf87be18551930f983f5abafe1076caf8a7260f9b6740`, and the canonical IR SHA-256 is `626332d9d071431fa7091f4d21c1b9d72f7af258e90c052124696e3cd1d30390`. Deterministic generation/read-back/tamper/width/shape/IO/cleanup tests passed. These results remain standalone binding/manifest evidence and do not replace the separately recorded P1 public result.

**X1 internal pinned-runner evidence — independently reviewed:**

- **sub193** gave final static `APPROVE` (a static review, not a test run). **sub192** independently executed the default focused runner tests with PASS and the real tagged `RunnerReal` test with PASS in two runs. The Linux build-tag fix was verified. The focused selections are `go test ./internal/leanbridge -run 'TestRestartCap.*Runner' -count=1` and `go test -tags leanbridge ./internal/leanbridge -run 'TestRestartCap.*RunnerReal' -count=1 -v`; earlier `sub191`/background `bg104` reports are historical, not the independent approval.
- The real Lean-tagged run exercised actual extracted `RestartCapReached` -> B1 -> E1 -> internal pinned Lean backend and compiled `Implementation` + `Specification` before auditing the closure with `leanprover/lean4:v4.37.0`. `Implementation` and `Specification` depended on no axioms; the theorem reported exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`.
- `internal/leanbridge/entrypoint_manifest.go` records the runner TCB string `github.com/DustinEwan/GoTT/internal/leanbridge.runPinnedLean (pinnedLeanRunner; import-only #print axioms audit)`.

This is runner/backend integration, not by itself a public production proof. It remains distinct from S1 artifact-local evidence, the earlier X1 artifact-local exporter evidence, and B1/E1 standalone mechanics.

**P1 public named-entrypoint production evidence:**

- **sub197** gave final static `APPROVE`; **sub196** separately executed the real public test with PASS. The exact command `go test -tags leanbridge ./internal/leanbridge -run 'TestVerifySpecRealRestartCapReached' -count=1 -v` passed in **2.33s**. A subsequent independent root run of the same real focused test passed in **1.882s**.
- The real public call `VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)` returned exactly `LeanImplementationLevel` (string `Lean implementation-level`) with **nil error**. The specification ID is `GOTT-RESTART-CAP-REACHED-001`.
- An independent default-package run, `go test ./internal/leanbridge -count=1`, passed in **25.014s** **before the test-only log additions**. `sub195` also ran the real test after those log additions; no post-edit default-package rerun is claimed.
- The supported subset is signed Int64 `arg0 >= 3` returning Bool, with body `if arg0 >= (3 : Int) then true else false`, and both explicit Int64 bounds: `-9223372036854775808 <= arg0` and `arg0 <= 9223372036854775807`. The domain is Go `int`, Lean `Int`, width 64, signed, with min/max `-9223372036854775808`/`9223372036854775807`.
- Logged SHA-256 values are: canonical IR `626332d9d071431fa7091f4d21c1b9d72f7af258e90c052124696e3cd1d30390`; specification `0eea2bf24fbd8c6bb30dbb313ead61fc85a1f3fa337a5676d5735627279b579d`; source `66d6d880c7a24615918531faab19a1266feb378716808d9dd2e98843dd445085`; implementation `ab49b0d5de75b3a548eaf87be18551930f983f5abafe1076caf8a7260f9b6740`; manifest `1b760142d117787f4d91a56729fd8da46c1ae4f7b4150a68a16480239cd709a8`; combined source `66acfb8f5a91345b3438f624fb5e129bc03cb404e3efda2addfb41772180e510`; and observed Lean executable `674e7425922f6c337df38afb90d0ea81903e99edd1eb57a13520dafa6b82b7ca`. The executable hash is machine-specific evidence, not a universal pinned binary hash.
- The toolchain is `leanprover/lean4:v4.37.0`. The full logged manifest TCB names `ResolveFunction`, `ExtractFunction`, `ExportSigned64Geq`, `newRestartCapManifestSession`, signed Lean `Int` with explicit bounds, and `runPinnedLean` with an import-only `#print axioms` audit.
- The closure audit reports Implementation with no axioms, Specification with no axioms, and the theorem exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`.
- Earlier synthetic orchestration tests established fail-closed handling of public weak/invalid results and cleanup failures. They remain mechanics-only evidence; they do not turn fake public reports into positive production proofs.

**T1/F1/A2 named-entrypoint slice evidence — complete; final R1/C1/V1 evidence follows:**

- **T1:** `sub215` gave final static `APPROVE` but ran no tests. `sub214` independently ran `go test ./internal/leanbridge -run 'TestRestartCapT1|TestVerifySpecSyntheticFixedIDDispatchAndResultGate' -count=1 -v`, PASS in **10.361s**. Public `VerifySpec` rejected wrong-function, embedded-spec, source, implementation, specification, expected-result, and proof-artifact tampering, plus width/out-of-domain tampering, with **zero sentinel run calls**. Internal cases covered identity, missing bounds, synthetic `True`, self-rooted proofs, unbounded claims, hash laundering, and wrong shape. The public weak/invalid result gate rejected every result except `LeanImplementationLevel`.
- **F1:** `sub205` gave final static `APPROVE` but ran no tests. `sub206` independently ran `go test ./internal/leanbridge -run 'TestRestartCapF1' -count=1 -v`, PASS in **0.709s**. Public missing-Lean, wrong-version-probe, no-follow `ELOOP` IO, and unsupported-semantics cases returned `Unsupported`/`ErrUnsupported` at the intended stages with no fallback.
- **A2:** `sub203` approved initial fixes only. `sub207` then changed the production runner map guard from `len > 0` to non-nil and made test expectations literal, so a present empty non-nil map cannot bypass stdout comparison. **sub211** gave a fresh post-change static `APPROVE` (not a test run), and `sub210` independently ran `go test ./internal/leanbridge -run 'TestRestartCapA2' -count=1 -v`, PASS in **11.240s**: all **4 top-level tests and 30 subtests**, including public invalid audits and the empty-map regression. Valid empty/allowed reports in internal mechanics and the genuine P1 proof remain distinct; fake public reports are rejection-only.
- **Post-A2 genuine public Lean confirmation:** `sub216` ran `go test -tags leanbridge ./internal/leanbridge -run '^TestVerifySpecRealRestartCapReached$' -count=1 -v`, PASS in **5.272s**. Public `VerifySpec` still returned `LeanImplementationLevel` with nil error, and the theorem reported only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.

**Final R1/C1/V1 evidence — complete only for the named `examples/micropi/restartcap.RestartCapReached` slice:**

- **R1 — complete (`sub219`; sequential; no files edited):** `go test ./... -count=1` PASS, with 23 packages ok (`internal/leanbridge` **38.620s**, `internal/integration` **35.561s**, `internal/ssaextract` **102.837s**); `go test -race ./... -count=1` PASS, with all 23 packages ok, background `bg105` exit 0 after harness timeout (`internal/integration` **195.024s**, `internal/leanbridge` **156.921s**, `internal/ssaextract` **183.588s**); `go vet ./...` PASS with no output; `test -z "$(gofmt -l .)"` PASS with no output; and `git diff --check` PASS with no output.
- **C1 — final static `APPROVE` (`sub221`), scoped only to `examples/micropi/restartcap.RestartCapReached` and the GoTT implementation/spec/backend/TCB:** source fidelity/hash anchors, no fallback, the non-vacuous bounded proof, and T1/F1/A2 plus R1 evidence were approved. C1 made no whole-application or compiler claim and was a static review, not a test run.
- **V1 — final scoped `PASS` (`sub220`):** ran exactly `go test -tags leanbridge ./internal/leanbridge -run '^TestVerifySpecRealRestartCapReached$' -count=1 -v` once, PASS in **2.209s**. Public `VerifySpec` returned exactly `LeanImplementationLevel` with nil error for `GOTT-RESTART-CAP-REACHED-001`; the signed Int64 `arg0 >= 3` Bool lowering, logged hashes/full TCB, and pinned Lean **4.37.0** were checked. The theorem reported only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.

These are slice-local records only. They are **not** whole-application/compiler verification, overall completion, a `team_victory_audit`, a commit, or a push. All prior X1/P1/T1/F1/A2 evidence and distinctions remain unchanged.

The A1-approved first implementation slice targets the existing genuine GoTT example `examples/micropi/restartcap.RestartCapReached(restarts int) bool`, with `maxTeamworkRestarts=3`. The retained S1 specification supplies the GoTT-owned signed-int property and domain artifact locally. B1/E1 provide standalone binding and manifest mechanics; they do not by themselves establish the separate public production result. The X1 internal run exercises actual extraction through B1/E1 to the internal backend without by itself establishing public production proof. Unsupported entrypoints, malformed evidence, weak/invalid results, and failures still fail closed as `Unsupported`; no implicit `Nat`/`Int` conversion or alternate fixture is permitted.

The new path must have no TT counterpart or parallel microPi specification, and no microPi implementation or specification may be imported or used as evidence. microPi remains reference material only: no upstream commit, metadata, or runtime path is required; do not modify microPi or make the old microPi-backed production path a prerequisite. A small reviewed spec selector is only a fixed implementation binding, not a caller-supplied proof or general/microPi registry.

See the [Lean verification plan](docs/design/lean-verification-plan.md), [architecture](docs/design/lean-bridge.md), and [shared task board](docs/design/verification-board.md). These documents record only scoped named-entrypoint results and the completed T1/F1/A2, R1, C1, and V1 slice evidence above. R1/C1/V1 completion is limited to the named `RestartCapReached` entrypoint and its stated subset/TCB. No whole-application/compiler verification, overall completion, `team_victory_audit`, commit, or push is claimed or authorized; microPi remains unchanged.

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
- [`docs/design/lean-bridge.md`](docs/design/lean-bridge.md) and [`internal/leanbridge/README.md`](internal/leanbridge/README.md) describe the standalone Lean entrypoint-verification design and its separately scoped public P1 result.
- [`docs/design/lean-verification-plan.md`](docs/design/lean-verification-plan.md) and [`docs/design/verification-board.md`](docs/design/verification-board.md) record the planned implementation slices, owners, dependencies, and acceptance evidence.

These documents contain the detailed implementation and historical records. This README makes no whole-program or overall completion claim.
