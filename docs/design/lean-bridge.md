# Standalone GoTT Lean entrypoint verification

> **Corrected scope — mandatory, not abandoned:** the objective is Lean
> verification of specific, already implemented Go example entrypoints. It is
> **not** verification of entire applications, programs, or the GoTT compiler.
> Each verification test names one supported Go function and one specification,
> extracts that function's source/SSA, and checks that implementation against an
> authoritative specification. Every claim is limited to that entrypoint, the
> supported subset, and the stated trusted computing base (TCB).
>
> **Current status:** D0 is complete and independently approved by verifier
> **sub169** (`VERDICT: PASS`); the final B1/E1 documentation gate is **sub180**,
> and both are distinct from independent reviewer **sub168**'s constrained **A1
> architecture** `APPROVE`, subject to the mandatory constraints below. B1/E1 are
> complete only for standalone binding/manifest mechanics, and S1 retains its
> artifact-local **PARTIAL** evidence. X1's internal pinned-runner/backend
> integration has final static `APPROVE` from **sub193**; **sub192**
> independently executed the default focused runner tests with PASS and the real
> tagged `RunnerReal` test with PASS in two runs, and verified the Linux
> build-tag fix. P1 has final static `APPROVE` from **sub197** and executed PASS
> from **sub196**. The real public
> `VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)`
> call returned exactly `LeanImplementationLevel` (`Lean implementation-level`)
> with nil error for `GOTT-RESTART-CAP-REACHED-001`. This is a scoped
> named-entrypoint production result only. The authorized T1/F1/A2 slices are
> now **complete for this named entrypoint**, with static reviews and
> independent focused test runs distinguished below. **R1**, **C1**, and
> **V1** are also **complete for this named entrypoint only**: `sub219`'s
> sequential regression matrix passed, `sub221` gave a slice-local static
> `APPROVE`, and `sub220` gave a slice-local scoped `PASS`; see section 4. These
> records are not whole-application/GoTT-compiler verification, overall
> completion, or a `team_victory_audit`; no commit or push is authorized or
> claimed, and microPi remains unchanged. This documentation edit records no new
> implementation or test execution; prior static reviews and executed focused Go
> tests remain distinct.
>
> **microPi is reference material only.** Do not modify microPi, require upstream
> microPi commits or metadata, or make the old microPi-backed production path a
> prerequisite. Its metadata gaps affect only that old path and are not blockers
> to the standalone GoTT design below. This Lean entrypoint verification remains
> mandatory and must not be replaced by the old path or by synthetic mechanics.

The [implementation plan](lean-verification-plan.md) and [shared task
board](verification-board.md) record the remaining work. Their task-local
statuses do not constitute overall completion.

## 1. One standalone GoTT-owned path

The target path is:

```text
one GoTT example function value + one GoTT-owned specification reference
  -> GoTT source loading and SSA extraction
  -> explicit GoTT-owned Lean semantic domain and binding
  -> ephemeral generated manifest
  -> pinned Lean proof of the named implementation entrypoint
  -> source-fidelity/TCB evidence and complete axiom audit
```

The intended production test-site API is:

```go
leanbridge.VerifySpec(t, implementationFunction, goTTSpecID)
```

The function value names exactly one Go implementation entrypoint. The
specification reference names exactly one authoritative, GoTT-owned Lean
specification. There is no general caller-extensible entrypoint registry and no
caller-supplied self-proof. A small reviewed implementation binding may fix the
pair for one specific function identity and its sole GoTT-owned spec/domain. For
the approved first slice, that binding is fixed and reviewed, and resolution
must use `ResolveFunction`. The binding is not a microPi registry and cannot
supply a proof or expected outcome. The test still names both sides, and
mismatched pairs fail closed. Resolution must produce a unique
package/function identity, reject wrappers, ambiguous identities, methods, and
unsupported signatures or SSA constructs, and fail closed on missing or
malformed evidence.

The real public P1 call for the approved named entrypoint returned exactly
`LeanImplementationLevel` with nil error. For unsupported entrypoints,
malformed evidence, weak/invalid results, or execution failures, the API still
fails closed as `Unsupported`; that failure policy does not erase the separately
scoped P1 success.

## 2. Sole specification and semantic domain

For each isolated standalone scenario, GoTT must own **one** Lean specification
and **one** explicit semantic domain. The scenario must be an isolated entrypoint
with **no TT counterpart**. The Lean proof must not consume, reproduce, or use a
parallel microPi specification for the same property. Similar isolated
scenarios are recreated in GoTT rather than imported from microPi.

**A1 architecture constrained `APPROVE` by independent reviewer `sub168`: the
existing genuine GoTT example
`examples/micropi/restartcap.RestartCapReached(restarts int) bool`, with
`maxTeamworkRestarts=3`.** The approved exact source/SSA scope is that existing
function and constant, not an invented fixture. A1 approves architecture only.
The current A1-approved repository artifacts are retained:
`internal/leanbridge/leanexport/export.go`,
`internal/leanbridge/leanexport/export_test.go`, and
`internal/leanbridge/gottspec/restartcap.lean`. Their S1/X1 reviews are
artifact-local only and do not establish production verification. The following
constraints are mandatory:

1. **Width and fixed binding.** Verify `strconv.IntSize == 64` before
   `ResolveFunction`/resolution and before export; fail closed as `Unsupported`
   otherwise. The fixed reviewed binding identifies exactly this
   function/spec/domain pair. Go `int` must not silently become Lean `Nat` or
   `Int`: the single parameter is explicitly represented as a signed `int64`
   with exact range `[-9223372036854775808, 9223372036854775807]`, and the only
   constant is `3` as Lean `Int`. Comparison is signed `>=`, including negative,
   boundary, and above-cap values; no overflow reinterpretation is allowed.

2. **Narrow exporter whitelist.** A separate exporter accepts **only** one block,
   an `(int)->bool` function, one parameter, one `Int` constant equal to `3`, one
   `OpGeq(bool)` with operands parameter then constant, and one final `Return`.
   It rejects any other blocks, values, instructions, successors, phi nodes, or
   operations. It emits `arg0 : Int` and the approved Bool-valued body
   `if arg0 >= (3 : Int) then true else false`, with a conservative declaration
   grammar requiring each dot-separated component to start with an ASCII
   uppercase letter. The original Bool-only exporter still cannot accept the
   entrypoint and must fail closed as `Unsupported`; it must not coerce the
   function to Boolean or change semantics. The signed exporter and its tests
   are retained artifact-local mechanics. X1's separate internal pinned-runner
   evidence is independently reviewed as recorded in section 4; it is
   runner/backend integration, not by itself public production proof. The public
   P1 result is recorded separately below.

3. **Independent specification and equivalence.** The new sole GoTT-owned spec
   returns `false` when `restarts < 3` and `true` otherwise. The equivalence
   theorem relates that result to the extracted implementation and includes
   **both** Int64 bounds, `-9223372036854775808 <= restarts` and
   `restarts <= 9223372036854775807`, as hypotheses. Its proof must use
   `by_cases` on `restarts < 3`. No `True`, self-rooted, self-referential,
   weak/vacuous-result, or out-of-domain statement or claim is acceptable.

No microPi implementation or specification is imported or used as evidence.
microPi is reference material only: no upstream commit, metadata, or runtime path
is required, and the old microPi-backed production path is not a prerequisite.
B1/E1 have now confirmed the standalone source/SSA, constant/function binding,
target `int` width, and deterministic manifest mechanics. The scoped public P1
result and completed T1/F1/A2 named-entrypoint evidence are recorded in
section 4; final R1/C1/V1 slice-local records are complete in section 4. No synthetic fixture,
TT-overlapping example, or int semantics substitution is authorized.

## 3. Ephemeral artifacts and source fidelity

Lean-enabled test setup generates the manifest ephemerally in a test temporary
directory from the approved GoTT-owned specification, semantic domain, and
pinned tool metadata. Generation must be deterministic and clean up on success
and failure. The ephemeral JSON contains deterministic hashes of the **exact
source bytes, canonical-IR bytes, and specification bytes**, and verification
must check the exact bytes. Expected hashes must be anchored to the fixed
reviewed binding or an immutable reviewed manifest before generation; computing
new trust anchors from untrusted input during generation is forbidden because it
would permit pre-generation laundering. Generated manifests and registries are
not persistent GoTT data. The retained GoTT-owned artifact is
`internal/leanbridge/gottspec/restartcap.lean`; no generated manifest is checked
in or added by this documentation slice. The retained specification does not
constitute an ephemeral production manifest or source-fidelity evidence.

An implementation-level Lean claim requires either:

1. **exact-source reconstruction**, including a kernel-checked connection between
   the Lean implementation and the pinned Go source; or
2. an **explicitly approved trusted-generator TCB**, with a versioned generator
   pinned to source and artifact hashes.

Source hashes, manifests, annotations, generated artifacts, deterministic
outputs, and passing tests are consistency or engineering evidence, not
substitutes for that connection. The documented TCB explicitly names the
**resolver, extractor, exporter, manifest generator, and runner**, as well as the
Go toolchain, formal Go semantics, pinned Lean, and trusted generator when option
2 is used. Neither `GenerateManifest` nor a `GOTT_MICROPI_DIR` fallback is
permitted. No claim is an unconditional proof about compiled machine code.

## 4. Genuine proofs, negative checks, and axioms

A positive proof must establish the named, nontrivial entrypoint property using
the actual extracted implementation. A `True` theorem, a proof rooted in the
implementation's own term, `ProofRefl` over that same term, or another
self-referential construction is not acceptable evidence, even if Lean accepts
it and its axiom report is empty.

The approved design reuses the pinned **Lean 4.37.0** runner directly through an
external subprocess, without Lake or microPi. It first compiles the actual
implementation, independent specification, and proof. The runner then generates
an **import-only** audit module that imports those compiled artifacts and emits
`#print axioms` for the relevant proof closure. It parses and audits the complete
report; missing or malformed output fails closed. The only permitted standard
axioms are exactly:

```text
propext
Classical.choice
Quot.sound
```

An empty report is also valid. `sorryAx` and every unexpected or unlisted axiom
fail, and any accepted axiom use is recorded in the claim and TCB. Changing the
allowlist requires architecture and TCB review. Missing Lean/tools, IO failures,
and backend failures return `Unsupported`; they never skip the selected check.
Only `LeanImplementationLevel` is a successful implementation-level result. A
passing audit never repairs a weak statement or a missing source-fidelity
argument.

Artifact-local S1 evidence and the artifact-local portion of X1 remain
**PARTIAL** and separate from B1/E1 standalone mechanics. **sub176** gave S1 semantic `APPROVE`, and **sub175**
recorded a positive compile with pinned Lean 4.37.0 plus expected compile `FAIL`
for the `ge4` and constant-`true` tamper cases. For X1, **sub173** gave final
`APPROVE`, and **sub172** repeatedly ran
`go test ./internal/leanbridge/leanexport -count=1` with PASS and gofmt clean.
The currently observed artifact-local theorem axioms are drawn from `propext`,
`Classical.choice`, and `Quot.sound`, with no `sorryAx` observed.

**X1 internal pinned-runner evidence — independently reviewed.** **sub193**
gave final static `APPROVE` (a static review, not a test run). **sub192**
independently executed the default focused runner tests with PASS and the real
tagged `RunnerReal` test with PASS in two runs; the Linux build-tag fix was
verified. The focused selections are
`go test ./internal/leanbridge -run 'TestRestartCap.*Runner' -count=1` and
`go test -tags leanbridge ./internal/leanbridge -run 'TestRestartCap.*RunnerReal' -count=1 -v`.
Earlier **sub191**/background **bg104** reports are historical rather than the
independent approval. The real run exercised actual extracted `RestartCapReached`
-> B1 -> E1 -> internal pinned Lean backend and compiled `Implementation` +
`Specification` before auditing the closure with `leanprover/lean4:v4.37.0`.
`Implementation` and `Specification` depended on no axioms; the theorem reported
exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`.
`internal/leanbridge/entrypoint_manifest.go` records the runner TCB string
`github.com/DustinEwan/GoTT/internal/leanbridge.runPinnedLean (pinnedLeanRunner; import-only #print axioms audit)`.
This is internal runner/backend integration, separate from S1 artifact-local
evidence, the artifact-local X1 exporter evidence, and B1/E1 standalone
mechanics; it is not by itself public production proof.

**P1 public named-entrypoint production evidence.** **sub197** gave final
static `APPROVE`, and **sub196** separately executed the real public test with
PASS. The exact command
`go test -tags leanbridge ./internal/leanbridge -run 'TestVerifySpecRealRestartCapReached' -count=1 -v`
passed in **2.33s**. A subsequent independent root run of the same real focused test passed in **1.882s**. The real public call
`VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)`
returned exactly `LeanImplementationLevel` (string `Lean implementation-level`)
with **nil error**. The specification ID is `GOTT-RESTART-CAP-REACHED-001`.
An independent default-package run, `go test ./internal/leanbridge -count=1`,
passed in **25.014s** **before the test-only log additions**. **sub195** also
ran the real test after those log additions; no post-edit default-package rerun
is claimed.

The supported subset is signed Int64 `arg0 >= 3` returning Bool with body
`if arg0 >= (3 : Int) then true else false`, and both explicit Int64 bounds:
`-9223372036854775808 <= arg0` and `arg0 <= 9223372036854775807`. The domain is
Go `int`, Lean `Int`, width 64 signed, with min/max
`-9223372036854775808`/`9223372036854775807`. The toolchain is
`leanprover/lean4:v4.37.0`.

Logged SHA-256 values are: canonical IR
`626332d9d071431fa7091f4d21c1b9d72f7af258e90c052124696e3cd1d30390`; specification
`0eea2bf24fbd8c6bb30dbb313ead61fc85a1f3fa337a5676d5735627279b579d`; source
`66d6d880c7a24615918531faab19a1266feb378716808d9dd2e98843dd445085`; implementation
`ab49b0d5de75b3a548eaf87be18551930f983f5abafe1076caf8a7260f9b6740`; manifest
`1b760142d117787f4d91a56729fd8da46c1ae4f7b4150a68a16480239cd709a8`; combined
source `66acfb8f5a91345b3438f624fb5e129bc03cb404e3efda2addfb41772180e510`; observed
Lean executable `674e7425922f6c337df38afb90d0ea81903e99edd1eb57a13520dafa6b82b7ca`.
The executable hash is machine-specific evidence, not a universal pinned binary
hash. The full logged manifest TCB names `ResolveFunction`, `ExtractFunction`,
`ExportSigned64Geq`, `newRestartCapManifestSession`, signed Lean `Int` with
explicit bounds, and `runPinnedLean` with an import-only `#print axioms` audit.
The closure audit reports Implementation with no axioms, Specification with no
axioms, and the theorem exactly `[propext, Classical.choice, Quot.sound]`, with
no `sorryAx`.

Earlier synthetic orchestration tests established fail-closed handling of public
weak/invalid results and cleanup failures. They remain mechanics-only evidence
and do not turn fake public reports into positive proofs. P1 is a scoped
named-entrypoint production result only, not whole-application/compiler
verification or overall completion.

**T1/F1/A2 named-entrypoint slice evidence — complete; final R1/C1/V1 evidence follows.**

- **T1:** **sub215** gave final static `APPROVE` but ran no tests. **sub214**
  independently ran
  `go test ./internal/leanbridge -run 'TestRestartCapT1|TestVerifySpecSyntheticFixedIDDispatchAndResultGate' -count=1 -v`
  with PASS in **10.361s**. Public `VerifySpec` rejected wrong-function,
  embedded-spec, source, implementation, specification, expected-result, and
  proof-artifact tampering, plus width/out-of-domain tampering, with **zero
  sentinel run calls**. Internal cases covered identity, missing bounds,
  synthetic `True`, self-rooted proofs, unbounded claims, hash laundering, and
  wrong shape. The public weak/invalid result gate rejected every result except
  `LeanImplementationLevel`.
- **F1:** **sub205** gave final static `APPROVE` but ran no tests. **sub206**
  independently ran
  `go test ./internal/leanbridge -run 'TestRestartCapF1' -count=1 -v` with PASS
  in **0.709s**. Public missing-Lean, wrong-version-probe, no-follow `ELOOP` IO,
  and unsupported-semantics cases returned `Unsupported`/`ErrUnsupported` at the
  intended stages with no fallback.
- **A2:** **sub203** approved initial fixes only. **sub207** then changed the
  production runner map guard from `len > 0` to non-nil and made test expectations
  literal, so a present empty non-nil map cannot bypass stdout comparison.
  **sub211** gave a **fresh post-change static `APPROVE`** (not a test run), and
  **sub210** independently ran
  `go test ./internal/leanbridge -run 'TestRestartCapA2' -count=1 -v` with PASS
  in **11.240s**: all **4 top-level tests and 30 subtests**, including public
  invalid audits and the empty-map regression. Valid empty/allowed reports in
  internal mechanics and the genuine P1 proof remain distinct; fake public
  reports are rejection-only.
- **Post-A2 genuine public Lean check:** **sub216** ran
  `go test -tags leanbridge ./internal/leanbridge -run '^TestVerifySpecRealRestartCapReached$' -count=1 -v`
  with PASS in **5.272s**. Public `VerifySpec` still returned
  `LeanImplementationLevel` with nil error; the theorem reported only
  `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.

These results are complete only for the authorized named-entrypoint slice. They
do not expand the earlier S1/X1 artifact-local or B1/E1 standalone statuses.
Final R1/C1/V1 records below are likewise slice-local.

**Final R1/C1/V1 evidence — complete only for the named
`examples/micropi/restartcap.RestartCapReached` slice:**

- **R1 — complete (`sub219`; sequential; no files edited):** `go test ./... -count=1`
  PASS, with 23 packages ok (`internal/leanbridge` **38.620s**,
  `internal/integration` **35.561s**, `internal/ssaextract` **102.837s**);
  `go test -race ./... -count=1` PASS, with all 23 packages ok, background
  `bg105` exit 0 after harness timeout (`internal/integration` **195.024s**,
  `internal/leanbridge` **156.921s**, `internal/ssaextract` **183.588s**);
  `go vet ./...` PASS with no output; `test -z "$(gofmt -l .)"` PASS with no
  output; and `git diff --check` PASS with no output.
- **C1 — final static `APPROVE` (`sub221`), scoped only to
  `examples/micropi/restartcap.RestartCapReached` and the GoTT
  implementation/spec/backend/TCB:** source fidelity/hash anchors, no fallback,
  the non-vacuous bounded proof, and T1/F1/A2 plus R1 evidence were approved.
  C1 made no whole-application or compiler claim and was a static review, not a
  test run.
- **V1 — final scoped `PASS` (`sub220`):** ran exactly
  `go test -tags leanbridge ./internal/leanbridge -run '^TestVerifySpecRealRestartCapReached$' -count=1 -v`
  once, PASS in **2.209s**. Public `VerifySpec` returned exactly
  `LeanImplementationLevel` with nil error for
  `GOTT-RESTART-CAP-REACHED-001`; the signed Int64 `arg0 >= 3` Bool lowering,
  logged hashes/full TCB (the P1 evidence above), and pinned Lean **4.37.0**
  were checked. The theorem reported only `propext`, `Classical.choice`, and
  `Quot.sound`, with no `sorryAx`.

These are slice-local records only. They are **not** whole-application/compiler
verification, overall completion, a `team_victory_audit`, a commit, or a push.
No microPi change is authorized or claimed, and all prior X1/P1/T1/F1/A2
evidence and distinctions remain unchanged.

The standalone B1/E1 evidence is:

- **B1:** `internal/leanbridge/entrypoint_binding.go` and
  `internal/leanbridge/entrypoint_binding_test.go` exist. Static challenger
  **sub184** gave final `APPROVE` but ran no tests. Verifier **sub183** separately
  ran `go test ./internal/leanbridge -run 'TestRestartCap.*Binding' -count=1`
  with PASS, plus focused verbose confirmation; gofmt was clean.
- **E1:** `internal/leanbridge/entrypoint_manifest.go` and
  `internal/leanbridge/entrypoint_manifest_test.go` exist. Static challenger
  **sub187** gave `APPROVE` but ran no tests. Verifier **sub186** separately ran
  `go test ./internal/leanbridge -run 'TestRestartCap.*Manifest' -count=1`
  with PASS, plus verbose confirmation; gofmt was clean. The reviewed
  implementation SHA-256 is
  `ab49b0d5de75b3a548eaf87be18551930f983f5abafe1076caf8a7260f9b6740`, and the
  canonical IR SHA-256 is
  `626332d9d071431fa7091f4d21c1b9d72f7af258e90c052124696e3cd1d30390`.
  Deterministic generation/read-back/tamper/width/shape/IO/cleanup tests passed.

These B1/E1 results are complete only for standalone binding/manifest mechanics.
They do not by themselves establish the separate public P1 result or final
source-fidelity integration. P1's scoped public result and the completed
T1/F1/A2 named-entrypoint evidence are recorded independently above; X1's
internal runner result is also separate. Artifact-local S1/X1 and standalone
B1/E1 evidence do not expand those scoped results; final R1/C1/V1 slice-local
records are complete above.

The retained acceptance criteria for the named-entrypoint slices are:

- **positive proof:** a genuine kernel-checked proof passes with both Int64
  bounds, a `by_cases` proof on `restarts < 3`, and a clean or explicitly allowed
  relevant-closure axiom audit (recorded for the scoped P1 result above);
- **tamper rejection:** changed source/identity, implementation, specification,
  expected result, or proof is rejected as `Unsupported`, and synthetic
  True/self-rooted constructions are not accepted as production evidence;
- **wrong or weak evidence:** wrong width/shape, either missing Int64 bound,
  weak/vacuous results, and out-of-domain claims are rejected;
- **missing tooling and failures:** missing Lean, its pinned toolchain, required
  executables, IO operations, or backends fails the selected check rather than
  skipping it, and production verification fails closed as `Unsupported`;
- **axiom audit tests:** allowed, missing, malformed, `sorryAx`, and
  unexpected/unlisted-axiom reports produce the required outcomes; and
- **final regression checks (R1, complete — sub219):** the full normal tests,
  race tests, `go vet`, formatting, and full-diff checks are recorded above;
  the focused T1/F1/A2 runs are also recorded above.

T1/F1/A2 are complete only for this named-entrypoint slice as detailed above.
R1's sequential regressions and the final C1/V1 slice-local reviews are complete
as recorded above. The A1 architecture approval itself ran
no implementation or tests. X1's final static `APPROVE` is from **sub193**, while
**sub192** executed the default focused runner tests and real tagged `RunnerReal`
test (two passes) and verified the Linux build-tag fix. P1's final static
`APPROVE` is from **sub197**, with executed PASS from **sub196**; **sub195** also
ran the real test after the test-only log additions. No post-edit default-package
rerun is claimed. For T1/F1/A2, static approvals **sub215**, **sub205**, and fresh
post-change **sub211** are separate from independent executions **sub214**,
**sub206**, and **sub210**; sub203's initial-only A2 review and sub207's changes
are also distinct. Sub216's post-A2 genuine public Lean run is recorded above.
This documentation reconciliation runs no new tests.

## 5. Old microPi-backed path and TT claims

The old microPi-backed production path is not a prerequisite for, or evidence
substitute for, this standalone design. Existing microPi code and tests do not
make a current production proof claim. No microPi change, upstream metadata
repair, restart-cap binding, or synthetic manifest can waive the standalone
Lean objective.

Existing TT code, tests, and separately scoped claims remain unchanged and are
regression evidence only for those claims. TT is not the new Lean proof kernel,
a Lean binding, or a parallel specification for the same isolated property.
This document does not alter those TT claims or their documentation.

## 6. Claim and completion rules

Unsupported entrypoints, malformed evidence, weak/invalid results, and execution
failures still produce **Unsupported** and fail closed. Structural extraction,
differential execution, model-only TT proofs, direct Go tests, and synthetic tool
mechanics cannot be upgraded into an implementation-level Lean proof. The
separately recorded P1 success is limited to its named entrypoint and supported
subset.

A successful result must name the single function, specification ID,
source/canonical-IR/spec hashes, supported subset, toolchain, and explicit TCB.
The recorded P1 result names `RestartCapReached`, `GOTT-RESTART-CAP-REACHED-001`,
and the logged evidence above. Only `LeanImplementationLevel` is success for that
scoped entrypoint. Failure of an independent test remains
visible under that test; it cannot be hidden by a successful claim for another
entrypoint.

No task, review, test run, or documentation change may be reported as overall
completion. Do not run or report a **team_victory_audit** as a completion claim.
No commit or push is authorized without explicit approval.
