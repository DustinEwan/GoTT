# Shared Lean verification task board

> **Scope:** one supported Go example entrypoint and one authoritative
> specification per test; not whole applications or the GoTT compiler. Claims are
> entrypoint-specific and limited to the supported subset and TCB. Lean entrypoint
> verification is mandatory and cannot be abandoned or weakened.
>
> **Now:** D0's original documentation update is complete and was independently
> approved by verifier **sub169** (`VERDICT: PASS`); the final B1/E1 documentation
> gate is **sub180**, and both are distinct from A1's constrained `APPROVE` by
> **sub168**. B1/E1 are complete **only for standalone binding/manifest
> mechanics**. S1 retains artifact-local **PARTIAL** specification/proof evidence.
> X1's internal pinned-runner/backend integration has final static `APPROVE`
> from **sub193**; **sub192** independently executed the default focused runner
> tests with PASS and the real tagged `RunnerReal` test with PASS in two runs,
> and verified the Linux build-tag fix. P1 has final static `APPROVE` from
> **sub197** and executed PASS from **sub196**. The real public
> `VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)`
> call returned exactly `LeanImplementationLevel` (`Lean implementation-level`)
> with nil error for `GOTT-RESTART-CAP-REACHED-001`. This is a scoped
> named-entrypoint production result only. The authorized T1/F1/A2 slices are
> now **complete for this named entrypoint**, with static reviews and
> independent focused test runs distinguished below. **R1**, **C1**, and
> **V1** are also **complete for this named entrypoint only**: `sub219`'s
> sequential regression matrix passed, `sub221` gave a slice-local static
> `APPROVE`, and `sub220` gave a slice-local scoped `PASS`; see the rows and
> final evidence below. These records are not whole-application/GoTT-compiler
> verification, overall completion, or a `team_victory_audit`; no commit or push
> is authorized or claimed, and microPi remains unchanged. This documentation
> edit records no new implementation or test execution; prior static reviews
> and executed focused Go tests remain distinct.
>
> **Isolation:** microPi is reference material only. Do not modify microPi, require
> upstream commits/metadata, or use the old microPi-backed production path as a
> prerequisite. Existing microPi metadata gaps affect only that old path. No
> microPi implementation or specification is imported or used as evidence. Use
> one new, sole GoTT-owned Lean specification and semantic domain per isolated
> entrypoint with no TT counterpart and no parallel microPi specification for the
> same property.

Statuses are task-local. **No task, review, test run, or collection of tasks may be
reported as overall completion. Do not run or report a `team_victory_audit` as a
completion claim. No commit or push without explicit approval.**

| ID | Non-overlapping task | Depends on | Owner / role | Status | Acceptance evidence |
| --- | --- | --- | --- | --- | --- |
| D0 | Correct this documentation slice: scope, standalone ownership, current status, plan, board, and README links. Do not change production code or tests. | None | Documentation implementer | **Complete — documentation only; original approval sub169; final B1/E1 documentation gate sub180** | The original D0 update edited only `docs/design/lean-verification-plan.md`, `docs/design/verification-board.md`, `docs/design/lean-bridge.md`, and `internal/leanbridge/README.md`. Verifier **sub169** returned `VERDICT: PASS` for that original update; this approval does not cover later status changes. The final B1/E1 documentation gate is **sub180**, and both sub169 and sub180 are distinct from sub168's A1 approval. This later update edits only root `README.md`, the two design documents named above, `docs/design/lean-bridge.md`, and `internal/leanbridge/README.md`; it does not edit production code/tests or microPi. Acceptance requires `git diff --check`. No overall completion claim is made; the separately scoped P1 `LeanImplementationLevel` result is recorded below. |
| A1 | Independent architecture approval for the existing `examples/micropi/restartcap.RestartCapReached(restarts int) bool` first slice with `maxTeamworkRestarts=3`; the no-TT-counterpart scenario, independent property, explicit 64-bit signed domain and signed `>=` semantics, new sole GoTT-owned spec/domain, narrow int extension, source-fidelity route, pinned Lean, and TCB are approved only subject to the constraints below. | D0 | Independent architecture reviewer **sub168** | **Constrained APPROVE — sub168; architecture only; not proof/completion** | Independent approval from sub168 names the existing entrypoint/constant, exact source/SSA shape, independent property, signed width/range and comparison semantics, sole GoTT-owned spec/domain, narrow extension, source-fidelity route, Lean 4.37.0 pin, explicit TCB, and no TT counterpart. The binding constraints are recorded below. No implementation or test run is claimed. |
| B1 | Isolate and bind only the existing approved `RestartCapReached` GoTT example for standalone mechanics; do not add a fixture or copy microPi implementation/spec as evidence. | A1 | GoTT example entrypoint reviewer | **Complete — standalone binding mechanics only; public P1 result is separate** | `internal/leanbridge/entrypoint_binding.go` and `entrypoint_binding_test.go` exist. Static challenger **sub184** gave final `APPROVE` but ran no tests. Verifier **sub183** separately ran `go test ./internal/leanbridge -run 'TestRestartCap.*Binding' -count=1` with PASS, plus focused verbose confirmation; gofmt was clean. These are executed focused Go test results, not static-review results. B1 establishes no TT counterpart or production Lean proof claim by itself; the separate public P1 result is recorded below. |
| S1 | Add only the A1-approved GoTT-owned Lean specification and explicit 64-bit signed `int` domain with signed `>=` semantics; no microPi/TT parallel specification. Production extracted-Go/SSA integration is separate from P1. | A1 | GoTT-owned Lean specification author | **PARTIAL — artifact-local spec/proof only; public P1 result is separate** | The A1-approved repository artifact `internal/leanbridge/gottspec/restartcap.lean` is retained. **sub176** gave semantic `APPROVE`; **sub175** recorded a positive compile with pinned **Lean 4.37.0** and expected compile `FAIL` for the `ge4` and constant-`true` tamper cases. The reviewed artifact identifies the property `false` for `restarts < 3` and `true` otherwise, both exact signed Int64 bounds, constant 3 as Lean `Int`, and the `by_cases` proof on `restarts < 3`. This remains artifact-local proof evidence only and does not by itself establish the public production result; the separate X1 internal run and P1 public result are recorded below without changing S1's scope. |
| E1 | Implement standalone test-site function/spec binding, a small reviewed fixed implementation binding, unique source/type/SSA extraction, target-width/constant checks, and deterministic ephemeral manifest generation/cleanup without microPi prerequisites. | A1, B1 (standalone); S1/X1 for production integration only | Standalone harness/extractor implementer | **Complete — standalone manifest/harness mechanics only; public P1 result is separate** | `internal/leanbridge/entrypoint_manifest.go` and `entrypoint_manifest_test.go` exist. Static challenger **sub187** gave `APPROVE` but ran no tests. Verifier **sub186** separately ran `go test ./internal/leanbridge -run 'TestRestartCap.*Manifest' -count=1` with PASS, plus verbose confirmation; gofmt was clean. The reviewed implementation SHA-256 is `ab49b0d5de75b3a548eaf87be18551930f983f5abafe1076caf8a7260f9b6740`, and the canonical IR SHA-256 is `626332d9d071431fa7091f4d21c1b9d72f7af258e90c052124696e3cd1d30390`. Deterministic generation/read-back/tamper/width/shape/IO/cleanup tests passed. The fixed selector supplies no proof and requires no `GenerateManifest`, `GOTT_MICROPI_DIR`, microPi registry, or runtime path. This does not by itself establish the separate public P1 source-fidelity/result claim; X1's internal runner mechanics and P1's public result are recorded separately and do not expand E1's standalone completion. |
| X1 | Implement only the A1-approved narrow signed-int extension for one signed `int64` parameter, constant 3 as Lean `Int`, signed `>=`, and return, plus exact-source reconstruction or approved generator TCB and pinned Lean runner. The original Bool-only exporter must continue to fail closed. | A1; B1/E1/S1 for production integration | Lean exporter/runner implementer | **Internal runner/backend integration independently approved — sub193; public production proof is separate** | The retained A1-approved artifacts `internal/leanbridge/leanexport/export.go` and `export_test.go` implement the artifact-local mechanics. **sub173** gave final `APPROVE`; **sub172** repeatedly ran `go test ./internal/leanbridge/leanexport -count=1` with PASS and gofmt clean. The exporter emits `arg0 : Int` with body `if arg0 >= (3 : Int) then true else false` and rejects other shapes. **sub193** gave final static `APPROVE`; **sub192** independently executed the default focused runner tests with PASS and the real tagged `RunnerReal` test with PASS in two runs, and verified the Linux build-tag fix. This is internal runner/backend integration, not by itself public production proof or a substitute for the separately completed T1/F1/A2 named-entrypoint evidence or the final R1/C1/V1 slice-local records below; see the scoped evidence below. |
| P1 | Produce the first genuine positive production Lean proof for the single A1-approved `RestartCapReached` entrypoint, constant 3, and signed `>=` property. | A1, B1, S1, E1, X1 (production integration) | GoTT Lean proof implementer | **Scoped named-entrypoint production result — sub197 final static APPROVE; sub196 executed PASS** | The exact command `go test -tags leanbridge ./internal/leanbridge -run 'TestVerifySpecRealRestartCapReached' -count=1 -v` passed in **2.33s**. A subsequent independent root run of the same real focused test passed in **1.882s**. Real public `VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)` returned exactly `LeanImplementationLevel` (`Lean implementation-level`) with nil error for `GOTT-RESTART-CAP-REACHED-001`. The supported subset is signed Int64 `arg0 >= 3` returning Bool with body `if arg0 >= (3 : Int) then true else false` and both explicit Int64 bounds. The default `go test ./internal/leanbridge -count=1` independently passed in **25.014s** before test-only log additions; sub195 also ran the real test after additions, and no post-edit default rerun is claimed. Hashes, domain/TCB, closure, and scope limits are recorded below. This is not whole-application/compiler verification or overall completion. |
| T1 | Demonstrate tamper rejection and wrong/weak evidence rejection for the approved entrypoint. | X1, S1; P1 for end-to-end evidence | Independent negative-test implementer | **Complete — named-entrypoint T1 slice only; sub215 final static APPROVE; sub214 independent focused PASS (10.361s)** | See the completed T1 evidence below: sub214's exact focused command passed in 10.361s; public `VerifySpec` tamper cases had zero sentinel run calls, internal identity/bounds/synthetic/self-rooted/unbounded/hash-laundering/shape cases rejected, and the public result gate rejected all but `LeanImplementationLevel`. Hash anchors and prior S1/E1/X1 scopes remain unchanged. |
| F1 | Demonstrate missing Lean/toolchain/executable, IO/backend, and unsupported-semantics failure behavior. | B1, S1; X1 for post-extension missing-tool cases | Standalone runner test implementer | **Complete — named-entrypoint F1 slice only; sub205 final static APPROVE; sub206 independent focused PASS (0.709s)** | See the completed F1 evidence below: sub206's exact focused command passed in 0.709s; public missing-Lean, wrong-version-probe, no-follow `ELOOP` IO, and unsupported-semantics cases returned `Unsupported`/`ErrUnsupported` at the intended stages with no fallback. Earlier Bool-only exporter and standalone/INTERNAL evidence retain their separate scopes; no `GenerateManifest`, `GOTT_MICROPI_DIR`, microPi, Lake, or synthetic-proof fallback is permitted. |
| A2 | Test complete production axiom auditing. | X1 (production integration); P1 for the production proof closure | Lean proof-runner test implementer | **Complete — named-entrypoint A2 slice only; fresh post-change sub211 static APPROVE; sub210 independent focused PASS (11.240s)** | See the completed A2 evidence below: fresh post-change sub211 static `APPROVE` and sub210's exact focused command passed in 11.240s with all 4 top-level tests and 30 subtests, including public invalid audits and the empty-map regression. Valid empty/allowed reports in internal mechanics and genuine P1 remain distinct; fake public reports are rejection-only. The prior artifact-local/INTERNAL/P1 closure observations are unchanged. Only `propext`, `Classical.choice`, and `Quot.sound` may be allowed if present; everything else, including `sorryAx`, must be rejected, and all accepted uses remain recorded in the TCB. |
| R1 | Run focused and full normal/race/vet/gofmt/diff regression checks without changing TT scopes. | P1, T1, F1, A2 | GoTT quality-gate implementer | **Complete — named-entrypoint slice only; sub219 sequential ALL PASS** | `sub219` ran sequentially and edited no files: `go test ./... -count=1` PASS with 23 packages ok (`internal/leanbridge` **38.620s**, `internal/integration` **35.561s**, `internal/ssaextract` **102.837s**); `go test -race ./... -count=1` PASS with all 23 packages ok, background `bg105` exit 0 after harness timeout (`internal/integration` **195.024s**, `internal/leanbridge` **156.921s**, `internal/ssaextract` **183.588s**); `go vet ./...` PASS with no output; `test -z "$(gofmt -l .)"` PASS with no output; and `git diff --check` PASS with no output. Existing TT claims remain separately scoped; this is not overall completion or a `team_victory_audit`. |
| C1 | Independently challenge the approved scope, source fidelity, proof non-vacuity, tamper tests, failure behavior, axiom audit, and regressions. | R1 | Independent challenger | **Complete — named-entrypoint slice only; sub221 final static APPROVE** | `sub221` gave final static `APPROVE`, scoped only to `examples/micropi/restartcap.RestartCapReached` and the GoTT implementation/spec/backend/TCB. The review covered source fidelity/hash anchors, no fallback, the non-vacuous bounded proof, and T1/F1/A2 plus R1 evidence. It was a static review, not a test run, and made no whole-application or compiler claim; B1/E1 reviews remain distinct. |
| V1 | Independently verify the accepted evidence and exact claim/TCB boundaries after C1. | C1 | Independent verifier | **Complete — named-entrypoint slice only; sub220 final scoped PASS** | `sub220` ran exactly `go test -tags leanbridge ./internal/leanbridge -run '^TestVerifySpecRealRestartCapReached$' -count=1 -v` once, PASS in **2.209s**. Public `VerifySpec` returned exactly `LeanImplementationLevel` with nil error for `GOTT-RESTART-CAP-REACHED-001`; the signed Int64 `arg0 >= 3` Bool lowering, logged hashes/full TCB, and pinned Lean **4.37.0** were checked. The theorem reported only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`. This is slice-local review, not a `team_victory_audit` or overall completion claim. |

## X1 internal pinned-runner evidence — independent review complete

**sub193** gave final static `APPROVE` (static review only). **sub192**
independently executed the default focused runner tests with PASS and the real
tagged `RunnerReal` test with PASS in two runs; the Linux build-tag fix was
verified. The focused selections are:

- `go test ./internal/leanbridge -run 'TestRestartCap.*Runner' -count=1`
- `go test -tags leanbridge ./internal/leanbridge -run 'TestRestartCap.*RunnerReal' -count=1 -v`

Earlier **sub191**/background **bg104** reports are historical, not the
independent approval. The real Lean-tagged run exercised actual extracted
`RestartCapReached` -> B1 -> E1 -> internal pinned Lean backend and compiled
`Implementation` + `Specification` before auditing the closure with
`leanprover/lean4:v4.37.0`. `Implementation` and `Specification` depended on no
axioms; the theorem reported exactly `[propext, Classical.choice, Quot.sound]`,
with no `sorryAx`. `internal/leanbridge/entrypoint_manifest.go` records the runner
TCB string
`github.com/DustinEwan/GoTT/internal/leanbridge.runPinnedLean (pinnedLeanRunner; import-only #print axioms audit)`.

This is **internal runner/backend integration only**, separate from S1
artifact-local evidence, the earlier X1 artifact-local exporter evidence, and
B1/E1 standalone mechanics. It does not by itself establish public production
`VerifySpec` or substitute for the separately completed T1/F1/A2 named-entrypoint
evidence or the final R1/C1/V1 slice-local records below.

## P1 public named-entrypoint production evidence

**sub197** gave final static `APPROVE`, and **sub196** separately executed the
real public test with PASS. The exact command
`go test -tags leanbridge ./internal/leanbridge -run 'TestVerifySpecRealRestartCapReached' -count=1 -v`
passed in **2.33s**. A subsequent independent root run of the same real focused
test passed in **1.882s**. The real public call
`VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)`
returned exactly `LeanImplementationLevel` (string `Lean implementation-level`)
with **nil error**. The specification ID is `GOTT-RESTART-CAP-REACHED-001`.

An independent default-package run, `go test ./internal/leanbridge -count=1`,
passed in **25.014s** **before the test-only log additions**. **sub195** also ran
the real test after those log additions; no post-edit default-package rerun is
claimed. The supported subset is signed Int64 `arg0 >= 3` returning Bool with
body `if arg0 >= (3 : Int) then true else false`, and both explicit Int64 bounds:
`-9223372036854775808 <= arg0` and `arg0 <= 9223372036854775807`. The domain is
Go `int`, Lean `Int`, width 64 signed, with min/max
`-9223372036854775808`/`9223372036854775807`.

Logged SHA-256 values are: canonical IR
`626332d9d071431fa7091f4d21c1b9d72f7af258e90c052124696e3cd1d30390`; specification
`0eea2bf24fbd8c6bb30dbb313ead61fc85a1f3fa337a5676d5735627279b579d`; source
`66d6d880c7a24615918531faab19a1266feb378716808d9dd2e98843dd445085`; implementation
`ab49b0d5de75b3a548eaf87be18551930f983f5abafe1076caf8a7260f9b6740`; manifest
`1b760142d117787f4d91a56729fd8da46c1ae4f7b4150a68a16480239cd709a8`; combined
source `66acfb8f5a91345b3438f624fb5e129bc03cb404e3efda2addfb41772180e510`; observed
Lean executable `674e7425922f6c337df38afb90d0ea81903e99edd1eb57a13520dafa6b82b7ca`.
The executable hash is machine-specific evidence, not a universal pinned binary
hash. The toolchain is `leanprover/lean4:v4.37.0`. The full logged manifest TCB
names `ResolveFunction`, `ExtractFunction`, `ExportSigned64Geq`,
`newRestartCapManifestSession`, signed Lean `Int` with explicit bounds, and
`runPinnedLean` with an import-only `#print axioms` audit.

The closure audit reports Implementation with no axioms, Specification with no
axioms, and the theorem exactly `[propext, Classical.choice, Quot.sound]`, with no
`sorryAx`. Earlier synthetic orchestration tests established fail-closed handling
of public weak/invalid results and cleanup failures; they remain mechanics-only
evidence and do not turn fake public reports into positive proofs. The completed
T1/F1/A2 slices and post-A2 genuine public confirmation are recorded below;
the final R1/C1/V1 slice-local records are recorded separately below. No
whole-application/GoTT-compiler verification, overall completion, or
`team_victory_audit` is claimed; no commit or push is authorized or claimed,
and microPi remains unchanged.

## T1/F1/A2 completed named-entrypoint slice evidence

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
do not expand the earlier S1/X1 artifact-local or B1/E1 standalone statuses;
final R1/C1/V1 completion is separately slice-local and recorded above.

## Final R1/C1/V1 named-entrypoint slice-local evidence

The R1, C1, and V1 rows above are complete **only** for
`examples/micropi/restartcap.RestartCapReached` and its GoTT
implementation/spec/backend/TCB. R1 (`sub219`) sequentially passed the full
normal/race/vet/gofmt/diff matrix without editing files; C1 (`sub221`) gave a
final static `APPROVE` for source fidelity/hash anchors, no fallback,
non-vacuous bounded proof, and T1/F1/A2 plus R1 evidence; V1 (`sub220`) gave a
final scoped `PASS` from exactly one focused public test run in **2.209s**.
V1 confirmed `LeanImplementationLevel` with nil error for
`GOTT-RESTART-CAP-REACHED-001`, the signed Int64 `arg0 >= 3` Bool lowering,
logged hashes/full TCB, pinned Lean **4.37.0**, and only `propext`,
`Classical.choice`, and `Quot.sound` with no `sorryAx`.

These are slice-local records, **not** whole-application/compiler verification,
overall completion, a `team_victory_audit`, a commit, or a push. All prior
X1/P1/T1/F1/A2 evidence and distinctions remain unchanged.

## A1 architecture approval record — sub168

Independent reviewer **sub168** has given the A1 architecture a constrained
`APPROVE`, subject to the following mandatory constraints. D0 is separately and
independently approved by verifier **sub169** (`VERDICT: PASS`). A1 approves
architecture only; it is not by itself production implementation, a production
Lean proof, or overall completion. The separately scoped public P1 result is
recorded below, along with the completed T1/F1/A2 named-entrypoint evidence;
final R1/C1/V1 slice-local records are complete above. The A1-approved repository
artifacts `internal/leanbridge/leanexport/export.go`,
`internal/leanbridge/leanexport/export_test.go`, and
`internal/leanbridge/gottspec/restartcap.lean` remain retained. S1 retains only
artifact-local PARTIAL evidence; X1 retains its prior artifact-local PARTIAL
evidence plus the separately approved internal runner evidence recorded above.
The public P1 result is distinct from both. No external or quarantine copy is required by
the design.

- **Binding and domain:** use a fixed reviewed binding and `ResolveFunction`;
  check `strconv.IntSize == 64` before resolution and export and fail closed
  otherwise. Accept exactly one signed `int64` parameter with range
  `[-9223372036854775808, 9223372036854775807]` and constant `3` as Lean `Int`.
- **Exporter:** a separate exporter accepts only one block, `(int)->bool`, one
  parameter, one `Int` constant `== 3`, one `OpGeq(bool)` with operands parameter
  then constant, and one final `Return`; it rejects every other block, value,
  instruction, successor, phi, or operation. It emits `arg0 : Int` and signed
  `arg0 >= (3:Int)`.
- **Independent spec/proof:** the GoTT-owned spec returns `false` for
  `restarts < 3` and `true` otherwise. The equivalence theorem includes both
  Int64 bounds and proves by `by_cases` on `restarts < 3`. No `True`, self-rooted,
  weak-result, or out-of-domain claim is permitted.
- **Evidence and TCB:** deterministic source/canonical-IR/spec hashes belong in
  ephemeral JSON; exact bytes are verified. Hashes must be anchored to the
  reviewed binding or an immutable manifest before generation to prevent
  pre-generation laundering. The TCB explicitly names the resolver, extractor,
  exporter, manifest generator, and runner. No `GenerateManifest` or
  `GOTT_MICROPI_DIR` fallback is allowed.
- **Runner and result:** reuse pinned Lean **4.37.0** without Lake or microPi.
  Compile implementation/spec/proof, then use the runner-generated import-only
  `#print axioms` audit for the relevant closure. Missing tools, IO, or backend
  failures are `Unsupported`; only `LeanImplementationLevel` is success.
- **T1/F1/A2 evidence:** the P1 positive proof and the completed
  source/spec/implementation tamper, missing-tool/IO/backend/unsupported-
  semantics, axiom-audit, wrong-width/shape, missing-bound, and weak-result
  evidence are recorded above for this named entrypoint only. Reject `sorryAx`
  and every unexpected axiom. This documentation edit runs no new
  implementation or tests. B1/E1 static reviews and separate verifier
  executions are recorded in their rows; X1, P1, and T1/F1/A2 static and
  executed results are separately recorded above. R1's sequential regressions
  and the final C1/V1 slice-local reviews are recorded above.

## Dependency and evidence rules

- D0 is complete only for documentation; sub169 approved the original update,
  and sub180 is the separate final B1/E1 documentation gate. A1 is constrained
  architecture approval by sub168, subject to every constraint in the approval
  record. B1/E1 are complete only for standalone binding/manifest mechanics;
  S1 retains artifact-local PARTIAL evidence. X1's internal pinned runner has
  final static `APPROVE` from sub193 and executed PASS evidence from sub192
  (including two real tagged `RunnerReal` runs and the Linux build-tag fix).
  P1 has a scoped public `LeanImplementationLevel` result with final static
  `APPROVE` from sub197 and executed PASS from sub196. T1/F1/A2 are complete
  for this named entrypoint only as recorded above; R1's sequential
  normal/race/vet/gofmt/diff regressions and final C1/V1 slice-local reviews
  are complete above.
  `Unsupported` remains the fail-closed result for unsupported inputs and
  failures; it does not erase the separately scoped P1 success.
- B1 owns only isolation/binding of the existing example; S1 owns
  specification/signed-domain content; E1 owns harness/extraction/manifests,
  width/constant checks, and the small fixed spec binding; X1 owns the narrow
  int extension and, for production, source-fidelity/runner integration; P1 owns
  the production positive proof; T1, F1, and A2 own their respective production
  negative/audit evidence. Artifact-local S1/X1 artifact reviews do not
  substitute for B1/E1 or expand the separately reviewed T1/F1/A2
  named-entrypoint completion; final R1/C1/V1 slice-local records are complete
  above. B1/E1 completion
  is limited to standalone binding/manifest
  mechanics; neither that completion nor X1's internal runner evidence by itself
  establishes the separate public P1 result, which is recorded independently.
  Do not duplicate or merge these ownership boundaries. The fixed spec binding is reviewed implementation
  metadata, not a caller-supplied proof or general/microPi registry.
- Synthetic mechanics may test runner behavior only when explicitly labeled, but
  cannot satisfy P1 or any production entrypoint claim. A missing required tool,
  artifact, IO operation, or backend fails the selected check; it is never a skip
  or a waiver.
- Existing TT documentation and claims are outside this board's scope and remain
  unchanged. Normal/race/vet/gofmt runs are regression checks, not Lean proofs.
