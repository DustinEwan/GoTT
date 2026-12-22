# Lean entrypoint verification plan

> **Objective and mandatory scope:** verify Lean properties of specific,
> implemented Go example entrypoints — not entire applications and not the GoTT
> compiler. Each test names one supported Go function and one authoritative
> specification, extracts that function's source/SSA, and checks that
> implementation. Claims are limited to the named entrypoint, supported subset,
> and TCB. This work is mandatory and must not be abandoned or weakened.
>
> **Current status:** D0's original documentation update is complete and was
> independently approved by verifier **sub169** (`VERDICT: PASS`); the final
> B1/E1 documentation gate is **sub180**, and both are distinct from independent
> reviewer **sub168**'s constrained **A1 architecture** `APPROVE`. B1/E1 are
> complete **only for standalone binding/manifest mechanics**. S1 retains its
> artifact-local **PARTIAL** specification/proof evidence. X1's internal
> pinned-runner/backend integration has final static `APPROVE` from **sub193**;
> **sub192** independently executed the default focused runner tests with PASS
> and the real tagged `RunnerReal` test with PASS in two runs, and verified the
> Linux build-tag fix. P1 has final static `APPROVE` from **sub197** and executed
> PASS from **sub196**. The real public `VerifySpec` call for
> `RestartCapReached`/`GOTT-RESTART-CAP-REACHED-001` returned exactly
> `LeanImplementationLevel` (`Lean implementation-level`) with nil error. This
> is a scoped named-entrypoint production result only. The authorized T1/F1/A2
> slices are now **complete for this named entrypoint**, with static reviews and
> independent focused test runs distinguished below. **R1**, **C1**, and
> **V1** are also **complete for this named entrypoint only**: `sub219`'s
> sequential regression matrix passed, `sub221` gave a slice-local static
> `APPROVE`, and `sub220` gave a slice-local scoped `PASS`; see item 8. These
> records are not whole-application/GoTT-compiler verification, overall
> completion, or a `team_victory_audit`; no commit or push is authorized or
> claimed, and microPi remains unchanged. This documentation edit runs no new
> implementation or Go/Lean tests; prior static reviews and executed focused Go
> tests remain distinct.
>
> **microPi is reference material only:** do not modify it, require upstream
> commits/metadata, or make the old microPi-backed production path a prerequisite.
> Its metadata gaps affect only that old path. No microPi implementation or
> specification is imported or used as evidence in the new path.

Canonical architecture: [Lean bridge](lean-bridge.md). Package status:
[`internal/leanbridge/README.md`](../../internal/leanbridge/README.md). Shared
tracking: [verification board](verification-board.md).

## 1. Standalone proof contract

For each isolated scenario, use **one new, sole GoTT-owned Lean specification and
one explicit semantic domain**, with **no TT counterpart** and no parallel microPi
specification for the same property. Existing TT proofs remain separate and are
neither inputs to nor substitutes for this Lean path.

A verification test must provide, at the test site:

1. one Go function value and one GoTT-owned specification reference;
2. unique function resolution and source/`go/types`/SSA extraction;
3. an explicitly reviewed Go-to-Lean semantic domain (no guessed `int` mapping);
4. a deterministic manifest generated into a temporary directory and cleaned up;
5. exact-source reconstruction, or an explicitly approved hash-pinned
   trusted-generator TCB; and
6. a genuine proof checked by pinned Lean, plus a complete `#print axioms` audit.

There is no general caller-extensible entrypoint registry. A small reviewed
implementation binding may fix one specific function/spec pair and its sole
GoTT-owned domain, but the test still names both sides. That binding is not a
microPi registry and cannot supply a caller proof or expected outcome; mismatched
pairs fail closed.

The TCB must identify the Go/SSA tools, exporter/binding, formal semantics, pinned
Lean, runner, and trusted generator when applicable. Hashes and generated files
alone do not establish source fidelity; no claim is an unconditional proof about
compiled machine code.

Synthetic `True` proofs, self-rooted proofs, and self-referential expected results
are not genuine evidence and are not acceptable production verification. Missing
Lean/tools fail the selected check rather than skipping it; unsupported or missing
evidence fails closed as `Unsupported`.

## 2. A1-approved first architecture slice

**A1 architecture approved by independent reviewer `sub168`: the existing genuine
GoTT example `examples/micropi/restartcap.RestartCapReached(restarts int) bool`,
with `maxTeamworkRestarts=3`.** The approved exact source/SSA scope is that
existing function and constant, with no TT counterpart and no invented fixture.
The new path requires a **new sole GoTT-owned Lean specification and explicit
semantic domain**, with no parallel microPi specification. A1 approval does not
create these artifacts or establish production verification. The retained
artifacts listed below have the artifact-local scopes recorded in section 3;
X1's separate INTERNAL runner evidence is scoped explicitly there as well.

The following constraints are mandatory:

1. **Width and fixed binding.** Verify `strconv.IntSize == 64` before
   `ResolveFunction`/resolution and before export; any other result fails closed
   as `Unsupported`. A fixed reviewed binding identifies exactly this
   function/spec/domain pair, and resolution must use `ResolveFunction`. The
   function has exactly one Go `int` parameter, mapped explicitly to a signed
   `int64` with exact range
   `[-9223372036854775808, 9223372036854775807]`. The only constant is `3`,
   represented as a Lean `Int`. No implicit `Nat`/`Int` conversion or overflow
   reinterpretation is allowed, and negative, boundary, and above-cap values
   retain their signed meanings.

2. **Narrow exporter whitelist.** A separate exporter accepts **only** one block,
   an `(int)->bool` function, one parameter, one `Int` constant equal to `3`, one
   `OpGeq(bool)` whose operands are the parameter then the constant, and one
   final `Return`. It rejects any other blocks, values, instructions, successors,
   phi nodes, or operations. It emits `arg0 : Int` and the signed comparison
   `arg0 >= (3:Int)`. The signed exporter uses the approved Bool-valued body
   `if arg0 >= (3 : Int) then true else false` and conservatively requires each
   dot-separated declaration component to start with an ASCII uppercase letter.
   The original Bool-only exporter still cannot accept `RestartCapReached` and
   must fail closed as `Unsupported`; no Boolean coercion or semantic
   substitution is permitted. `ExportSigned64Geq` and its tests provide retained
   artifact-local mechanics only. X1's separate internal pinned-runner evidence
   is independently reviewed as recorded under X1 below; it is runner/backend
   integration, not by itself the public production proof. The public P1 result
   is recorded separately in item 6.

3. **Independent property and proof shape.** The GoTT-owned specification returns
   `false` when `restarts < 3` and `true` otherwise. The equivalence theorem
   relates that independent result to the extracted implementation and includes
   **both** Int64 bounds,
   `-9223372036854775808 <= restarts` and
   `restarts <= 9223372036854775807`, as hypotheses. Its proof must use
   `by_cases` on `restarts < 3`. No `True`, self-rooted, self-referential, or
   out-of-domain statement or claim is acceptable.

4. **Ephemeral evidence and TCB.** Generate deterministic JSON ephemerally with
   hashes of the exact source bytes, canonical-IR bytes, and specification bytes,
   and verify the exact bytes. Expected hashes must be anchored to the fixed
   reviewed binding or an immutable reviewed manifest before generation, so
   generation cannot launder pre-generation tampering. The TCB explicitly names
   the resolver, extractor, exporter, manifest generator, and runner. Neither
   `GenerateManifest` nor a `GOTT_MICROPI_DIR` fallback is permitted.

5. **Pinned runner and result.** Reuse the pinned **Lean 4.37.0** runner without
   Lake or microPi. Compile the implementation, specification, and proof first;
   then generate an import-only audit through the runner that imports the
   compiled artifacts and emits `#print axioms` for the relevant proof closure.
   Missing tools, IO failures, and backend failures are `Unsupported`. Only
   `LeanImplementationLevel` is a successful implementation-level result.

No microPi implementation or specification is imported or used as evidence.
microPi remains reference material only; no upstream commit, metadata, Lake, or
runtime path is required. E1 has now confirmed the standalone constant/function binding, target width, and
deterministic manifest mechanics. The scoped public P1 result is recorded in
item 6, and the completed T1/F1/A2 named-entrypoint evidence in item 7; final
R1/C1/V1 slice-local records are complete in item 8. This A1 approval is not proof or completion. The separate X1
internal runner evidence below is independently reviewed runner/backend
integration and does not by itself establish the public production result.

## 3. Ordered implementation slices

Task IDs below are the authoritative rows in the [verification
board](verification-board.md).

1. **D0 — documentation correction (complete, documentation only).** The
   standalone, entrypoint-specific scope and fail-closed behavior for unsupported
   inputs are preserved; the separately scoped public P1 result is recorded below. Verifier **sub169** separately returned `VERDICT: PASS` for the
   original D0 update; the later final B1/E1 documentation gate is **sub180**.
   Both are distinct from sub168's A1 approval, and sub169's approval does not
   approve later status changes. Acceptance requires `git diff --check`.
2. **A1 — constrained architecture `APPROVE` by sub168.** Every mandatory
   constraint in section 2 remains binding. The current A1-approved repository
   artifacts are retained: `internal/leanbridge/leanexport/export.go`,
   `internal/leanbridge/leanexport/export_test.go`, and
   `internal/leanbridge/gottspec/restartcap.lean`. A canceled quarantine worker
   only created matching external copies and did not remove or revert these
   repository artifacts; no external or quarantine copy is needed by the design.
3. **B1/E1 — standalone binding/manifest mechanics complete only.**
   - **B1:** `internal/leanbridge/entrypoint_binding.go` and
     `entrypoint_binding_test.go` exist. Static challenger **sub184** gave final
     `APPROVE` but ran no tests. Verifier **sub183** separately ran
     `go test ./internal/leanbridge -run 'TestRestartCap.*Binding' -count=1`
     with PASS, plus focused verbose confirmation; gofmt was clean.
   - **E1:** `internal/leanbridge/entrypoint_manifest.go` and
     `entrypoint_manifest_test.go` exist. Static challenger **sub187** gave
     `APPROVE` but ran no tests. Verifier **sub186** separately ran
     `go test ./internal/leanbridge -run 'TestRestartCap.*Manifest' -count=1`
     with PASS, plus verbose confirmation; gofmt was clean. The reviewed
     implementation SHA-256 is
     `ab49b0d5de75b3a548eaf87be18551930f983f5abafe1076caf8a7260f9b6740`, and
     the canonical IR SHA-256 is
     `626332d9d071431fa7091f4d21c1b9d72f7af258e90c052124696e3cd1d30390`.
     Deterministic generation/read-back/tamper/width/shape/IO/cleanup tests
     passed.
   These results cover standalone binding and manifest mechanics only. They do
   not by themselves establish the separate public production result or final
   source-fidelity integration. P1's public result is recorded independently in
   item 6, and the completed T1/F1/A2 named-entrypoint evidence in item 7; X1's
   internal runner evidence below does not expand these standalone boundaries.
4. **S1 — artifact-local PARTIAL.** The retained
   `internal/leanbridge/gottspec/restartcap.lean` specification/proof artifact has
   **sub176 semantic `APPROVE`**. **sub175** recorded a positive compile with
   pinned **Lean 4.37.0** and expected compile `FAIL` results for the `ge4` and
   constant-`true` tamper cases. This is artifact-local proof evidence only; S1's
   artifact alone does not establish production extracted-Go/SSA-to-Lean
   verification. The separate X1 internal run below exercises actual extraction
   as runner/backend integration; the public P1 result is separately recorded in
   item 6.
5. **X1 — internal pinned-runner/backend integration independently reviewed; not a public proof by itself.** The exporter uses the approved Bool-valued comparison body and conservative uppercase declaration grammar. **sub173** gave final `APPROVE`; **sub172** repeatedly ran `go test ./internal/leanbridge/leanexport -count=1` with PASS and gofmt clean. **sub193** gave final static `APPROVE` for the internal pinned runner. **sub192** independently executed the default focused runner tests with PASS and the real tagged `RunnerReal` test with PASS in two runs; the Linux build-tag fix was verified. The focused selections are `go test ./internal/leanbridge -run 'TestRestartCap.*Runner' -count=1` and `go test -tags leanbridge ./internal/leanbridge -run 'TestRestartCap.*RunnerReal' -count=1 -v`; earlier **sub191**/background **bg104** reports are historical rather than independent approval.
   The real Lean-tagged run exercised actual extracted `RestartCapReached` -> B1 -> E1 -> internal pinned Lean backend and compiled `Implementation` + `Specification` before auditing the closure with `leanprover/lean4:v4.37.0`. `Implementation` and `Specification` depended on no axioms; the theorem reported exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`. `internal/leanbridge/entrypoint_manifest.go` records the runner TCB string `github.com/DustinEwan/GoTT/internal/leanbridge.runPinnedLean (pinnedLeanRunner; import-only #print axioms audit)`. This is internal runner/backend integration, distinct from S1 artifact-local evidence, the earlier X1 artifact-local exporter evidence, and B1/E1 standalone mechanics. It does not by itself establish public production `VerifySpec` or substitute for
   the separately completed T1/F1/A2 named-entrypoint evidence; the final
   R1/C1/V1 slice-local records are separately recorded in item 8.
6. **P1 — scoped named-entrypoint production result recorded; T1/F1/A2 are separately complete for this named entrypoint.** **sub197** gave final static `APPROVE`, and **sub196** separately executed the real public test with PASS. The exact command `go test -tags leanbridge ./internal/leanbridge -run 'TestVerifySpecRealRestartCapReached' -count=1 -v` passed in **2.33s**. A subsequent independent root run of the same real focused test passed in **1.882s**. The real public call `VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)` returned exactly `LeanImplementationLevel` (string `Lean implementation-level`) with **nil error**. The specification ID is `GOTT-RESTART-CAP-REACHED-001`.
   An independent default-package run, `go test ./internal/leanbridge -count=1`, passed in **25.014s** **before the test-only log additions**. **sub195** also ran the real test after those log additions; no post-edit default-package rerun is claimed. The supported subset is signed Int64 `arg0 >= 3` returning Bool, with body `if arg0 >= (3 : Int) then true else false`, and both explicit Int64 bounds: `-9223372036854775808 <= arg0` and `arg0 <= 9223372036854775807`.
   Logged SHA-256 values are: canonical IR `626332d9d071431fa7091f4d21c1b9d72f7af258e90c052124696e3cd1d30390`; specification `0eea2bf24fbd8c6bb30dbb313ead61fc85a1f3fa337a5676d5735627279b579d`; source `66d6d880c7a24615918531faab19a1266feb378716808d9dd2e98843dd445085`; implementation `ab49b0d5de75b3a548eaf87be18551930f983f5abafe1076caf8a7260f9b6740`; manifest `1b760142d117787f4d91a56729fd8da46c1ae4f7b4150a68a16480239cd709a8`; combined source `66acfb8f5a91345b3438f624fb5e129bc03cb404e3efda2addfb41772180e510`; observed Lean executable `674e7425922f6c337df38afb90d0ea81903e99edd1eb57a13520dafa6b82b7ca` (machine-specific evidence, not a universal pinned binary hash).
   The toolchain is `leanprover/lean4:v4.37.0`; the domain is Go `int`, Lean `Int`, width 64 signed, with min/max `-9223372036854775808`/`9223372036854775807`. The full logged manifest TCB names `ResolveFunction`, `ExtractFunction`, `ExportSigned64Geq`, `newRestartCapManifestSession`, signed Lean `Int` with explicit bounds, and `runPinnedLean` with an import-only `#print axioms` audit. The closure audit reports Implementation with no axioms, Specification with no axioms, and the theorem exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`.
   Earlier synthetic orchestration tests established fail-closed handling of public weak/invalid results and cleanup failures. They remain mechanics-only evidence and do not turn fake public reports into positive proofs; the separately reviewed T1/F1/A2 results are recorded in item 7. Final R1/C1/V1 slice-local records are recorded in item 8.
7. **T1/F1/A2 — complete for this named-entrypoint slice only.**
   - **T1:** **sub215** gave final static `APPROVE` but ran no tests. **sub214** independently ran `go test ./internal/leanbridge -run 'TestRestartCapT1|TestVerifySpecSyntheticFixedIDDispatchAndResultGate' -count=1 -v` with PASS in **10.361s**. Public `VerifySpec` rejected wrong-function, embedded-spec, source, implementation, specification, expected-result, and proof-artifact tampering, plus width/out-of-domain tampering, with **zero sentinel run calls**. Internal cases covered identity, missing bounds, synthetic `True`, self-rooted proofs, unbounded claims, hash laundering, and wrong shape. The public weak/invalid result gate rejected every result except `LeanImplementationLevel`.
   - **F1:** **sub205** gave final static `APPROVE` but ran no tests. **sub206** independently ran `go test ./internal/leanbridge -run 'TestRestartCapF1' -count=1 -v` with PASS in **0.709s**. Public missing-Lean, wrong-version-probe, no-follow `ELOOP` IO, and unsupported-semantics cases returned `Unsupported`/`ErrUnsupported` at the intended stages with no fallback.
   - **A2:** **sub203** approved initial fixes only. **sub207** then changed the production runner map guard from `len > 0` to non-nil and made test expectations literal, so a present empty non-nil map cannot bypass stdout comparison. **sub211** gave a **fresh post-change static `APPROVE`** (not a test run), and **sub210** independently ran `go test ./internal/leanbridge -run 'TestRestartCapA2' -count=1 -v` with PASS in **11.240s**: all **4 top-level tests and 30 subtests**, including public invalid audits and the empty-map regression. Valid empty/allowed reports in internal mechanics and the genuine P1 proof remain distinct; fake public reports are rejection-only.
   - **Post-A2 genuine public Lean check:** **sub216** ran `go test -tags leanbridge ./internal/leanbridge -run '^TestVerifySpecRealRestartCapReached$' -count=1 -v` with PASS in **5.272s**. Public `VerifySpec` still returned `LeanImplementationLevel` with nil error; the theorem reported only `propext`, `Classical.choice`, and `Quot.sound`, with no `sorryAx`.

   These results are complete only for the authorized named-entrypoint slice. They do not expand the earlier S1/X1 artifact-local or B1/E1 standalone statuses; final R1/C1/V1 completion is separately slice-local and recorded in item 8.
8. **R1/C1/V1 — complete for this named-entrypoint slice only.**
   - **R1 (`sub219`; sequential; no files edited):** `go test ./... -count=1`
     PASS, with 23 packages ok (`internal/leanbridge` **38.620s**,
     `internal/integration` **35.561s**, `internal/ssaextract` **102.837s**);
     `go test -race ./... -count=1` PASS, with all 23 packages ok, background
     `bg105` exit 0 after harness timeout (`internal/integration` **195.024s**,
     `internal/leanbridge` **156.921s**, `internal/ssaextract` **183.588s**);
     `go vet ./...` PASS with no output; `test -z "$(gofmt -l .)"` PASS with no
     output; and `git diff --check` PASS with no output.
   - **C1 — final static `APPROVE` (`sub221`), scoped only to
     `examples/micropi/restartcap.RestartCapReached` and the GoTT
     implementation/spec/backend/TCB:** source fidelity/hash anchors, no
     fallback, the non-vacuous bounded proof, and T1/F1/A2 plus R1 evidence
     were approved. C1 made no whole-application or compiler claim and was a
     static review, not a test run.
   - **V1 — final scoped `PASS` (`sub220`):** ran exactly
     `go test -tags leanbridge ./internal/leanbridge -run '^TestVerifySpecRealRestartCapReached$' -count=1 -v`
     once, PASS in **2.209s**. Public `VerifySpec` returned exactly
     `LeanImplementationLevel` with nil error for
     `GOTT-RESTART-CAP-REACHED-001`; the signed Int64 `arg0 >= 3` Bool lowering,
     logged hashes/full TCB (item 6), and pinned Lean **4.37.0** were checked.
     The theorem reported only `propext`, `Classical.choice`, and `Quot.sound`,
     with no `sorryAx`.

   These records are complete only for the authorized named entrypoint and its
   stated subset/TCB. They are not whole-application or GoTT-compiler
   verification, overall completion, a `team_victory_audit`, commit, or push.
   All earlier S1/X1 artifact-local, B1/E1 standalone, P1, and T1/F1/A2 evidence
   and distinctions remain unchanged.

## 4. Acceptance evidence per implementation slice

**B1/E1 acceptance is limited to the standalone binding/manifest mechanics
recorded above and in the board.** P1's recorded public evidence is listed in
item 6, and the completed T1/F1/A2 named-entrypoint evidence in item 7. The
retained acceptance criteria and final regression requirements are:

- exact function, specification ID, source/canonical-IR/spec hashes, supported
  subset, and explicit resolver/extractor/exporter/manifest/runner TCB;
- deterministic ephemeral JSON generation, exact-byte verification, hash anchors
  to the reviewed binding or immutable manifest, and cleanup evidence;
- actual `strconv.IntSize == 64` confirmation before resolution/export and signed
  `int64`/`>=` boundary evidence, including negative values, 2, 3, and above-cap
  values;
- a real pinned-Lean 4.37.0 positive proof with both Int64 bounds, a `by_cases`
  proof on `restarts < 3`, and a complete relevant-closure axiom report for P1;
- explicit rejection evidence for source/spec/implementation tampering (T1), the
  current Bool-only exporter before X1, missing tools/IO/backend failures (F1),
  wrong width or unsupported shape, missing bounds, weak results, and missing,
  malformed, `sorryAx`, or unexpected axioms (A2);
- actual command output and status for the completed focused T1/F1/A2 tests, recorded in item 7; R1's completed regression matrix (recorded in item 8) is:

  ```sh
  go test ./... -count=1
  go test -race ./... -count=1
  go vet ./...
  test -z "$(gofmt -l .)"
  git diff --check
  ```

- final independent challenger and verifier findings for C1 and V1 are recorded
  in item 8 as `sub221`'s slice-local static `APPROVE` and `sub220`'s scoped
  `PASS`, respectively.

This documentation update runs no new implementation or Go/Lean tests. It
records prior static reviews separately from executed tests: sub184 and sub187
ran no tests, while sub183 and sub186 ran only the focused Go test commands
recorded above. The earlier S1/X1 artifact-local checks are likewise separate.
For X1, **sub193** gave final static `APPROVE`, while **sub192** executed the
default focused runner tests and the real tagged `RunnerReal` test (two passes)
and verified the Linux build-tag fix. For P1, **sub197** gave final static
`APPROVE`, **sub196** executed PASS, and the exact real command/default-package
timings and the `sub195` post-log-addition real-test run are recorded in item 6;
no post-edit default-package rerun is claimed. For T1/F1/A2, item 7 separately
records static approvals **sub215**, **sub205**, and fresh post-change **sub211**,
independent focused executions **sub214**, **sub206**, and **sub210**, sub203's
initial-only A2 review, sub207's production/test changes, and sub216's post-A2
genuine public Lean run. Valid internal empty/allowed mechanics, earlier
synthetic orchestration, and fake public rejection reports are not substitutes
for genuine P1. R1's completed sequential matrix, including its own `git diff --check`, is
recorded in item 8; C1 and V1 are separately recorded there as `sub221`'s
static `APPROVE` and `sub220`'s scoped `PASS`. This documentation edit itself
runs no new implementation or Go/Lean tests.

No row, review, test run, or collection of rows may be called **overall
completion**. Do not run or report a **team_victory_audit** as a completion
claim. **No commit or push without explicit approval.**
