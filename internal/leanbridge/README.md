# `internal/leanbridge`

## Corrected purpose and current status

The intended standalone bridge verifies **one supported Go example function
entrypoint at a time** against one authoritative Lean specification. It does not
verify whole applications or the GoTT compiler. Claims are entrypoint-specific
and limited to the supported subset and stated TCB.

**D0's original documentation update is complete and was independently approved
by verifier `sub169` (`VERDICT: PASS`); the final B1/E1 documentation gate is
`sub180`, and both are distinct from independent reviewer `sub168`'s
constrained A1 architecture approval. A1 is architecture approval only, not an
implementation, production proof, production test run, or overall completion.
B1/E1 are complete only for standalone binding/manifest mechanics, and S1/X1
retain their artifact-local PARTIAL evidence. X1's internal pinned-runner/backend
integration has final static `APPROVE` from `sub193`; `sub192` independently
executed the default focused runner tests with PASS and the real tagged
`RunnerReal` test with PASS in two runs, and verified the Linux build-tag fix.
P1 has final static `APPROVE` from `sub197` and executed PASS from `sub196`.
The real public `VerifySpec(t, restartcap.RestartCapReached,
GOTTRestartCapReachedSpecID)` call returned exactly `LeanImplementationLevel`
(`Lean implementation-level`) with nil error for `GOTT-RESTART-CAP-REACHED-001`.
This is a scoped named-entrypoint production result only. The authorized T1/F1/A2
slices are now **complete for this named entrypoint**, with static reviews and
independent focused test runs distinguished below. **R1**, **C1**, and **V1** are also **complete for this named entrypoint only**:
`sub219`'s sequential regression matrix passed, `sub221` gave a slice-local
static `APPROVE`, and `sub220` gave a slice-local scoped `PASS`; see the evidence
below. These records are not whole-application/GoTT-compiler verification, overall
completion, or a `team_victory_audit`; no commit or push is authorized or claimed,
and microPi remains unchanged. This README edit records no new implementation or test execution; prior
static reviews and executed focused Go tests remain distinct.**

The retained S1 artifact `internal/leanbridge/gottspec/restartcap.lean` supplies
artifact-local PARTIAL evidence from `sub176` semantic approval and `sub175`
pinned Lean positive/tamper checks. The retained X1 artifacts
`internal/leanbridge/leanexport/export.go` and
`internal/leanbridge/leanexport/export_test.go` supply artifact-local PARTIAL
evidence from `sub173` approval and `sub172` focused test PASS.

**Standalone evidence — static reviews and executed tests are separate:**

- **B1:** `internal/leanbridge/entrypoint_binding.go` and
  `internal/leanbridge/entrypoint_binding_test.go` exist. Static challenger
  `sub184` gave final `APPROVE` but ran no tests. Verifier `sub183` separately
  ran `go test ./internal/leanbridge -run 'TestRestartCap.*Binding' -count=1`
  with PASS, plus focused verbose confirmation; gofmt was clean.
- **E1:** `internal/leanbridge/entrypoint_manifest.go` and
  `internal/leanbridge/entrypoint_manifest_test.go` exist. Static challenger
  `sub187` gave `APPROVE` but ran no tests. Verifier `sub186` separately ran
  `go test ./internal/leanbridge -run 'TestRestartCap.*Manifest' -count=1`
  with PASS, plus verbose confirmation; gofmt was clean. The reviewed
  implementation SHA-256 is
  `ab49b0d5de75b3a548eaf87be18551930f983f5abafe1076caf8a7260f9b6740`, and the
  canonical IR SHA-256 is
  `626332d9d071431fa7091f4d21c1b9d72f7af258e90c052124696e3cd1d30390`.
  Deterministic generation/read-back/tamper/width/shape/IO/cleanup tests passed.

**X1 internal pinned-runner evidence — independently reviewed.** `sub193`
gave final static `APPROVE` (a static review, not a test run). `sub192`
independently executed the default focused runner tests with PASS and the real
tagged `RunnerReal` test with PASS in two runs; the Linux build-tag fix was
verified. The focused selections are
`go test ./internal/leanbridge -run 'TestRestartCap.*Runner' -count=1` and
`go test -tags leanbridge ./internal/leanbridge -run 'TestRestartCap.*RunnerReal' -count=1 -v`.
Earlier `sub191`/background `bg104` reports are historical rather than the
independent approval. The real run exercised actual extracted `RestartCapReached`
-> B1 -> E1 -> internal pinned Lean backend and compiled `Implementation` +
`Specification` before auditing the closure with `leanprover/lean4:v4.37.0`.
`Implementation` and `Specification` depended on no axioms; the theorem reported
exactly `[propext, Classical.choice, Quot.sound]`, with no `sorryAx`.
`internal/leanbridge/entrypoint_manifest.go` records the runner TCB string
`github.com/DustinEwan/GoTT/internal/leanbridge.runPinnedLean (pinnedLeanRunner; import-only #print axioms audit)`.
This is internal runner/backend integration, separate from S1 artifact-local
evidence, X1 artifact-local exporter reviews/tests, and standalone B1/E1
mechanics; it is not by itself public production proof.

**P1 public named-entrypoint production evidence.** `sub197` gave final static
`APPROVE`, and `sub196` separately executed the real public test with PASS. The
exact command
`go test -tags leanbridge ./internal/leanbridge -run 'TestVerifySpecRealRestartCapReached' -count=1 -v`
passed in **2.33s**. A subsequent independent root run of the same real focused test passed in **1.882s**. The real public call
`VerifySpec(t, restartcap.RestartCapReached, GOTTRestartCapReachedSpecID)`
returned exactly `LeanImplementationLevel` (string `Lean implementation-level`)
with **nil error**. The specification ID is `GOTT-RESTART-CAP-REACHED-001`.
An independent default-package run, `go test ./internal/leanbridge -count=1`,
passed in **25.014s** **before the test-only log additions**. `sub195` also ran
the real test after those log additions; no post-edit default-package rerun is
claimed.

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
named-entrypoint production result only.

**T1/F1/A2 named-entrypoint slice evidence — complete; final R1/C1/V1 evidence follows.**

- **T1:** `sub215` gave final static `APPROVE` but ran no tests. `sub214`
  independently ran
  `go test ./internal/leanbridge -run 'TestRestartCapT1|TestVerifySpecSyntheticFixedIDDispatchAndResultGate' -count=1 -v`
  with PASS in **10.361s**. Public `VerifySpec` rejected wrong-function,
  embedded-spec, source, implementation, specification, expected-result, and
  proof-artifact tampering, plus width/out-of-domain tampering, with **zero
  sentinel run calls**. Internal cases covered identity, missing bounds,
  synthetic `True`, self-rooted proofs, unbounded claims, hash laundering, and
  wrong shape. The public weak/invalid result gate rejected every result except
  `LeanImplementationLevel`.
- **F1:** `sub205` gave final static `APPROVE` but ran no tests. `sub206`
  independently ran
  `go test ./internal/leanbridge -run 'TestRestartCapF1' -count=1 -v` with PASS
  in **0.709s**. Public missing-Lean, wrong-version-probe, no-follow `ELOOP` IO,
  and unsupported-semantics cases returned `Unsupported`/`ErrUnsupported` at the
  intended stages with no fallback.
- **A2:** `sub203` approved initial fixes only. `sub207` then changed the
  production runner map guard from `len > 0` to non-nil and made test expectations
  literal, so a present empty non-nil map cannot bypass stdout comparison.
  `sub211` gave a **fresh post-change static `APPROVE`** (not a test run), and
  `sub210` independently ran
  `go test ./internal/leanbridge -run 'TestRestartCapA2' -count=1 -v` with PASS
  in **11.240s**: all **4 top-level tests and 30 subtests**, including public
  invalid audits and the empty-map regression. Valid empty/allowed reports in
  internal mechanics and the genuine P1 proof remain distinct; fake public
  reports are rejection-only.
- **Post-A2 genuine public Lean check:** `sub216` ran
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

These standalone B1/E1 results cover binding and manifest mechanics only. They
do not by themselves establish the separate public P1 result or final
source-fidelity integration. P1's scoped public result and the completed T1/F1/A2
named-entrypoint evidence are recorded independently above; X1's internal runner
result is also separate. These evidence scopes remain unchanged, and final
R1/C1/V1 slice-local records are complete above.

The canonical architecture is in
[`docs/design/lean-bridge.md`](../../docs/design/lean-bridge.md). The concise
[implementation plan](../../docs/design/lean-verification-plan.md) and
[shared task board](../../docs/design/verification-board.md) track the remaining
work. Lean entrypoint verification is mandatory and must not be abandoned or
weakened.

**microPi is reference material only.** Do not modify microPi, require upstream
microPi commits or metadata, or make the old microPi-backed production path a
prerequisite. Existing microPi metadata gaps affect only that old path, not this
standalone GoTT design. No microPi implementation or specification is imported
or used as evidence in the new path.

## Target test-site contract

Each production verification test binds both sides explicitly:

```go
leanbridge.VerifySpec(t, implementationFunction, goTTSpecID)
```

The function value identifies one Go implementation; the specification reference
identifies one GoTT-owned Lean specification and semantic domain. Resolution
must bind a unique package/function, then load source and type information,
construct SSA, and extract that same function. Unsupported entrypoints, ambiguous
identities, wrappers, methods, malformed artifacts, and unsupported constructs
fail closed. There is no general caller-extensible entrypoint registry. For the
approved first slice, a fixed reviewed binding fixes one specific
function/spec/domain pair and resolution must use `ResolveFunction`; it is not a
microPi registry or caller-supplied proof, and mismatched pairs fail closed. The
test still names both sides.

The recorded P1 call is a real supported result for its named entrypoint only;
unsupported entrypoints or malformed/failed checks still return `Unsupported`.

## Sole GoTT-owned specification and domain

Each isolated production scenario must use **one GoTT-owned Lean specification
and one explicit semantic domain**, for an entrypoint with **no TT counterpart**.
There must be no parallel microPi specification for the same property. GoTT
recreates similar isolated scenarios itself rather than depending on microPi
metadata. The domain must define Go-to-Lean types and values explicitly; no
implicit `int` to `Nat`/`Int` mapping or overflow interpretation is allowed.

**A1 architecture approved by independent reviewer `sub168`: the existing genuine
GoTT example `examples/micropi/restartcap.RestartCapReached(restarts int) bool`,
with `maxTeamworkRestarts=3`.** The approved exact source/SSA scope is that
existing function and constant, not an invented fixture. Approval is architecture
only; it does not by itself authorize production integration or establish a
production proof or test result. The retained S1 specification and X1
exporter/tests are separately recorded as artifact-local PARTIAL evidence above;
X1's separate INTERNAL runner evidence is also scoped above. The following
constraints are mandatory:

1. Check `strconv.IntSize == 64` before `ResolveFunction`/resolution and before
   export, failing closed as `Unsupported` otherwise. Use the fixed reviewed
   binding and `ResolveFunction`. Accept exactly one Go `int` parameter explicitly
   represented as a signed `int64` with range
   `[-9223372036854775808, 9223372036854775807]`, and constant `3` as Lean `Int`.
2. A separate exporter accepts **only** one block, `(int)->bool`, one parameter,
   one `Int` constant `== 3`, one `OpGeq(bool)` with operands parameter then
   constant, and one final `Return`. It rejects every other block, value,
   instruction, successor, phi, or operation. It emits `arg0 : Int` and signed
   `arg0 >= (3:Int)`. The retained X1 exporter implements only this artifact-local
   narrow shape and has focused-test PASS evidence; X1's internal runner
   mechanics are recorded above. The scoped public P1 result is also recorded
   above; it does not authorize coercion or semantic substitution for other
   shapes, which still fail closed as `Unsupported`.
3. The GoTT-owned spec returns `false` for `restarts < 3` and `true` otherwise.
   The equivalence theorem includes both Int64 bounds and proves by `by_cases` on
   `restarts < 3`. No `True`, self-rooted, weak-result, or out-of-domain claim is
   acceptable.

The new path has no TT counterpart or parallel microPi specification, and no
microPi implementation or specification is imported or used as evidence. B1/E1
have now confirmed the standalone source/SSA, constant/function binding, target
width, and deterministic manifest mechanics. The scoped public P1 result and
completed T1/F1/A2 named-entrypoint evidence are recorded above; final R1/C1/V1
slice-local records are complete above. Unsupported inputs or failures still fail closed as
`Unsupported`.

## Ephemeral evidence and source fidelity

Test setup generates manifests ephemerally in temporary directories from the
approved GoTT-owned specification/domain and pinned tool metadata. Generation is
deterministic and cleans up on success and failure. The ephemeral JSON contains
deterministic hashes of the exact source bytes, canonical-IR bytes, and spec bytes;
verification checks the exact bytes. Expected hashes must be anchored to the fixed
reviewed binding or an immutable reviewed manifest before generation to prevent
pre-generation laundering. Generated manifests are not persistent registries.
This documentation reconciliation adds no specification or manifest; the retained
S1 specification `internal/leanbridge/gottspec/restartcap.lean` remains
artifact-local PARTIAL evidence and is not the ephemeral production manifest.
The separately generated P1 manifest/binding and its logged evidence are recorded
above; they do not change S1's artifact-local status.

An implementation-level claim requires either exact-source reconstruction with a
kernel-checked source connection or an explicitly approved, hash-pinned trusted
generator in the TCB. Hashes and generated files alone do not establish source
fidelity. The TCB explicitly names the **resolver, extractor, exporter, manifest
generator, and runner**, plus Go/SSA tooling, the exporter and formal semantics,
pinned Lean, and any trusted generator. Neither `GenerateManifest` nor a
`GOTT_MICROPI_DIR` fallback is permitted. Claims do not cover compiled machine
code unconditionally.

## Proof and failure policy

A positive test must contain a genuine equivalence proof of the named entrypoint
property, including both Int64 bounds and a `by_cases` proof on `restarts < 3`.
Synthetic `True` proofs, self-rooted proofs, weak results, out-of-domain claims,
and other self-referential proofs are not acceptable production evidence.

The approved design reuses the pinned **Lean 4.37.0** runner without Lake or
microPi. It compiles the implementation, spec, and proof first, then the runner
generates an **import-only** audit that imports the compiled artifacts and emits
`#print axioms` for the relevant proof closure. Only an empty report or a subset
of `propext`, `Classical.choice`, and `Quot.sound` is permitted; `sorryAx` and every
unexpected or unlisted axiom fail. Missing or malformed audit output fails closed.
Missing tools, IO failures, and backend failures return `Unsupported` rather than
skipping the selected check. **Only `LeanImplementationLevel` is success.**

The P1 positive proof and completed T1/F1/A2 named-entrypoint evidence are
recorded above. Expected hashes must remain anchored to the reviewed binding or
immutable manifest, and `sorryAx`/unexpected axioms must be rejected. Earlier
synthetic orchestration tests cover fail-closed weak/invalid results and cleanup
failures, but do not turn fake public reports into positive proofs. X1 has final
static `APPROVE` from `sub193` and executed PASS evidence from `sub192`; P1 has
final static `APPROVE` from `sub197` and executed PASS from `sub196`. For
T1/F1/A2, static approvals `sub215`, `sub205`, and fresh post-change `sub211` are
separate from independent executions `sub214`, `sub206`, and `sub210`; sub203's
initial-only A2 review and sub207's changes are also distinct. R1's sequential regressions and the final C1/V1 slice-local reviews are complete
as recorded above.
This documentation reconciliation runs no new implementation or tests.

Structural extraction, direct Go execution, TT proofs, differential tests, and
synthetic tool mechanics are not substitutes for Lean implementation-level
verification. Existing TT claims retain their separate scopes and are unchanged.

## Completion limits and scoped evidence

A1 architecture approval by sub168, the original D0 approval by sub169, and the
final B1/E1 documentation gate sub180 are recorded; none is production proof or
completion. S1 retains artifact-local PARTIAL spec work; X1 retains its
artifact-local PARTIAL exporter work plus the independently approved internal
pinned-runner evidence recorded above. B1/E1 are complete only for standalone
binding, extraction, and manifest/harness mechanics. P1 has a separately scoped
public `LeanImplementationLevel` result; root independently passed the real
public focused test again in **1.882s**. The authorized T1/F1/A2 slices are
complete for this named entrypoint only, with the review/test distinctions and
post-A2 **sub216** genuine public PASS recorded above. **R1**, **C1**, and **V1**
are also complete only for this named entrypoint, with the `sub219`, `sub221`,
and `sub220` records above. The completed evidence covers tamper,
missing-tool/IO/backend/unsupported-semantics, wrong-width/shape, missing-bounds,
weak-result, and axiom tests, but does not extend to other entrypoints or establish
overall application/compiler completion. X1's internal evidence, the P1 result,
and T1/F1/A2 slice completion do not expand those scopes or establish overall
completion. No whole-application/compiler verification, overall completion,
`team_victory_audit`, commit, or push is claimed or authorized; microPi remains
unchanged. Exact dependencies, owners, statuses, and acceptance evidence are in
the [task board](../../docs/design/verification-board.md). This documentation
edit runs no new implementation or tests.

No task or review may be reported as overall completion, and a
**team_victory_audit** must not be run or reported as a completion claim. **No
commit or push is authorized without explicit approval.**
