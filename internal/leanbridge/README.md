# `internal/leanbridge`

## Purpose and status

This package is intended to provide the single source-faithful Lean bridge for
GoTT. The canonical architecture and scope are in
[`docs/design/lean-bridge.md`](../../docs/design/lean-bridge.md).

**Current status: the real restart-cap end-to-end slice is BLOCKED and real
microPi implementation-level verification must fail closed.** Pinned microPi
schema 1 has no semantic domains; `TW-RESTART-CAP-REACHED` is absent; and
`TW-WATCHDOG-RESTARTS-BOUNDED` is a transition invariant, not a pure helper
equivalence for the restart-cap helper. Production provenance is also required.
Do not invent a domain, substitute the watchdog specification, or use a synthetic
fixture as production evidence. The real slice remains a **mandatory completion
criterion**: actual pinned-manifest generation, a positive kernel-checked Lean
proof with a source-fidelity/TCB argument, and the specified tamper rejection
are required. It is blocked by missing authoritative spec theorem/domain/provenance;
synthetic mechanics cannot satisfy or substitute for it. Missing Lean, tooling,
or generation prerequisites fail the selected check/slice and prevent completion.

GoTT's TT backend is **inactive/incomplete for this integration**, but is not
deprecated or abandoned. Existing TT code and tests remain active regression
evidence for their existing scopes only. The new integration is **Lean-only**:
there is no new TT backend and no parallel Lean/TT specification.

## Intended test-site API

The intended API is:

```go
leanbridge.VerifySpec(t, implementationFunction, specID)
```

For example, this is a **hypothetical future binding only**, not a currently
resolvable microPi test:

```go
// Not resolvable today: the spec ID and semantic domain are absent from pinned
// microPi schema 1. A real call must fail closed as Unsupported.
leanbridge.VerifySpec(t, RestartCapReached, "TW-RESTART-CAP-REACHED")
```

The function value identifies the Go implementation entrypoint and the spec ID
identifies the authoritative Lean specification. Resolution must produce a unique
go package/function identity, reject wrappers, ambiguous identities, unsupported
methods, and unsupported entrypoints, and then use `go/packages`, `go/types`, and
SSA to bind that same implementation to Lean. There is **no persistent GoTT
registry**. The free-form `go` field in the current microPi manifest is not a Go
entrypoint registry; authoritative declaration, theorem/statement hash, and
semantic-domain metadata are still required.

## Pipeline and provenance

The only implementation path is:

```text
Go source
  -> GoTT source loading and SSA extraction
  -> source-faithful Lean binding
  -> Lean proof against the authoritative specification
```

A real request needs an authoritative upstream spec theorem/declaration, its
statement hash, a semantic domain (including explicit Go/Lean type and value
mapping), and production provenance. Missing or ambiguous metadata fails closed.
In particular, Go `int` and Lean `Nat` must not be silently identified or coerced.

An implementation-level result requires either:

1. **exact-source reconstruction**, with a kernel-checked theorem connecting the
   Lean implementation to the pinned Go source; or
2. an **approved trusted generator**, versioned and pinned to source/artifact
   hashes and explicitly included in the TCB.

Hashes, manifests, generated artifacts, annotations, deterministic generation,
and tests are freshness/engineering checks, not substitutes for that link. The
TCB includes Lean, the binding mechanism, formal Go semantics, and the generator
when applicable. No result is an unconditional proof about compiled machine
code.

**Same-UID trust boundary:** mode/snapshot locks are not a sandbox against a
malicious same-UID generator that chmods/restores modes or uses pre-opened
writable descriptors. Such attacks remain inside the trusted-generator TCB and
are not claimed as sandbox defense; generation as root fails closed.

## Ephemeral deterministic manifests

Real Lean-enabled test setup or CI generates manifests from the pinned microPi
environment and pinned Lean 4.37.0 toolchain into temporary directories. GoTT
does not commit or hand-maintain generated registries/manifests. Generation must
be deterministic: generate twice in independent temporary directories and compare
bytes; clean up on success and failure.

Synthetic GoTT unit fixtures may use synthetic manifests to exercise mechanics,
but every such fixture must be labeled:

```text
Synthetic fixture — mechanics only; not production verification
```

Synthetic positive proofs and negative/tamper tests are mechanics-only, never
production verification, and cannot satisfy or substitute for the real
restart-cap end-to-end completion criterion. Real integration tests generate
the actual manifest from the pinned checkout and must not silently fall back to
a synthetic one.

## Execution policy

Untagged `go test ./...` runs ordinary unit and synthetic-mechanics tests only.
It does **not** run real integration: `TestRealMicroPiManifestGenerationStructuralOnly`
requires the `leanbridge` build tag and a pinned `GOTT_MICROPI_DIR`. A passing
untagged full suite therefore does not include or establish real Lean/microPi
verification. The explicitly selected real test is mandatory and never skips:
it checks `GOTT_MICROPI_DIR` first and fails with `t.Fatal` for an empty value,
unsupported platform or process primitives, root execution, missing tools, or
any other prerequisite. The skip helpers in the ordinary platform-specific test
files are only for synthetic unit tests.

Before logging `Structural only`, the selected test calls the existing
`ResolveFunction(restartcap.RestartCapReached)` and requires nonnil resolved
package/SSA/IR, source path and SHA-256, and a nonempty supported IR/SSA body.
It does not substitute synthetic fixtures or invent a proof.

The required real structural CI command is separate and explicitly tagged, with
the pinned checkout supplied through `GOTT_MICROPI_DIR`:

```sh
GOTT_MICROPI_DIR=/absolute/path/to/pinned/microPi \
  go test -tags=leanbridge ./internal/leanbridge \
  -run '^TestRealMicroPiManifestGenerationStructuralOnly$' -count=1 -v
```

CI must run that tagged command in addition to the ordinary regression suite.
Every required generation/proof check is mandatory. Missing Lean installations,
toolchains, declarations, domains, proofs, proof results, or other generation
prerequisites **fail the selected check/slice; they never skip**. No missing
prerequisite can permit overall completion. Focused or tagged invocations are
additional required checks, not alternatives that waive the ordinary suite.
Direct Go tests are supplementary engineering/regression checks, not TT proofs,
Lean proofs, source-fidelity evidence, or exhaustive assurance.

The tagged test keeps two claim scopes distinct. Its exact `Structural only`
line is solely for successful source/SSA extraction plus deterministic manifest
generation with no proof requested, followed by the source path, source SHA-256,
manifest byte SHA-256, and TCB limitation. A separate exact `Unsupported` line
is solely for the verification-readiness request rejected because real schema 1
lacks semantic domains. A failed verification request is never relabeled
`Structural only`; `Unsupported` retains precedence for that request. The
real test still requires deterministic double generation and cleanup.

## Claim labels and precedence

Results are scoped to one request (or one standalone direct-Go test), with the
entrypoint, spec ID, source/artifact hashes, fixtures, and TCB recorded. Labels
are not aggregated across independent requests. The exact total precedence is:

1. **Unsupported** — any required resolution, identity, extraction, binding,
   manifest/declaration, semantic-domain, source-fidelity/TCB, Lean execution,
   proof, or axiom-audit step failed or is unavailable. This wins over every
   other label for the same request, including Structural only and Direct Go
   only.
2. **Lean implementation-level** — Lean proved the pinned Go entrypoint property
   using exact-source reconstruction or an approved trusted-generator TCB, with
   passing proof and axiom audits.
3. **Model-level** — only the authoritative Lean model/specification was proved,
   with a passing axiom audit.
4. **Differential** — compiled Go and generated Lean outcomes agree on named
   fixtures; finite differential evidence, not a proof.
5. **Structural only** — source/SSA provenance was extracted without proving the
   requested property, and no higher-precedence result applies.
6. **Direct Go only** — only direct compiled-Go behavioral witnesses exist for
   the scoped request; supplementary engineering/regression evidence only.

A passing direct Go test or structural extraction cannot upgrade a failed
`VerifySpec` request to any other label. A separately scoped model-only request
may independently report Model-level, but it does not erase the failed
implementation-level request. These labels describe the requested claim, not a
fallback for an unsuccessful request: Structural only requires an explicitly
structural-only request with successful extraction; a failed requested Lean
proof is Unsupported. Differential requires a differential request whose named
fixtures ran and agreed; Direct Go only requires a direct-Go-only request or
standalone test. A standalone direct-Go test is labeled **Direct Go
only — supplementary engineering check** (and adds the synthetic mechanics-only
label when applicable). It is never presented as Lean implementation-level,
Model-level, Differential, Structural only, or production verification.

## Lean axiom allowlist

Every claimed Lean proof run includes `#print axioms` for the complete proof
closure. The runner audits the complete parsed report and fails closed on
malformed or unavailable output; substring or partial matching is not enough.

The fixed permitted allowlist is exactly:

```text
propext
Classical.choice
Quot.sound
```

These standard Lean logical/quotient axioms may appear only as an empty set or a
subset of this list, with their use recorded in the result and TCB. They are not
a per-spec extension mechanism. **`sorryAx` always fails**, and **any unlisted
axiom fails**, including `Lean.ofReduceBool` or any future axiom. An unlisted
axiom makes the result Unsupported. Changing the allowlist requires explicit
architecture and TCB review. A passing axiom audit does not replace source
fidelity.

## Required slices and non-claims

The approved work remains scoped as follows; current blockers do not remove any
future slice:

- validated ephemeral manifest generation and cleanup;
- test-site `VerifySpec` resolution with fail-closed errors and no registry;
- source-faithful Lean export/binding, pinned subprocess running, and axiom
  audits;
- an isolated restart-cap Go fixture with supplementary direct tests;
- actual SSA characterization, actual pinned-manifest generation, a positive
  kernel-checked Lean proof with a source-fidelity/TCB argument, and the
  specified tamper rejection, reported as a specific negative tamper result. The
  real restart-cap end-to-end slice is a mandatory
  completion criterion and is **currently BLOCKED** by missing authoritative
  spec theorem/domain/provenance; synthetic mechanics cannot satisfy or
  substitute for it;
- dependency/gate slices using explicit domains and known semantic differences;
- production provenance, deterministic CI generation checks, and exact claim
  documentation; and
- focused/full normal and race tests, vet, gofmt, Lean proof checks, and generation
  checks. Every gate is mandatory for overall completion; missing tools or
  generation prerequisites fail the applicable check/slice, and an unexecuted or
  failed gate cannot be treated as a pass or permit completion.

No persistent registry, second extraction frontend, SSA-versus-parser equivalence
proof, handwritten parallel Lean/TT spec, manually copied microPi Lean definition
or expected outcome, general Lean parser, full microPi Go-module import, cgo FFI
for proof-only checks, exhaustive-test substitute for proof, whole-program or
arbitrary-Go claim, or premature `anyGatePassed` equivalence is in scope.

The detailed acceptance criteria and verification commands are in the design
document. All listed quality gates must actually run and pass for overall
completion. Final reports must distinguish executed checks from unexecuted
Lean, race, generation, or production-provenance gates; an unexecuted required
gate is incomplete, not a pass or a basis for completion. No report may claim
that the blocked real slice was completed through synthetic mechanics, and no
commit or push is authorized by this documentation.
