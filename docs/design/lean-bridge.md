# Source-faithful Lean verification with test-site bindings

## Status and current hard blockers

This document is the architecture contract for the Lean bridge. It is a
documentation-only slice: it does not claim that a Lean proof, a source-fidelity
link, or production microPi verification has been completed.

The desired integration is **Lean-only**. GoTT's TT backend is **inactive and
incomplete for this integration**, not deprecated or abandoned. Existing TT
code and tests remain active regression evidence for their existing, separately
scoped claims; they are not part of the new Lean proof path and cannot be used
as Lean bindings or Lean proof evidence. No new TT backend and no parallel
Lean/TT specification for the same property are part of this work.

The following facts about the pinned microPi environment are blocking facts,
not details to be worked around:

- Pinned microPi **schema 1 has no semantic domains**. A manifest without an
  authoritative domain cannot be made verifiable by guessing a domain from a Go
  type, a Lean type, or a free-form `go` field.
- **`TW-RESTART-CAP-REACHED` is absent** from the pinned authoritative microPi
  specification/manifest metadata. The restart-cap call shown below is a
  **hypothetical future binding only and is not resolvable today**.
- **`TW-WATCHDOG-RESTARTS-BOUNDED` is not a substitute**. It is a transition
  invariant, not a pure helper equivalence for `restartCapReached`; substituting
  it would change the property being proved.
- A real implementation-level microPi claim additionally lacks the required
  production provenance/source-fidelity link.

Consequently, a real restart-cap `VerifySpec` request must fail closed with
**Unsupported**. It must not silently fall back to the watchdog spec, invent a
semantic domain, use a synthetic manifest as though it were microPi metadata,
or report a production proof. The real restart-cap end-to-end slice is
**currently BLOCKED** by the missing authoritative specification theorem,
semantic domain, and provenance. That real slice remains a **mandatory
completion criterion**: actual pinned-manifest generation, a positive
kernel-checked Lean proof with a source-fidelity/TCB argument, and the
specified tamper rejection are all required. Synthetic mechanics cannot
satisfy or substitute for that criterion. Missing Lean, tooling, metadata, or
generation prerequisites fail the selected check/slice and prevent overall
completion; no blocker waives any vertical slice.

## 1. One implementation path

There is one implementation path, not competing extraction frontends:

```text
Go source
  -> GoTT source loading and SSA extraction
  -> source-faithful Lean binding
  -> Lean proof against the authoritative specification
```

The test binds the implementation entrypoint and specification ID **at the test
site**:

```go
// Hypothetical future binding only: TW-RESTART-CAP-REACHED and its semantic
// domain are absent from pinned microPi schema 1, so this is not resolvable
// today and must not be presented as a current production verification test.
leanbridge.VerifySpec(
    t,
    RestartCapReached,             // Go implementation entrypoint
    "TW-RESTART-CAP-REACHED",      // future authoritative Lean spec ID
)
```

The function value identifies the Go entrypoint; the spec ID identifies the
authoritative Lean specification. The initial API is:

```go
leanbridge.VerifySpec(t, implementationFunction, specID)
```

The harness must resolve the function value to a unique Go package/function and
reject wrappers, ambiguous identities, unsupported methods, and other
unsupported entrypoints. It then loads that package with `go/packages`, extracts
the function with `go/types` and SSA, and binds that same implementation to
Lean. Missing or ambiguous source identity, declaration metadata, semantic
domain, or proof metadata fails closed.

There is **no persistent GoTT registry**. The current microPi manifest's
free-form `go` field is not needed as a Go entrypoint registry: the test-site
function value supplies the implementation identity. This does not eliminate
the authoritative upstream spec/registry requirement for a reliable Lean
declaration, statement hash, theorem, and semantic domain.

## 2. Authoritative metadata and ephemeral manifests

A real verification request requires an authoritative upstream record containing,
at minimum:

1. the spec ID and exact Lean declaration;
2. the authoritative theorem/statement and its declaration hash;
3. the semantic domain, including the mapping of Go types and values (for
   example, Go `int` versus Lean `Nat`) rather than an implicit coercion or
   type-based guess; and
4. enough provenance to establish the source-fidelity/TCB argument in section 6.

The manifest is **ephemeral**. Lean-enabled test setup or CI generates it from
the pinned microPi environment and pinned Lean toolchain into a temporary
directory. GoTT does not commit or hand-maintain a generated registry/manifest.
Generation must be deterministic: CI or the integration check generates twice in
independent temporary directories and compares the outputs byte-for-byte. The
session must clean up its temporary artifacts on success and failure.

A synthetic manifest may be used only in an explicitly labeled GoTT unit fixture
for mechanics. It is not authoritative microPi metadata and cannot make a real
microPi request resolvable. In particular, synthetic positive proofs and tamper
tests are **mechanics-only**, never production verification, and cannot satisfy
or substitute for the real restart-cap end-to-end completion criterion.

## 3. Test and execution contract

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
Every required generation/proof check is mandatory. A missing Lean installation,
toolchain, declaration, semantic domain, proof, proof-checking result, or other
generation prerequisite **fails the selected check/slice; it is never a skip**.
No missing prerequisite can permit overall completion. Focused or tagged
invocations are additional required checks, not alternatives that waive the
ordinary suite.

The tagged test has two independent claim scopes. Its exact `Structural only`
line applies only to the successful source/SSA extraction plus deterministic
manifest-generation scope, for which no proof was requested; it is followed by
the source path, source SHA-256, manifest byte SHA-256, and the TCB limitation.
A separate exact `Unsupported` line applies only to the verification-readiness
request, which is rejected because real schema 1 lacks semantic domains. A
failed verification request is never converted to `Structural only`;
`Unsupported` retains precedence for that separate request. The deterministic
double-generation and cleanup checks remain mandatory.

Ordinary direct Go boundary tests are supplementary engineering and regression
checks. They are not TT proofs, Lean proofs, source-fidelity evidence, or
substitutes for formal verification, and they need not cover every possible
input.

## 4. Claim labels and deterministic precedence

Each verification request or standalone direct-Go result has one exact label
and a scope describing the pinned entrypoint, spec ID, source/artifact hashes,
fixtures, and TCB. One test may exercise independent requests without merging
their labels. Labels are assigned per
verification request (or per standalone direct-Go test), not aggregated across
independent requests. A successful request for one property cannot erase a
failure for another property.

The precedence is a total order. The first applicable rule wins:

| Precedence | Exact label | Required meaning |
| --- | --- | --- |
| 1 (highest) | **Unsupported** | Any required step for the requested claim failed or is unavailable: entrypoint resolution, source identity, extraction, binding, manifest/declaration validation, semantic-domain mapping, source-fidelity/TCB validation, Lean execution, proof checking, or axiom auditing. Malformed or missing evidence also fails closed. |
| 2 | **Lean implementation-level** | Lean checked the property of the pinned Go entrypoint using exact-source reconstruction or an explicitly approved trusted-generator TCB, and the proof and axiom audits passed. |
| 3 | **Model-level** | Only the authoritative Lean model/specification was proved, with a passing axiom audit; no implementation source-fidelity claim is made. |
| 4 | **Differential** | Compiled Go and generated Lean outcomes agree on named fixtures; this is finite differential evidence, not a proof. |
| 5 | **Structural only** | GoTT extracted source/SSA provenance without proving the requested property, and no higher-precedence result applies. |
| 6 (lowest) | **Direct Go only** | Only direct compiled-Go behavioral witnesses exist for the scoped request. This is a supplementary engineering/regression result, not formal or exhaustive assurance. |

Thus **Unsupported wins over Structural only, Direct Go only, Differential,
Model-level, and every other overlap for the same request**. In particular, a
passing direct Go test or a successful structural extraction cannot upgrade a
failed `VerifySpec` request. A separately scoped model-only request may still
report Model-level if it independently satisfies that request's requirements;
it does not make the failed implementation-level request supported.

These labels describe the requested claim, not a fallback for an unsuccessful
request. **Structural only** is valid for an explicitly structural-only request
whose extraction succeeded; if a requested Lean proof fails, the result is
**Unsupported**, not Structural only. **Differential** is valid for a
differential request whose named fixtures ran and agreed; a failed requested
formal proof is **Unsupported**. **Direct Go only** is valid for a
direct-Go-only request or standalone test, never as a fallback for a failed
formal request.

A standalone direct-Go test must be labeled **Direct Go only — supplementary
engineering check** in its result/documentation. If it belongs to a synthetic
fixture, it must additionally carry the synthetic mechanics-only label from
section 7. Direct-Go-only results are never labeled Lean implementation-level,
Model-level, Differential, Structural only, or production verification. Direct
Go tests provide concrete witnesses only; they cannot turn a model-level or
differential result into an implementation-level proof.

Failure of an independent direct test fails that test/check and is reported for
that test, but does not relabel a separately scoped formal request. Failure of
a required step in the requested formal pipeline changes that request to
**Unsupported**. No failed selected check may be omitted to permit completion.

## 5. Lean proof and exact axiom policy

Lean is the sole formal type theory and proof kernel for this integration. A
proof run must use the pinned toolchain through an external subprocess and must
include `#print axioms` for every theorem in the claim's proof closure. The
runner audits the complete axiom report; malformed or unavailable output fails
closed. It does not accept a substring search, a wildcard, or a partial report.

The fixed permitted axiom allowlist is exactly:

```text
propext
Classical.choice
Quot.sound
```

These are Lean's standard logical proposition extensionality, classical choice,
and quotient soundness axioms. They may be used only with their use recorded in
the result and TCB; they are not permission to add spec-specific axioms. A proof
with no axioms is also accepted. The runner accepts only an empty set or a subset
of those three exact identifiers.

**`sorryAx` always fails**, even if it appears alongside an allowed axiom. **Any
unlisted axiom fails**, including optimization/internal axioms such as
`Lean.ofReduceBool` and any future or newly introduced axiom. There is no
per-test or per-spec allowlist extension in this contract. Changing the allowlist
requires an explicit architecture and TCB review; until then, an unlisted axiom
makes the result Unsupported. Passing `#print axioms` is necessary but does not
replace source fidelity or the other claim requirements.

## 6. Source fidelity and TCB

A generated Lean artifact alone does not prove anything about Go source. An
**Lean implementation-level** claim requires either:

1. **Exact-source reconstruction:** a kernel-checked theorem connects the Lean
   implementation to the pinned Go source; or
2. **Trusted generator:** a versioned generator with pinned source/artifact
   hashes is explicitly approved as part of the TCB.

Source hashes, manifests, annotations, generated artifacts, deterministic
generation, and passing tests are freshness or engineering checks, not
substitutes for that link. The claim is conditional on the documented TCB,
including Lean, the binding mechanism, the formal Go semantics, and the trusted
generator when option 2 is used. It is not an unconditional proof about compiled
machine code.

Production microPi claims remain blocked until authoritative upstream spec
theorem + semantic domain + provenance all exist and the source-fidelity/TCB
argument is established. A synthetic fixture cannot satisfy or substitute for
the mandatory real restart-cap completion criterion.

**Same-UID trust boundary:** mode/snapshot locks are not a sandbox against a
malicious same-UID generator that chmods/restores modes or uses pre-opened
writable descriptors. Such attacks remain inside the trusted-generator TCB and
are not claimed as sandbox defense; generation as root fails closed.

## 7. Synthetic GoTT fixtures: mechanics only

Synthetic GoTT unit fixtures may exercise manifest generation/parsing,
determinism, resolver failures, SSA characterization, Lean binding mechanics,
proof-runner behavior, axiom auditing, positive proofs, and specific negative or
tampered variants. Every such fixture must be labeled in its test name, result
metadata, or accompanying documentation with:

```text
Synthetic fixture — mechanics only; not production verification
```

The label must make clear that any synthetic domain, declaration, manifest, or
entrypoint is not authoritative microPi metadata. Synthetic results support
mechanics tests only; they never satisfy or substitute for the real restart-cap
end-to-end completion criterion and must never be reported as real microPi
production verification. Real integration tests must generate the actual
manifest from the pinned microPi checkout and Lean toolchain, must produce the
positive kernel-checked Lean proof and source-fidelity/TCB argument, and must
produce the specified negative tamper result and reject the tampered variant as
**Unsupported**. No synthetic fallback is permitted for that real slice.

## 8. Vertical slices and ownership

The approved scope remains intact. Current blockers do not remove, waive, or
defer any slice; every slice remains mandatory for overall completion:

| Slice | Ownership / deliverable | Current contract |
| --- | --- | --- |
| 1. Architecture contract | `docs/design/lean-bridge.md`, `internal/leanbridge/README.md` | Record TT status, one-path architecture, test-site binding, ephemeral manifests, claim/TCB rules, current blockers, precedence, and axiom policy. |
| 2. Ephemeral manifest workflow | `internal/leanbridge/manifest.go`, `runner.go`, tests | Generate the real manifest in a temporary directory from pinned microPi inputs; test determinism, missing tools, stale declaration hashes, and cleanup. Domain validation must fail closed. |
| 3. Test-site binding API | `internal/leanbridge/verify.go`, `resolver.go`, tests | Implement `VerifySpec(t, fn, specID)`, unique function-value resolution, and fail-closed errors; no persistent GoTT registry. |
| 4. Lean binding and proof runner | `internal/leanbridge/leanexport/`, `artifact.go`, tests | Implement source-faithful Lean binding, pinned Lean subprocess execution, and exact axiom audits; require exact-source reconstruction or an approved TCB. |
| 5. Isolated Go fixture | `examples/micropi/restartcap/` and direct tests | Add a minimal Go entrypoint and optional behavioral tests, labeled supplementary only; implementation code remains separate from the authoritative spec. |
| 6. Restart-cap slice | `internal/leanbridge/testdata/restartcap/`, `internal/integration/micropi_restartcap_test.go` | Characterize actual SSA and generate the actual manifest from the pinned microPi checkout/toolchain. The real end-to-end slice is a mandatory completion criterion requiring a positive kernel-checked Lean proof, a documented source-fidelity/TCB argument, and rejection of the specified tamper. It is **currently BLOCKED** by missing authoritative spec theorem/domain/provenance; the hypothetical call is not a current binding, and synthetic mechanics cannot satisfy or substitute for it. |
| 7. Dependency and gate slices | Corresponding `testdata` and integration tests | Use test-site entrypoint bindings and explicit domain references; test edge cases and known semantic differences, including normalization/coercion differences, without hiding them. |
| 8. Production provenance and docs | `internal/leanbridge/provenance*`, CI, `README.md`, `docs/design/` | Add production provenance and deterministic-generation checks; document exact claim boundaries before any original microPi production claim. |
| 9. Quality gates | Repository-wide | Run focused and full normal/race tests, vet, formatting, Lean proof checks, and generation checks. Every gate is mandatory for overall completion; missing tools or generation prerequisites fail the applicable check/slice, and an unexecuted or failed gate cannot be treated as a pass or permit completion. |

The ordered work remains: explore and approve the architecture; implement
validated ephemeral manifests; implement test-site resolution; implement the
Lean binding/runner; add the isolated Go fixture; obtain the authoritative
restart-cap spec theorem/domain/provenance; complete the real restart-cap and
dependency/gate slices; add production provenance and deterministic checks;
and run all quality gates. The current blocker does not permit skipping or
redefining any of these steps. No commit or push is authorized by this
architecture document.

## 9. Scope and non-claims

Out of scope are a persistent GoTT registry or hand-maintained generated
manifest; a second extraction frontend or SSA-versus-parser equivalence proof;
exhaustive engineering tests offered as a substitute for source fidelity or
formal proof; treating direct Go boundary tests as TT proofs; handwritten
parallel Lean and TT specifications; manually copying microPi Lean definitions
or expected outcomes into GoTT; a general Lean parser, full microPi Go-module
import, or cgo FFI for proof-only checks; and treating an annotation, manifest,
hash, generated artifact, or passing test alone as an implementation proof.

Also out of scope are broad SSA/TT refactoring before a concrete Lean-backed
slice demonstrates a need; whole-program, concurrent, filesystem, CLI, or
arbitrary-Go verification; and starting `anyGatePassed` equivalence before its
semantic differences are resolved.

## 10. Acceptance and verification

This documentation-only iteration does not satisfy the overall objective. The
overall acceptance criteria are mandatory and are not satisfied by this
documentation-only slice:

- TT is documented as inactive/incomplete for this integration, not deprecated;
  Lean is the sole new proof kernel.
- Tests bind function values and spec IDs at the test site; no persistent GoTT
  registry exists.
- Real manifests are generated ephemerally in temporary directories and are
  deterministic; no checked-in generated manifest is required.
- Resolution obtains source identity and the declared semantic domain
  automatically, and missing or ambiguous metadata fails closed.
- The real restart-cap end-to-end slice must provide actual pinned-manifest
  generation, a positive kernel-checked Lean proof, a documented
  source-fidelity/TCB argument, and the specified tamper rejection, reported as
  a specific negative tamper result. These are mandatory completion criteria,
  not future or optional acceptance items. The
  slice is **currently BLOCKED** by missing authoritative spec/domain/provenance;
  synthetic fixtures can demonstrate mechanics only and cannot satisfy or
  substitute for this criterion.
- Direct Go tests are labeled supplementary engineering checks, not formal or
  exhaustive proof.
- Production microPi claims remain blocked until authoritative provenance and
  the required spec theorem/domain exist.
- Existing GoTT tests remain passing. Every listed normal, race, Lean,
  generation, vet, and formatting gate must actually run and pass for overall
  completion; final reporting must identify executed and unexecuted checks, and
  an unexecuted required gate is incomplete rather than a pass or a basis for
  completion.

The following verification commands are mandatory for overall completion:

```sh
go test ./examples/micropi/... -count=1
go test ./internal/integration -run 'MicroPi' -count=1
go test ./internal/leanbridge -count=1 -v
go test ./internal/ssaextract ./internal/tt ./internal/proofs/... -count=1
go test ./... -count=1
go test -race ./... -count=1
go vet ./...
test -z "$(gofmt -l .)"
```

Existing TT tests are regression checks only. Lean-enabled tests require the
pinned toolchain; any missing Lean, tooling, metadata, or generation prerequisite
fails the applicable check/slice rather than skipping it and prevents overall
completion. CI must generate the manifest twice in temporary directories and
compare outputs to verify determinism. Lean proof runs include `#print axioms`;
`sorryAx` or any unlisted axiom fails the slice. A missing or failed required gate
is not a passing or completed result.
