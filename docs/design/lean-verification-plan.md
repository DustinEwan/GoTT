# GoTT implementation verification plan

> **Objective and mandatory scope:** verify Lean properties of specific,
> implemented Go example entrypoints, not entire applications or the GoTT
> compiler. Each test names one supported Go function and one authoritative
> specification, extracts that function's source/SSA, and checks that
> implementation. Claims are limited to the named entrypoint, supported subset,
> and TCB. This work must not be abandoned or weakened.
>
> The existing TT system is unmaintained and incomplete, not deprecated or
> abandoned. Existing TT proofs remain separate and are neither inputs to nor
> substitutes for the Lean path.

## Mandatory proof contract

For each isolated scenario, use one authoritative Lean specification and one
explicit semantic domain, with no TT counterpart or parallel application
specification for the same property. A verification test must provide:

1. one Go function value and one authoritative specification reference
   (app-owned for the new self-contained examples; fixed internally for the
   retained RestartCap compatibility slice);
2. unique function resolution and source/`go/types`/SSA extraction;
3. an explicitly reviewed Go-to-Lean semantic domain, with no guessed `int`
   mapping;
4. a deterministic manifest generated into a temporary directory and cleaned
   up;
5. exact-source reconstruction, or a separately approved hash-pinned trusted
   generator TCB; and
6. a genuine proof checked by pinned Lean, plus a complete `#print axioms`
   audit. The app-owned parser currently accepts only the reviewed comparison
   definition, theorem signature, and `by_cases`/`simp`/`omega` proof shape;
   additional declarations or commands are rejected before Lean runs.

There is no general caller-extensible entrypoint registry. A small reviewed
implementation binding may fix one specific function/spec pair and its sole
GoTT-owned domain, but the test still names both sides. A binding cannot supply
a caller proof or expected outcome; mismatched pairs fail closed.

The TCB must identify the Go/SSA tools, exporter/binding, formal semantics,
pinned Lean, runner, and any expressly approved trusted generator. Hashes and
generated files alone do not establish source fidelity, and no claim is an
unconditional proof about compiled machine code. Synthetic `True`,
self-rooted, self-referential, or expected-outcome proofs are not genuine
evidence. Missing tools and unsupported or missing evidence fail the selected
check rather than skipping it.

## Current implementation slices

1. **Public facade:** expose `VerifySpec` and `SpecBinding`; preserve exact
   embedded-source/hash semantics and fail-closed result conversion.
2. **Binding and resolution:** accept app-owned metadata, resolve one function,
   and validate package, source, signature, and SSA identity.
3. **Ephemeral manifest:** generate temporary Lean source, authenticate all
   hashes and domains, and clean up on every path.
4. **Pinned lowering and runner:** support only the reviewed signed-Int64 `>=`
   shape, compile with Lean 4.37.0, and audit the generated closure's axioms.
5. **Self-contained examples:** add the app-owned `BackoffReady` example and an
   external-module consumer (`ExternalThresholdReached`). The relocated
   `RestartCapReached` slice is a preserved fixed internal compatibility binding,
   not a newly added app-owned example, and no second specification is created
   for the same property.
6. **Failure coverage:** test tampering, missing tools, unsupported shapes,
   invalid reports, weaker results, cleanup failures, and forbidden axioms.
7. **Adoption and gates:** document public usage and run focused, full, race,
   vet, formatting, and diff checks.

## Verification matrix

| Property | Required evidence |
| --- | --- |
| Source fidelity | Exact Go source and canonical IR hashes |
| Specification fidelity | Exact embedded Lean bytes and specification hash |
| Implementation fidelity | Generated implementation declaration hash |
| Domain | Signed `int`, Lean `Int`, width 64, explicit minimum and maximum |
| Lowering | Parameter left of `>=`, validated constant, Boolean result |
| Proof | App-owned theorem over implementation and specification |
| Axioms | Explicit closure audit; no `sorryAx` or unknown axioms |
| Runtime | Pinned executable identity/hash and isolated temporary workspace |
| Cleanup | Manifest, workspace, and temporary files removed on success and failure |
| Results | Only `LeanImplementationLevel`; all weaker results and errors fail closed |

## Scope limits

This plan does not attempt arbitrary Go verification, whole-application or CLI
proofs, RestartCap specification re-ownership, or a persistent specification
registry. Verification is entrypoint-scoped by design. A new lowering shape
requires new extraction, export, domain, proof, and failure tests. A passing
named-entrypoint test is not an overall completion claim.
