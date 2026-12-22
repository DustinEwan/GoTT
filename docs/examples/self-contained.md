# Self-contained Lean examples

> **Status: implemented for the named BackoffReady and ExternalThresholdReached
> examples.** Focused tagged tests for both examples passed on Linux with pinned
> Lean 4.37.0. These are entrypoint-scoped results, not an overall completion claim.

## Scope and ownership

"Self-contained" here means contained within this GoTT repository, with an
app-owned specification/proof for the new examples and no external repository
dependency. Verification is deliberately entrypoint-scoped: this scope is
intentional, not a missing broader whole-application objective.
Whole-application/CLI verification and RestartCap specification re-ownership are
explicitly out of scope.

Each of the two app-owned self-contained examples owns one small Go entrypoint
and one app-owned Lean specification/proof. The Lean file defines an independent
`Specification` and an equivalence theorem. The generated `Implementation`
definition is supplied by the verified ephemeral manifest; it is not a second
caller-provided proof artifact.

The two app-owned self-contained examples are:

| Directory | Go entrypoint | App-owned property | Supported lowering |
| --- | --- | --- | --- |
| `examples/selfcontained/backoff` | `BackoffReady(attempts int) bool` | `attempts >= 5` | One signed-Int64 `>=` comparison returning `Bool` |
| `examples/selfcontained/external` | `ExternalThresholdReached(value int) bool` | `value >= 11` | The same single supported SSA shape |

These are isolated entrypoint examples, not models of complete retry, timer, or
consumer applications. The thresholds do not expand the supported-shape whitelist.
Each Lean theorem must include both explicit signed-int64 bounds and provide a
non-vacuous proof; `True`, self-rooted, self-referential, weak, or out-of-domain
claims are not acceptable production evidence.

The in-repository Backoff example keeps its specification in
`examples/selfcontained/backoff/gottspec/backoff.lean`, embeds it in `specs.go`, and
pins its SHA-256. The external example keeps its specification and `go:embed` in the
consumer module itself. Each example owns its Go implementation and authoritative
Lean specification and proof; no other application repository is consulted.

`examples/selfcontained/restartcap` is a relocated fixed internal compatibility
slice, not a newly app-owned self-contained example. `RestartCapReached` keeps
its existing fixed internal specification and binding, which must remain
passing; no second specification is created for the same property.

## Public facade

The import path is:

```go
import "github.com/DustinEwan/GoTT/leanbridge"
```

The API is:

```go
type SpecBinding struct {
	ID         string
	SpecFile   string
	SpecSHA256 string
}

func VerifySpec(t *testing.T, fn any, binding SpecBinding) (VerificationResult, error)
func VerifySpecWithEvidence(t *testing.T, fn any, binding SpecBinding) (VerificationResult, VerificationEvidence, error)
```

The fields have precise meanings:

- `ID` names one app-owned specification. It is not a global registry key and does
  not supply an expected result or proof.
- `SpecFile` contains the **exact Lean source text embedded by the app**. Despite
  its name, it is not a filesystem path and must not be opened as one.
- `SpecSHA256` is required for production app bindings. It must contain exactly 64
  lowercase hexadecimal digits and equal `SHA256([]byte(SpecFile))`. Unit-test
  helpers may compute this value; production examples should pin reviewed hashes.

`VerifySpec` returns only `LeanImplementationLevel` with a nil error on success.
`VerifySpecWithEvidence` exposes structured evidence only on that same success; any
error returns zero evidence. The existing internal fixed `RestartCapReached`
string-ID API is separate and remains unchanged.

The Backoff test-site binding has this form:

```go
result, err := leanbridge.VerifySpec(t, BackoffReady, leanbridge.SpecBinding{
	ID:         BackoffReadySpecID,
	SpecFile:   string(backoffReadySpec), // exact //go:embed bytes
	SpecSHA256: backoffReadySpecSHA256,   // hash of those exact bytes
})
```

The example tests also carry `//go:build leanbridge && linux` and check
`strconv.IntSize == 64` before verification. The focused tagged tests for both
examples pass with the required pinned Lean toolchain.

## Verification and evidence sequence

The verification path performs the following steps without fallback:

1. Resolve the supplied function value to one unique package-level function and
   extract its Go source, type information, SSA, and typed IR. Reject wrappers,
   methods, ambiguous identities, and unsupported signatures.
2. Re-read the exact resolved Go source and require its SHA-256 to match the source
   hash used for extraction. This binds the source/SSA evidence; it is not a proof
   about compiled machine code.
3. Validate only the approved SSA shape: one block, `(int) -> bool`, one parameter,
   one integer constant, one parameter-then-constant `OpGeq`, and one final `Return`.
4. Validate the app-owned declaration metadata and explicit domain: Go `int` maps to
   signed Lean `Int`, representation `signed-int64`, width 64, with bounds
   `-9223372036854775808` and `9223372036854775807`. The domain is not guessed from
   arbitrary Lean text.
5. Generate one deterministic canonical JSON manifest, including its final newline,
   in a private temporary directory (`0700`) with regular artifacts (`0600`). Do not
   serialize the temporary absolute path. Read back and authenticate every artifact,
   lock the session during use, and clean up on success and failure. No persistent
   manifest or global registry is created.
6. Re-export and compare the Lean implementation. Derive exactly
   `[implementation, specification, proof]` from the authenticated declaration
   names; never use the fixed RestartCap closure for another app.
7. Run the pinned Lean 4.37.0 runner on the authenticated implementation and
   independent specification, then audit the closure with an import-only
   `#print axioms` module.

### Hash and claim boundaries

| Hash/evidence | What it covers | What it does not establish by itself |
| --- | --- | --- |
| Source SHA-256 | Exact resolved Go source bytes and their agreement with extraction | Source correctness, whole-program behavior, or machine code |
| Canonical-IR SHA-256 | The deterministic pointer-free representation of the approved SSA shape | Arbitrary SSA, other entrypoints, or general Go semantics |
| Specification SHA-256 | Exact embedded Lean spec/proof bytes and the public anchor | A non-vacuous theorem or valid proof by itself |
| Implementation SHA-256 | Exact exporter output, regenerated and compared before Lean runs | That the exporter or TCB is correct |
| Domain SHA-256 | Canonical domain, signedness, width, bounds, and lowering metadata | Permission to infer a domain from unvalidated text |
| Manifest SHA-256 | Exact deterministic manifest JSON bytes | Authentication without reviewed trust anchors |

Hashes detect mismatch; they do not authenticate untrusted input by themselves.
Reviewed app/source metadata must provide trust anchors, and generation must not
compute new expected values from tampered input. Structured evidence is available
only after every check and the cleanup boundary succeed.

The TCB explicitly includes function resolution, Go source/type loading, SSA
extraction and canonicalization, Lean export/lowering, manifest generation, formal
semantics, the pinned runner and Lean toolchain, and any expressly approved trusted
generator. Passing tests and matching hashes do not prove that TCB correct. Claims
remain limited to the named entrypoint and stated subset; they do not extend to the
whole module, whole application, GoTT compiler, or unconditional compiled code.

### Axiom boundary

The runner requires exactly one complete, well-formed report for every declaration
in the authenticated closure. A declaration reported as having no axioms, or only
these standard axioms, may pass:

```text
propext
Classical.choice
Quot.sound
```

Observed axiom use is recorded in evidence and included in the claim's TCB.
`sorryAx`, any unexpected or unlisted axiom, and missing, duplicate, extra, or
malformed reports fail closed. An axiom-clean report does not make a weak or
self-rooted statement valid.

## In-repository usage

On Linux, with the `leanbridge` build tag and the required pinned Lean toolchain
available, the focused command is:

```sh
go test -tags leanbridge ./examples/selfcontained/backoff
```

This command was run successfully for the BackoffReady entrypoint; the result is
limited to that entrypoint and its stated TCB.

## External consumer-module usage

`examples/selfcontained/external` is a separate module. Its `go.mod` intentionally
uses a local replacement for repository development:

```go
module example.com/gott-external

go 1.26.8

require github.com/DustinEwan/GoTT v0.0.0

replace github.com/DustinEwan/GoTT => ../../..
```

Its external test package imports both the consumer function and GoTT's public
facade. The consumer embeds its own `gottspec/external.lean` and supplies the exact
string and reviewed hash in `SpecBinding`; no repository-internal package or path is
part of the public contract. The local `replace` directive is development setup, not
a published-version resolution strategy.

The command from that module directory is:

```sh
cd examples/selfcontained/external
go test -tags leanbridge ./...
```

On Linux this selects the `leanbridge && linux` test. The external-module tagged
test passes with the public facade, supported resolver/exporter/runner behavior,
and pinned Lean toolchain; the result is limited to ExternalThresholdReached.

## Fail-closed behavior and scope

Invalid or nil test/binding inputs, missing or malformed hashes, source/spec/
implementation/manifest mismatches, ambiguous functions, unsupported SSA or domains,
missing tools, runner/IO/backend errors, weak results, invalid axiom reports, and
cleanup failures all return `Unsupported` with an error wrapping `ErrUnsupported`.
They return no structured evidence and never skip the selected verification or fall
back to TT, synthetic/self-rooted proofs, external application code, or a persistent
registry.

The two app-owned examples are self-contained within this repository and require
no external application repository. `examples/selfcontained/restartcap`
(`RestartCapReached`) is a relocated fixed internal compatibility binding, not a
newly app-owned example; its internal specification/binding must remain passing
and no second specification is created for the same property. Future entrypoint
shapes are outside this slice, and the entrypoint scope is deliberate:
whole-application/CLI verification and RestartCap specification re-ownership are
explicitly out of scope.
