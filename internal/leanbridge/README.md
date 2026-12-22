# `internal/leanbridge`

This package implements GoTT's standalone extraction orchestration, generalized
binding, ephemeral Lean bundle verification, pinned runner integration,
evidence authentication, and legacy fixed compatibility binding. The public
import path for application tests is:

```text
github.com/DustinEwan/GoTT/leanbridge
```

## App-owned bundle binding

An application supplies one `GeneralSpecBinding` with:

- a non-empty specification ID;
- one or more app-owned Lean modules (`Name`, exact `Source`, lowercase
  SHA-256 digest), including a model (possibly multi-file imports),
  `GoTTAppSpec` (`domain`, `domainWitness`, `specification`), and
  `GoTTAppSpecProof.proof`.

The binding never names a source file, a global registry key, a generated
implementation, or a caller-supplied expected result. Function resolution
supplies the entrypoint and exact Go source; semantic extraction and lowering
generate `GoTTGenerated.Types` and `GoTTGenerated.Implementation` in an
ephemeral workspace. Bundle validation rejects duplicate/cyclic/missing modules,
source/digest mismatches, and any import or alias of
`GoTTGenerated.Implementation` from `GoTTAppSpec` or its imported model
closure (imports of `GoTTGenerated.Types` and `GoTTRuntime` value types are
allowed in that closure). A generated specification-phase shape check then
requires `GoTTAppSpec.domain`, `domainWitness`, and `specification` to exist in
that independent closure before the implementation or proof modules compile,
preventing proof-phase declaration injection. The proof module imports the
generated implementation to state and prove the equality contract.

`VerifyGeneralSpecBundle` creates the private ephemeral workspace, compiles the
bundle with pinned Lean 4.37.0, checks the domain/witness/specification/proof
contract, audits every closure declaration's axioms, and cleans up on every
path. Only `LeanImplementationLevel` is success; every error or weaker result
fails closed. `ReauthenticateGeneralEvidence` recomputes and validates evidence
against the current function/binding/toolchain/workspace/axiom boundary before
the public facade exposes it.

## Semantic pipeline packages

- `internal/gosem`: Go source/type loading and canonical semantic IR
  extraction; rejects unsupported shapes and derives structural loop fuel and
  recursion metadata.
- `internal/leanruntime`: embedded pinned `GoTTRuntime.lean` bytes and hash.
- `internal/leanlower`: deterministic `GoTTGenerated.Types` /
  `GoTTGenerated.Implementation` lowering and metadata validation.
- `internal/leanbundle`: module graph validation, ephemeral workspace/manifest/
  contract generation, pinned Lean runner, compile/contract/axiom audit, and
  cleanup.

## Legacy fixed binding

`VerifySpecWithBinding` / `ValidateAppEntrypointEvidence` remain for the
original single-file signed-Int64 threshold/backoff specs and the relocated
`examples/selfcontained/restartcap` (`RestartCapReached`) compatibility slice.
The RestartCap fixture keeps fixed pinned hashes/specification and must remain
passing; no second specification is created for the same property. It is
resolved afresh in each test, not a persistent registry.

## Supported tools and fail-closed behavior

Real verification requires Linux identity-bound process support and the pinned
Lean 4.37.0 toolchain. Unsupported platforms, missing tools, malformed IR,
unsupported constructs, invalid bindings, tamper mismatches, forbidden axioms,
contract failures, and cleanup failures all fail closed. Internal failures are
converted by the public facade to `Unsupported`, zero evidence, and an error
wrapping `ErrUnsupported`.

## Tests

```sh
go test ./internal/leanbridge ./internal/gosem ./internal/leanlower \
  ./internal/leanbundle ./leanbridge -count=1
go test -tags leanbridge ./internal/leanbridge \
  -run '^TestVerifySpecRealRestartCapReached$' -count=1
go test -tags leanbridge ./examples/selfcontained/backoff -count=1
```

Generalized bundle/evidence tamper tests are in
`internal/leanbridge/general_test.go` and `leanbridge/spec_bundle_test.go`.
