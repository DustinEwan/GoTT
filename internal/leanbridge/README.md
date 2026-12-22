# `internal/leanbridge`

This package implements GoTT's standalone extraction, binding, ephemeral Lean
manifest, pinned Lean runner, evidence, and axiom-audit machinery. The public
import path for application tests is:

```text
github.com/DustinEwan/GoTT/leanbridge
```

## App-owned binding

An application supplies one spec ID, the exact embedded Lean source string, and
the SHA-256 of those bytes. The binding does not name a source file, a registry,
or a caller-supplied proof. Resolution supplies the function, exact Go source,
validated SSA shape, and explicit signed 64-bit domain.

The ephemeral session creates the implementation and specification declarations,
compiles them with the pinned Lean toolchain, audits the resulting axioms, and
removes temporary files on every path. Only `LeanImplementationLevel` is public
success. Weaker or unknown results and every error become `Unsupported` with no
evidence.

## Fixed standalone binding

`examples/selfcontained/restartcap` (`RestartCapReached`) is a relocated fixed
internal compatibility slice, not a newly app-owned self-contained example. It
retains a fixed internal compatibility binding; its source, canonical IR,
specification, and implementation hashes are pinned in Go, and its internal
binding must remain passing. No second specification is created for the same
property. The binding is resolved afresh in each test; it is not a persistent
registry or an external proof source.

## Supported shape and tools

The runner accepts only the reviewed signed-Int64 `>=` shape described in
`docs/design/lean-bridge.md`. Real verification requires Linux identity-bound
process support and the pinned Lean 4.37.0 toolchain. Unsupported platforms and
missing prerequisites fail closed rather than selecting a fallback.

## Tests

```sh
go test ./internal/leanbridge -count=1
go test -tags leanbridge ./internal/leanbridge \
  -run '^TestVerifySpecRealRestartCapReached$' -count=1
go test -tags leanbridge ./examples/selfcontained/backoff -count=1
```

The external consumer module has its own test command; see
`docs/examples/self-contained.md`.
