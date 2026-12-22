# GoTT Lean bridge architecture

## Objective

GoTT verifies a selected application implementation entrypoint during `go test`.
The application owns its Lean specification and proof. GoTT owns source/SSA
extraction, authenticated binding, temporary Lean generation, execution, result
handling, evidence, and axiom auditing.

## Data flow

1. **Resolve one function.** `ResolveFunction` accepts one function value and
   returns its package, name, exact Go source, and extracted SSA.
2. **Validate the shape.** The supported shape is one signed 64-bit `int`
   parameter, one constant, one `OpGeq` with the parameter on the left and the
   constant on the right, a Boolean result, and a final return. Other blocks,
   operations, coercions, signatures, or successors fail closed.
3. **Authenticate the app binding.** The spec ID, exact embedded Lean bytes, and
   SHA-256 are checked. The semantic domain is derived from validated app
   metadata and the exact signature, with both signed Int64 bounds explicit.
4. **Create an ephemeral manifest.** GoTT generates a private temporary module
   containing the implementation, specification, and proof. The generated module
   is not checked into the repository and is removed on every exit path.
5. **Compile and audit.** The pinned Lean compiler builds the implementation,
   specification, and proof before a separate import-only `#print axioms` audit.
   The allowed standard axioms are recorded; `sorryAx` and unknown axioms fail.
6. **Return evidence.** The internal evidence includes source/spec/implementation
   and combined-source hashes, domain and lowering metadata, manifest and
   executable hashes, toolchain, cleanup, audit output, closure, and TCB fields.

## Fixed and app-owned bindings

The relocated `examples/selfcontained/restartcap` slice (`RestartCapReached`)
retains a fixed internal binding with pinned source, canonical-IR,
specification, and implementation hashes; it is a preserved compatibility slice,
not a newly app-owned self-contained example, and no second specification is
created for the same property. The two new app-owned self-contained examples
(`BackoffReady` and the external-module `ExternalThresholdReached`) use the
public `SpecBinding` API and carry their own embedded Lean specification.
Binder, session, runner, and evidence types are internal; the public facade
exposes only the required API and result types.

## Result and failure contract

Only `LeanImplementationLevel` with nil error and authenticated evidence is
success. Every backend error, weaker or unknown result, invalid evidence, or
cleanup failure returns `Unsupported`, an error wrapping `ErrUnsupported`, and
zero evidence. There is no TT, synthetic-proof, persistent-manifest, or external
application fallback.

## External consumer module

`examples/selfcontained/external` imports the public package through its own
`go.mod` and `replace` directive. It proves that public import and source
resolution work outside the root module. Its tagged test is run explicitly from
that module directory.

## Trust boundary

A passing test covers the named entrypoint, exact source/domain pins, supported
lowering, pinned Lean toolchain, generated closure, and audited axioms. It does
not establish arbitrary Go or whole-program verification. New entrypoint shapes
require a separately reviewed lowering and proof contract.
