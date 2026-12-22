# Strategy example

This is a self-contained GoTT driver example for a receiver method checked
through its method expression. The Go implementation, Lean model,
specification, and proof are app-owned; GoTT owns extraction, lowering, runtime
semantics, and the verification check.

## Go entrypoint

Package: `github.com/DustinEwan/GoTT/examples/selfcontained/strategy`

```go
type Config struct {
    Limit  int
    Strict bool
    Label  string
}

func (c Config) Decide(attempts int, tag string) bool
```

The verification target is the method expression `strategy.Config.Decide`,
which treats the receiver as the first explicit parameter (`Config`, `int`,
`string`). The function is pure: it reads no package globals, performs no I/O,
and only branches/returns booleans using signed-64-bit arithmetic
(`remaining := c.Limit - attempts`), a `switch`, short-circuit conditions, and
early returns.

Direct Go tests in `app_test.go` exercise receiver calls; the public
verification test is `TestConfigDecide_VerifySpecBundle` in `verify_test.go`.

## App-owned Lean model, specification, and proof

- `gottspec/model/StrategyModel.lean` defines `StrategyModel.Config` over
  `GoTT.Runtime.GoInt64` / `GoString`, the total reference `decide`, universal
  `inDomain`, and axiom-free model properties
  (`decide_rejects_negative`, `decide_accepts_unlabelled_relaxed`).
- `gottspec/GoTTAppSpec.lean` maps generated `GoTTGenerated.Types.StrategyConfig`
  values to the model with a small explicit `toModel` conversion, defines
  `domain := StrategyModel.inDomain`, provides a concrete `domainWitness`, and
  defines `specification`.
- `gottspec/GoTTAppSpecProof.lean` proves
  `GoTTAppSpecProof.proof : ∀ inputs, domain inputs ->
  Implementation inputs = Outcome.ok (specification inputs)`.

The model uses runtime signed-64-bit wrapping and byte-faithful string
operations, so the proof covers all generated input values; `domain` is `True`
because the predicate is total. Go `int` is assumed signed 64-bit
(`strconv.IntSize == 64`).

## Verification test

`specs.go` embeds the exact Lean modules with `//go:embed` and pins their
SHA-256 digests. `verify_test.go` asserts the embedded bytes match those pins,
builds bindings from the embedded modules and pinned digests, calls
`leanbridge.VerifySpecBundleWithEvidence`, requires `LeanImplementationLevel`,
and checks the evidence spec ID, generated entrypoint, exact module
names/sources/SHA-256 digests, and axiom report for
`GoTTAppSpecProof.proof`.

```sh
go test ./examples/selfcontained/strategy -run VerifySpecBundle -count=1
```
