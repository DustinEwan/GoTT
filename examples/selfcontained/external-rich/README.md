# External rich consumer example

This directory is a separate Go module (`example.com/gott-external-rich`) that
owns a pure Go entrypoint and an app-owned multi-file Lean model bundle. It
exercises an outside-module consumer through the public
`github.com/DustinEwan/GoTT/leanbridge` API.

## Go entrypoint

Package: `example.com/gott-external-rich` (package `externalrich`)

```go
type Quota struct {
    Used  int
    Limit int
    Burst bool
}

func QuotaAllows(tier string, quota Quota, request int) bool
```

`QuotaAllows` is pure: early returns reject non-positive requests/limits and
overused quotas, `scale` is always allowed, `team` uses headroom plus burst
allowance of 5 when `Burst` is true, and `free` allows only a single request
while headroom is positive. `app_test.go` contains direct Go tests.

`go.mod` uses a local development replacement for repository testing:

```go
module example.com/gott-external-rich

require github.com/DustinEwan/GoTT v0.0.0

replace github.com/DustinEwan/GoTT => ../../..
```

## App-owned Lean model, specification, and proof

The bundle root is `gottspec/`:

| File | Module | Contents |
| --- | --- | --- |
| `gottspec/model/Base.lean` | `model.Base` | `burstAllowance`, `requestPositive`, `requestPositive_iff` |
| `gottspec/model/Quota.lean` | `model.Quota` | imports `model.Base`; `Quota`, `headroom`, `allows`, `allows_rejects_zero_request` |
| `gottspec/model/Properties.lean` | `model.Properties` | imports `model.Base` and `model.Quota`; reuses `burstAllowance_eq` in `burst_allowance_value`, `allows_rejects_zero_request` in `zero_request_denied`, plus `scale_allows_when_positive`, `team_allows_within_headroom`, and `free_allows_single_request` |
| `gottspec/GoTTAppSpec.lean` | `GoTTAppSpec` | `toModel`, universal `domain`, concrete `domainWitness`, `specification` |
| `gottspec/GoTTAppSpecProof.lean` | `GoTTAppSpecProof` | `proof` equating generated implementation and app specification |

The model is independent of generated implementation modules and uses real Lean
imports; `specs.go` embeds the exact module files with `//go:embed` and pins
their SHA-256 digests. `verify_test.go` asserts the embedded bytes match the
pinned digests, supplies the embedded modules and pinned digests in the binding,
checks evidence bytes/digests, and invokes the public bundle API.

## Domain and partiality assumptions

The model uses `GoTT.Runtime.GoInt64` wrapping operations and byte-faithful
`GoString` equality, so `QuotaAllows` is total over all inputs and
`GoTTAppSpec.domain` is `True`. All comparisons/arithmetic match signed-64-bit
Go `int` semantics (`strconv.IntSize == 64`). Unknown tier strings follow the
model's default denial path in both Go and the model.

## Verification test

`verify_test.go` builds bindings from the embedded modules in `specs.go`, calls
`leanbridge.VerifySpecBundleWithEvidence`, requires
`LeanImplementationLevel`, and checks the evidence spec ID, generated
entrypoint, exact module bytes/digests, closure/axiom completeness, and pinned
Lean toolchain identity.

```sh
(cd examples/selfcontained/external-rich && go test . -run VerifySpecBundle -count=1)
```
