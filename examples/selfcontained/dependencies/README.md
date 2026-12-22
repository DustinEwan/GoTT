# Dependencies example

This is a self-contained GoTT driver example for a rich pure predicate over
structs, a named string type, pointer options, slices, `strings` helpers, range
loops, early returns, and same-package helper calls. The Go implementation and
Lean model/specification/proof are app-owned; GoTT owns extraction, lowering,
runtime semantics, and verification.

## Go entrypoint

Package: `github.com/DustinEwan/GoTT/examples/selfcontained/dependencies`

```go
type Status string // pending, active, blocked, done

type Owner struct {
    Name   string
    Active bool
    Level  *int
}

type Task struct {
    ID        string
    Status    Status
    DependsOn []string
    Owner     *Owner
}

func DependenciesSatisfied(tasks []Task, task Task) bool
```

The pure helper closure includes `normalizedID` (`strings.TrimSpace`),
`ownerApproved` (nil check and read-only dereference of `Level`), `taskReady`
(named status check plus owner helper), and `dependencyReady` (single range
loop using `strings.EqualFold`, short-circuit conditions, early returns).
`DependenciesSatisfied` iterates `task.DependsOn` and calls
`dependencyReady`. `app_test.go` covers representative direct cases.

## App-owned Lean model, specification, and proof

- `gottspec/model/DependenciesModel.lean` uses `GoTT.Runtime` value types for
  `Owner`, `Task`, `Status`, slices/options, defines the explicit `asciiString`/
  `taskASCII`/`tasksASCII` domain predicates for the ASCII-only string helpers,
  and defines independent `normalizedID`/`equalFold` runtime-based helper logic
  plus `dependencyLoop`, `dependenciesLoop`, `dependenciesSatisfied`, and
  corresponding `*Safe` partiality predicates. Axiom-free model properties cover
  empty dependencies, active-without-level approval, and done/task readiness.
- `gottspec/GoTTAppSpec.lean` converts generated `GoTTGenerated.Types` structs
  with small explicit `toOwner`/`toTask`/`mapTasks` functions, sets `domain` to
  the conjunction of `tasksASCII`, `taskASCII`, and
  `dependenciesSatisfiedSafe (mapTasks ...) ...`, supplies a concrete
  `domainWitness` (empty task list/task), and defines `specification`.
- `gottspec/GoTTAppSpecProof.lean` proves `GoTTAppSpecProof.proof` equating the
  generated helper-closure implementation with the model specification on
  `domain`.

## Domain and partiality assumptions

- `GoTTAppSpec.domain` conjoins the explicit ASCII string-domain predicates
  (`tasksASCII`/`taskASCII`, requiring every byte of every generated task ID,
  status, dependency, and owner name to be below 128) with the structural
  partiality/safety predicate for loop fuel/indexing, recursive/helper safety,
  and slice access. It is inhabited by the concrete empty witness.
- The Lean model and generated implementation use GoTT's byte-faithful runtime
  operations. The runtime's `trimSpace`/`equalFold` implement ASCII whitespace
  and ASCII case folding only; the domain's ASCII predicates state the semantic
  assumption where Go's Unicode `strings` behavior must agree with the model.
  Outside ASCII, the proof is not a claim about Go's Unicode tables.
- Pointers are read-only, so no pointer aliasing or mutation is observed.
  `Status` is compared by exact bytes to `"done"`; invalid enum strings are
  handled defensively and do not cause a panic.
- Go `int` is assumed signed 64-bit (`strconv.IntSize == 64`), matching
  `GoTT.Runtime.GoInt64` wrapping arithmetic.

## Verification test

`specs.go` embeds the exact Lean modules with `//go:embed` and pins their
SHA-256 digests. `verify_test.go` asserts the embedded bytes match those pinned
digests, calls `leanbridge.VerifySpecBundleWithEvidence` with bindings built
from those embedded modules, requires `LeanImplementationLevel`, and checks the
evidence spec ID, entrypoint, exact module bytes/digests, and
`GoTTAppSpecProof.proof` axiom report.

```sh
go test ./examples/selfcontained/dependencies -run VerifySpecBundle -count=1
```
