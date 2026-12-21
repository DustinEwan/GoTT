# Task/todo application and claim contract

> **Status: contract frozen.** This opening status block is informational only; current implementation evidence and per-entrypoint classifications are in the [README](../../README.md) and [proof roadmap](../design/proof-roadmap.md). Sections 1–6 retain the frozen requirements, TCB, exclusions, and non-claims; they do not authorize a whole-application, whole-program, or general Go verification claim.

## 1. Runnable application contract

The target application is a standard-library-only Go task/todo CLI. From the repository root it must be runnable as:

```sh
go run ./cmd/todo
```

It must not require a plugin, daemon, LSP server, separate verification service, or new dependency. The CLI and store use the caller-selected JSON state file; the concrete adapter interface shall use `-state <path>` before the command, for example:

```sh
go run ./cmd/todo -state /tmp/todo.json add "Buy milk"
go run ./cmd/todo -state /tmp/todo.json list
go run ./cmd/todo -state /tmp/todo.json toggle <id>
go run ./cmd/todo -state /tmp/todo.json reset <id>
go run ./cmd/todo -state /tmp/todo.json clear
```

Tests must select a temporary state-file path explicitly and must not rely on user data. The state-file option, command parsing, JSON encoding, filesystem operations, and process I/O are application-adapter behavior, not part of the formal pure-entrypoint claims below.

### Commands

| Command | Required application behavior |
| --- | --- |
| `add <title>` | Append a task with a stable ID, the supplied string title, and `done=false`; persist the state. |
| `list` | Print the current tasks, including their IDs, string titles, and Boolean `done` flags. |
| `toggle <id>` | For the addressed task, apply the pure `Next` transition used by `toggle` and persist the resulting state. |
| `reset <id>` | For the addressed task, apply the pure `Reset` transition used by `reset` and persist the resulting state. |
| `clear` | Remove all tasks and persist the resulting state. |

The command adapter must call the real production `Next` and `Reset` functions for the `toggle` and `reset` paths. For those command transitions the toggle/reset input is `true`; the pure functions are nevertheless specified and tested for all four Boolean input pairs, including the no-op and sensitivity cases.

Direct behavioral tests using temporary state files are required for **all** commands: `add`, `list`, `toggle`, `reset`, and `clear`. Those tests must include persistence round trips—save/reload state and verify the resulting tasks and completion flags through the real command paths. Missing IDs, malformed JSON, and filesystem or process errors must be handled and covered by direct behavioral tests; their error text, exit status, and recovery behavior are not formally verified. Every one of these command tests is **direct behavioral evidence only for unverified application code**, not GoTT verification, SSA-to-TT refinement, or a whole-application proof.

### JSON state model

The selected file contains a JSON document with a `tasks` collection. Each task has the application-level fields `id`, `title`, and `done`:

```json
{
  "tasks": [
    {
      "id": "task-1",
      "title": "Buy milk",
      "done": false
    }
  ]
}
```

- `id` is a stable task identifier across state-file reloads and completion transitions; it does not change when `done` changes. The ID encoding and task ordering are adapter concerns, not additional formal claims.
- `title` is a JSON string.
- `done` is a JSON Boolean (`true` or `false`), not a string or number.
- `add` allocates the ID and initializes `done` to `false`; `toggle` and `reset` address an existing ID; `clear` removes the collection's tasks.

The Go representation of strings, task structs, and task collections is deliberately outside the supported GoTT refinement subset. The JSON schema is an application contract, not a claim that GoTT verifies those types or operations.

## 2. Pure core and exact truth properties

The pure core is intended for package path `github.com/DustinEwan/GoTT/examples/todo`, in `examples/todo/core.go`, with these exact entrypoints:

```go
func Next(done, toggle bool) bool
func Reset(done, reset bool) bool
```

Both signatures have the extracted form `(Bool, Bool) -> Bool`. The following properties are exact and quantified over **all** inputs in `{false, true}`; `if` denotes the Boolean conditional and `!` denotes Boolean negation.

| Proof ID | Entrypoint | Exact property | Application use |
| --- | --- | --- | --- |
| `GoTT-TODO-NEXT-001` | `Next(done, toggle)` | `Next(done,toggle) == (if toggle then !done else done)` for every `(done,toggle)` pair | Per-task completion transition used by `toggle` |
| `GoTT-TODO-RESET-001` | `Reset(done, reset)` | `Reset(done,reset) == (if reset then false else done)` for every `(done,reset)` pair | Per-task reset transition used by `reset` |

The exhaustive expected tables are part of the contract:

| `done` | `toggle` | `Next(done,toggle)` |
| --- | --- | --- |
| `false` | `false` | `false` |
| `false` | `true` | `true` |
| `true` | `false` | `true` |
| `true` | `true` | `false` |

| `done` | `reset` | `Reset(done,reset)` |
| --- | --- | --- |
| `false` | `false` | `false` |
| `false` | `true` | `false` |
| `true` | `false` | `true` |
| `true` | `true` | `false` |

Thus `Next(done,false) == done`, `Next(done,true) == !done`, `Reset(done,false) == done`, and `Reset(done,true) == false`. Direct Go tests must execute the real production functions against independent literal expected tables, including no-op and toggling/resetting sensitivity controls. Direct execution and `tt.Eval` are **post-check test oracles only**; they are not substitutes for static proof checking or production properties.

## 3. Supported subset for the pure claims

The only entrypoints in the pure-claim scope are the two pinned functions above. The supported refinement subset is limited to:

- a pure, single-function, acyclic Boolean CFG with Boolean parameters, constants, and values, and exactly one Boolean result;
- the supported Boolean operations `And`, `Or`, `Xor`, `Not`, `Eq`, and `Ne`;
- jumps, ordered two-way branches (true successor first, false successor second), returns, and path-specific phi nodes;
- entry-reachable blocks, complete value coverage, and complete path-specific mappings, with a unique correct predecessor input for each phi path.

The intended source constructs for `Next` and `Reset` are Boolean parameters/constants, conditionals, negation where required, branches/jumps/phis, and returns. Actual extracted SSA must be characterized before any refinement claim; this document does not prescribe or assume an SSA shape. Unsupported or malformed constructs must fail closed rather than be approximated or skipped. A blank `_` source parameter is unsupported; a metadata-free synthetic IR artifact is not production evidence.

No general strings, structs with fields, slices, maps, integer arithmetic or overflow semantics, general calls, methods, generics, variadic functions, concurrency, networking, or `unsafe` semantics are added to this subset. Cyclic SSA, general loops, general branch/phi programs, arbitrary Go, and whole-program or call-closure verification are outside scope.

## 4. Evidence and classification contract

Before either proof ID can be reported as verified, the implementation slices must provide:

1. real production `Next` and `Reset` functions with exhaustive direct Go tests against the tables above;
2. actual SSA extraction and identity records for both functions, including package/name/ID, signature, source positions, source hash, values, blocks, successors, phis, and returns;
3. **production properties that are structurally independent expected TT terms with explicit Boolean case certificates checked by `tt.CheckProof`**. `mapping.Root.Term` plus `ProofRefl`, or any other self-referential substitute, is forbidden as a production property. `tt.Eval` and direct Go tests are only post-check oracles and never replace proof checking;
4. source-backed refinement checks binding parameters by source position and signature order, pinning the exact reachable CFG and mappings, and rejecting source, identity, signature, CFG, mapping, property, or proof tampering without generic or synthetic fallback.

The TT proof tests must include positive cases and negative tests for changed expected results, missing cases, duplicate cases, altered leaves, and malformed certificates. Source/identity/CFG/mapping/property/proof tamper tests are also required, including comment-only source drift, changed source hashes, altered identity or signature, swapped parameter bindings, changed CFG/phi/successor, incomplete mappings, substituted expected terms, and altered proofs. **Each negative or tamper test must fail for its intended reason**, not merely fail with an arbitrary error.

The actual SHA-256 of `examples/todo/core.go` must be recorded after the core is implemented; S1 does not invent a digest. Source hashes are staleness/consistency pins, not correctness or authentication proofs.

The **only permitted final formal classification** for these entrypoints is **implementation-level**, and only for the exact pinned source, signature, CFG, mappings, independent TT proof, and stated TCB of each individual function. There is no whole-application or whole-program classification. Until that evidence exists, the todo proof status is not started or in progress; no proof ID in this document is itself evidence of a passing proof.

## 5. Trusted computing base (TCB)

Each implementation-level claim is relative to the following TCB:

- the Go toolchain and test harness used to build and execute the real production functions;
- `go/packages`, `go/types`, and the pinned `x/tools` SSA builder/extractor;
- GoTT's `internal/ir` and `internal/ssaextract` extraction, translation, and refinement rules, including source/entrypoint identity, source-hash, exact-CFG, parameter-binding, mapping, and fail-closed checks;
- TT terms and the Go-native `tt.CheckProof` checker, plus the independent expected terms and certificates in `internal/proofs/todo`;
- the pinned source bytes/hash, proof artifacts, and tests that exercise required rejection of missing, malformed, stale, or tampered artifacts.

The TT evaluator may be used only as a post-check test oracle after static proof checking; it is not the production proof mechanism. Direct Go tests are likewise post-check oracles only. The CLI, JSON store, filesystem, collections, and process I/O are not covered by this formal TCB or claim. Passing tests do not prove the TCB components themselves correct.

## 6. Explicit exclusions and non-claims

The following are **direct behavioral tests or unverified application code**, never whole-app verified:

- CLI command parsing and dispatch, caller selection of the state file, OS arguments, stdout/stderr, exit statuses, and other process I/O;
- JSON serialization/deserialization, persistence, filesystem access, malformed-state handling, and persistence round trips;
- multiple-task collections, ID allocation/lookup, append/list/clear collection operations, ordering, concurrency, and networking;
- command behavior generally, including `add`, `list`, `toggle`, `reset`, and `clear`, and any composition of the pure functions with the adapter.

The required direct behavioral tests for `add`, `list`, `toggle`, `reset`, and `clear`, including temporary-state persistence round trips, are supporting direct behavioral evidence only. They do not establish SSA-to-TT refinement, an implementation-level application proof, or a whole-application/whole-program result.

In addition, there is no claim for arbitrary Go, general pure interprocedural calls or call closure, general arithmetic/integer overflow, loops or cyclic SSA refinement, general branch/phi behavior, runtime termination, or verification of unexamined reachable code. No plugin, daemon, LSP server, separate verification service, or new dependency is part of this contract.

Do not broadly refactor existing Guard/FSM/Branch proofs or replace their independent certificates with self-referential root/reflexivity properties. Do not generalize the branch-specific textual fixture loader; use the application specification and source-backed proof artifacts instead unless a separate requirement is approved. Do not use `tt.Eval` or direct Go tests as a substitute for proof checking.
