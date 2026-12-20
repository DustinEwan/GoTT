# GoTT

GoTT aims to verify properties of Go programs through a typed-theory (TT) workflow: load Go source and type information, extract an SSA representation, translate supported entrypoints and control/data flow into a GoTT typed IR, and check proof obligations with a Go-native TT checker. The intended user-facing verification workflow is ordinary `go test`, without a plugin or daemon.

## Status

GoTT is currently at the design stage. The repository contains only the initial module scaffold; the SSA frontend, typed IR, TT checker, proof terms, and proof slices are not implemented.

**No implementation-level verification is claimed yet.** No Go program properties have been proved or verified, and no SSA-to-TT translation or whole-program verification result is claimed.
