// Package leanbundle implements the S0 Lean 4.37.0 multi-module bundle spike
// for GoTT's generalized application-verification pipeline.
//
// The package has no Lake, network, or filesystem-import dependencies. It
// treats Lean modules as exact immutable entries:
//
//	Module{Name, Source bytes, SHA256}
//
// and compiles them only inside a private temporary workspace using a pinned
// Lean toolchain.
//
// # Workspace module roles
//
// The generalized pipeline reserves these generated module roles:
//
//	GoTTRuntime                     runtime library (GoTT.Runtime)
//	GoTTGenerated.Types             generated input/output types
//	GoTTGenerated.Implementation    generated implementation entrypoint
//	GoTTGenerated.SpecPhaseCheck    generated specification-phase provenance check
//	GoTTAppSpec                     app-owned domain/specification
//	GoTTAppSpecProof                app-owned proof theorem
//	GoTTCheck                       generated proof/witness contract check
//
// The app-owned module names are GoTTAppSpec and GoTTAppSpecProof. Generated
// modules may use submodules beneath GoTTRuntime, GoTTGenerated.Types, and
// GoTTGenerated.Implementation. Application bundles may not define any
// reserved generated module name, preventing a caller module from shadowing a
// generated module.
//
// # Bundle validation
//
// NewBundle validates every module before it is written anywhere:
//
//   - Lean module names are ASCII dot-separated identifier components. This
//     conservative grammar maps one-to-one to safe workspace-relative paths
//     and rejects slashes, backslashes, NUL, leading/trailing dots, and empty
//     or parent components.
//   - Source must be valid UTF-8 without NUL or carriage returns, and its
//     SHA-256 must exactly match the entry.
//   - A conservative lexer removes nested block comments and line comments,
//     rejects all Lean string and character literals (including raw and
//     interpolated forms), and rejects forbidden constructs: axiom,
//     sorry/sorryAx/admit, unsafe, native_decide, skipKernelTC,
//     implemented_by, extern, partial, initialization/custom-elaborator/macro
//     commands, and every # command. Normal tactics and options such as
//     maxHeartbeats, simp, by_cases, and omega are allowed. Rejecting all
//     literals avoids raw-string/interpolation lexer desynchronization and
//     prevents compile-time command execution through hidden #eval or meta
//     constructs; supported app models use explicit byte lists instead.
//   - Imports are acyclic and confined to bundle modules, an explicit
//     allowlist of Lean core/prelude modules under Init, and the fixed
//     generated module roles permitted for each app module role (model, spec,
//     or proof). Lean meta modules (Lean.*, Lake.*, Init.Meta.*) and
//     unsafe/system modules (Init.System.*) are rejected. An app bundle containing GoTTAppSpec must not let the
//     transitive import closure of GoTTAppSpec reach GoTTGenerated.Implementation,
//     GoTTAppSpecProof, or GoTTCheck; this mechanically preserves independent
//     specification compilation.
//
// # Compilation
//
// A Workspace writes and compiles modules in deterministic topological order
// in a private 0700 temporary directory. Each module is compiled with:
//
//	lean -R <workspace-root> -o <workspace-root>/<Module>.olean <workspace-root>/<Module>.lean
//
// The child environment is isolated and contains only ELAN_HOME,
// ELAN_TOOLCHAIN=leanprover/lean4:v4.37.0, LEAN_PATH=<workspace-root>, and
// PWD=<workspace-root>. No caller environment variables or source paths are
// passed to Lean. Before the first compilation, `lean --version` must exactly
// report Lean 4.37.0. A successful module compilation must produce exactly
// the expected non-empty .olean and no stdout, stderr, extra files, extra
// directories, or symlinks. Close removes the workspace and verifies the
// pathname is gone.
//
// Command is an injected Runner seam. Production integration can supply an
// identity-bound process runner; Command.WorkspaceRoot identifies the
// private workspace root that such a runner can remap to an inherited
// directory descriptor (for example /proc/self/fd/N).
//
// # Contract and non-vacuity
//
// ContractModule generates GoTTCheck. It type-checks the exact proof type:
//
//	forall inputs, GoTTAppSpec.domain inputs ->
//	  GoTTGenerated.Implementation.<entry> inputs =
//	    GoTT.Runtime.Outcome.ok (GoTTAppSpec.specification inputs)
//
// and checks the non-vacuity witness:
//
//	{ x // GoTTAppSpec.domain x }
//
// against GoTTAppSpec.domainWitness. A wrong proof type or an empty domain
// (no inhabitant of the subtype) therefore fails elaboration. Before the
// implementation or proof modules compile, RunCheck compiles
// GoTTGenerated.SpecPhaseCheck against only the independently compiled
// specification closure, requiring GoTTAppSpec.domain, domainWitness, and
// specification to already exist there; proof-phase modules cannot supply
// these declarations.
//
// # Axiom audit
//
// Workspace.AuditAxioms creates an import-only module (all compiled module
// imports followed by one #print axioms command per closure declaration) and
// runs it through `lean --stdin`. ParseAxiomReport accepts only Lean's exact
// report lines in closure order, rejects missing/extra/duplicate/reordered
// declarations, rejects malformed reports, rejects sorryAx, and rejects every
// axiom outside the fixed allowlist [propext, Classical.choice, Quot.sound].
// The parser and allowlist are exported for later integration.
//
// # Lean 4.37.0 findings and limitations
//
// Observed with leanprover/lean4:v4.37.0 on linux/amd64:
//
//   - Lean requires the input .lean path to be contained in the -R root. With
//     no -R, the root is the process working directory, so compiling an
//     absolute source path from another directory fails with "input file ...
//     must be contained in root directory". Passing -R <workspace> works with
//     absolute source and -o paths.
//   - Imports resolve from LEAN_PATH; Lean's own prelude/library path is
//     discovered relative to the lean executable and does not need to be
//     added to LEAN_PATH. Module search paths are directory roots, not
//     individual .olean paths.
//   - `lean <file.lean>` without -o does not create an .olean; `lean --stdin`
//     with LEAN_PATH resolves imports and prints #print axioms reports without
//     creating artifacts.
//   - Descriptor paths work for multi-module compilation when the directory
//     fd is inherited by the child: a root of /proc/self/fd/N works in -R,
//     nested source/-o paths, LEAN_PATH, and --stdin. This package's
//     DirectRunner uses ordinary workspace pathnames; an identity-bound
//     runner may remap Command.WorkspaceRoot to a descriptor path, but it must
//     also inherit a directory handle and validate it itself.
//   - Lean emits unused-variable warnings to stderr; because this package
//     rejects non-empty stderr, app modules must avoid elaboration warnings.
//   - This is a spike: the lexer is intentionally conservative but is not a
//     complete Lean parser, and DirectRunner does not bind the executable or
//     workspace by descriptor identity. Production integration must use the
//     injected Runner boundary for identity binding.
package leanbundle
