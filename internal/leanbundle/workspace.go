package leanbundle

import (
	"bytes"
	"context"
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"
)

const defaultCommandTimeout = 30 * time.Second

// Options configures a private Lean workspace. A zero Toolchain discovers the
// host toolchain through DiscoverHostToolchain; a nil Runner uses
// DirectRunner. TempParent defaults to os.TempDir().
type Options struct {
	TempParent string
	Toolchain  Toolchain
	Runner     Runner
	Timeout    time.Duration
}

// CompileResult reports the deterministic compilation order of a one-shot
// CompileBundle call.
type CompileResult struct {
	CompileOrder []string
}

func normalizeOptions(options Options) (Options, error) {
	if options.Runner == nil {
		options.Runner = DirectRunner{}
	}
	if options.Timeout == 0 {
		options.Timeout = defaultCommandTimeout
	}
	if options.Timeout < 0 {
		return Options{}, fmt.Errorf("command timeout must not be negative")
	}
	if options.Toolchain.LeanPath == "" && options.Toolchain.ELANHome == "" {
		discovered, err := DiscoverHostToolchain()
		if err != nil {
			return Options{}, fmt.Errorf("discover pinned Lean toolchain: %w", err)
		}
		options.Toolchain = discovered
	} else if err := options.Toolchain.Validate(); err != nil {
		return Options{}, fmt.Errorf("validate Lean toolchain: %w", err)
	}
	tempParent := options.TempParent
	if tempParent == "" {
		tempParent = os.TempDir()
	}
	if err := validateAbsolutePath(tempParent, "temporary workspace parent"); err != nil {
		return Options{}, err
	}
	resolvedParent, err := filepath.EvalSymlinks(tempParent)
	if err != nil {
		return Options{}, fmt.Errorf("resolve temporary workspace parent %q: %w", tempParent, err)
	}
	info, err := os.Lstat(resolvedParent)
	if err != nil {
		return Options{}, fmt.Errorf("inspect temporary workspace parent %q: %w", resolvedParent, err)
	}
	if !info.IsDir() {
		return Options{}, fmt.Errorf("temporary workspace parent %q is not a directory", resolvedParent)
	}
	options.TempParent = resolvedParent
	return options, nil
}

// Workspace is a private temporary compilation workspace. It is not safe for
// concurrent use. Close must be called to remove every created path.
type Workspace struct {
	options        Options
	root           string
	modules        map[string]Module
	imports        map[string][]string
	compiled       map[string]bool
	order          []string
	versionChecked bool
	closed         bool
	failed         bool
}

// NewWorkspace validates options and creates a private 0700 temporary
// workspace under the configured temporary parent.
func NewWorkspace(options Options) (workspace *Workspace, retErr error) {
	normalized, err := normalizeOptions(options)
	if err != nil {
		return nil, err
	}
	root, err := os.MkdirTemp(normalized.TempParent, ".gott-leanbundle-")
	if err != nil {
		return nil, fmt.Errorf("create private Lean workspace: %w", err)
	}
	cleanup := true
	defer func() {
		if cleanup {
			_ = os.RemoveAll(root)
		}
	}()
	info, err := os.Lstat(root)
	if err != nil {
		return nil, fmt.Errorf("inspect private Lean workspace: %w", err)
	}
	if info.Mode()&os.ModeSymlink != 0 || !info.IsDir() {
		return nil, fmt.Errorf("private Lean workspace is not a real directory")
	}
	if err := os.Chmod(root, 0700); err != nil {
		return nil, fmt.Errorf("set private Lean workspace permissions: %w", err)
	}
	cleanup = false
	return &Workspace{
		options:  normalized,
		root:     root,
		modules:  make(map[string]Module),
		imports:  make(map[string][]string),
		compiled: make(map[string]bool),
	}, nil
}

func (w *Workspace) checkUsable() error {
	if w == nil {
		return fmt.Errorf("workspace is nil")
	}
	if w.closed {
		return fmt.Errorf("workspace is closed")
	}
	if w.failed {
		return fmt.Errorf("workspace is unusable after an earlier failure")
	}
	return nil
}

// CompileApp compiles a validated app-owned Bundle into the workspace. Its
// imports must be satisfied by the bundle itself, already compiled workspace
// modules, or allowlisted Lean core/prelude modules.
func (w *Workspace) CompileApp(ctx context.Context, bundle *Bundle) error {
	if ctx == nil {
		return fmt.Errorf("context is nil")
	}
	if err := w.checkUsable(); err != nil {
		return err
	}
	if bundle == nil {
		return fmt.Errorf("app bundle is nil")
	}
	for _, name := range bundle.order {
		if _, duplicate := w.modules[name]; duplicate {
			return fmt.Errorf("workspace already contains module %q", name)
		}
	}
	for _, name := range bundle.order {
		for _, importName := range bundle.imports[name] {
			if _, internal := bundle.modules[importName]; internal {
				continue
			}
			if isAllowedCoreModule(importName) {
				continue
			}
			if !w.compiled[importName] {
				return fmt.Errorf("module %q imports %q, which is not compiled in the workspace", name, importName)
			}
		}
	}
	modules := make([]Module, 0, len(bundle.order))
	for _, name := range bundle.order {
		modules = append(modules, cloneModule(bundle.modules[name]))
	}
	return w.compilePrepared(ctx, modules, bundle.imports, bundle.order)
}

// CompileGenerated validates and compiles generated-role modules (GoTTRuntime,
// GoTTGenerated.Types, GoTTGenerated.Implementation, or GoTTCheck) into the
// workspace. Imports must already be compiled, be within this batch, or be
// allowlisted Lean core/prelude modules.
func (w *Workspace) CompileGenerated(ctx context.Context, modules []Module) error {
	if ctx == nil {
		return fmt.Errorf("context is nil")
	}
	if err := w.checkUsable(); err != nil {
		return err
	}
	_, imports, order, err := validateGeneratedModules(modules)
	if err != nil {
		return err
	}
	byName := make(map[string]Module, len(modules))
	for _, module := range modules {
		if _, duplicate := w.modules[module.Name]; duplicate {
			return fmt.Errorf("workspace already contains module %q", module.Name)
		}
		byName[module.Name] = cloneModule(module)
	}
	for name, moduleImports := range imports {
		for _, importName := range moduleImports {
			if _, internal := byName[importName]; internal {
				continue
			}
			if isAllowedCoreModule(importName) {
				continue
			}
			if !w.compiled[importName] {
				return fmt.Errorf("generated module %q imports %q, which is not compiled in the workspace", name, importName)
			}
		}
	}
	ordered := make([]Module, 0, len(order))
	for _, name := range order {
		ordered = append(ordered, cloneModule(byName[name]))
	}
	return w.compilePrepared(ctx, ordered, imports, order)
}

// CompiledModules returns the compiled module names in compilation order.
func (w *Workspace) CompiledModules() []string {
	if w == nil {
		return nil
	}
	return append([]string(nil), w.order...)
}

func (w *Workspace) compilePrepared(ctx context.Context, modules []Module, imports map[string][]string, order []string) error {
	if !w.versionChecked {
		if err := verifyPinnedLeanVersion(ctx, w.options.Runner, w.options.Toolchain, w.options.Timeout, w.root); err != nil {
			return err
		}
		w.versionChecked = true
	}
	if err := w.verifyTree(); err != nil {
		w.failed = true
		return err
	}
	for _, module := range modules {
		w.modules[module.Name] = module
		w.imports[module.Name] = append([]string(nil), imports[module.Name]...)
	}
	for _, name := range order {
		module := w.modules[name]
		relative := moduleRelativePath(name, ".lean")
		if err := ensureWorkspaceParent(w.root, relative); err != nil {
			w.failed = true
			return fmt.Errorf("prepare path for module %q: %w", name, err)
		}
		if err := writeExclusiveFile(filepath.Join(w.root, relative), module.Source); err != nil {
			w.failed = true
			return fmt.Errorf("write module %q: %w", name, err)
		}
	}
	if err := w.verifyTree(); err != nil {
		w.failed = true
		return fmt.Errorf("after writing module sources: %w", err)
	}
	for _, name := range order {
		leanRelative := moduleRelativePath(name, ".lean")
		oleanRelative := moduleRelativePath(name, ".olean")
		command := Command{
			Path: w.options.Toolchain.LeanPath,
			Args: []string{
				"-R", w.root,
				"-o", filepath.Join(w.root, oleanRelative),
				filepath.Join(w.root, leanRelative),
			},
			Env:           w.options.Toolchain.Environment(w.root),
			Dir:           w.root,
			WorkspaceRoot: w.root,
		}
		result, err := runCommand(ctx, w.options.Runner, command, w.options.Timeout)
		if err != nil {
			w.failed = true
			return fmt.Errorf("compile module %q: %w%s", name, err, formatCommandOutput(result))
		}
		if len(result.Stdout) != 0 || len(result.Stderr) != 0 {
			w.failed = true
			return fmt.Errorf("compile module %q produced unexpected output%s", name, formatCommandOutput(result))
		}
		w.compiled[name] = true
		if err := w.verifyTree(); err != nil {
			w.failed = true
			return fmt.Errorf("after compiling module %q: %w", name, err)
		}
		w.order = append(w.order, name)
	}
	return nil
}

func formatCommandOutput(result CommandResult) string {
	if len(result.Stdout) == 0 && len(result.Stderr) == 0 {
		return ""
	}
	return fmt.Sprintf(" (stdout=%q stderr=%q)", truncateBytes(result.Stdout, 1024), truncateBytes(result.Stderr, 1024))
}

func truncateBytes(data []byte, limit int) []byte {
	if len(data) <= limit {
		return append([]byte(nil), data...)
	}
	return append([]byte(nil), data[:limit]...)
}

// CompileBundle validates modules as an app bundle, compiles them in a private
// workspace, and removes the workspace before returning.
func CompileBundle(ctx context.Context, options Options, modules []Module) (CompileResult, error) {
	bundle, err := NewBundle(modules)
	if err != nil {
		return CompileResult{}, err
	}
	workspace, err := NewWorkspace(options)
	if err != nil {
		return CompileResult{}, err
	}
	if err := workspace.CompileApp(ctx, bundle); err != nil {
		closeErr := workspace.Close()
		if closeErr != nil {
			return CompileResult{}, errors.Join(err, closeErr)
		}
		return CompileResult{}, err
	}
	order := workspace.CompiledModules()
	if err := workspace.Close(); err != nil {
		return CompileResult{}, err
	}
	return CompileResult{CompileOrder: order}, nil
}

func moduleRelativePath(moduleName, suffix string) string {
	components := strings.Split(moduleName, ".")
	path := filepath.Join(components...)
	return path + suffix
}

func ensureWorkspaceParent(root, relative string) error {
	parent := filepath.Dir(relative)
	if parent == "." || parent == "" {
		return nil
	}
	current := root
	for _, component := range strings.Split(parent, string(filepath.Separator)) {
		if component == "" || component == "." || component == ".." {
			return fmt.Errorf("invalid workspace path component %q", component)
		}
		current = filepath.Join(current, component)
		info, err := os.Lstat(current)
		if errors.Is(err, os.ErrNotExist) {
			if err := os.Mkdir(current, 0700); err != nil {
				return err
			}
			continue
		}
		if err != nil {
			return err
		}
		if info.Mode()&os.ModeSymlink != 0 || !info.IsDir() {
			return fmt.Errorf("workspace parent %q is not a real directory", component)
		}
	}
	return nil
}

func writeExclusiveFile(path string, source []byte) error {
	file, err := os.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if err != nil {
		return err
	}
	written, writeErr := file.Write(source)
	closeErr := file.Close()
	if writeErr != nil {
		return writeErr
	}
	if closeErr != nil {
		return closeErr
	}
	if written != len(source) {
		return fmt.Errorf("short write: wrote %d of %d bytes", written, len(source))
	}
	return nil
}

func addExpectedParents(set map[string]bool, relative string) {
	parent := filepath.Dir(relative)
	for parent != "." && parent != "" && parent != string(filepath.Separator) {
		set[parent] = true
		next := filepath.Dir(parent)
		if next == parent {
			break
		}
		parent = next
	}
}

func (w *Workspace) verifyTree() error {
	expectedFiles := make(map[string]string)
	expectedDirs := make(map[string]bool)
	for name := range w.modules {
		leanRelative := moduleRelativePath(name, ".lean")
		expectedFiles[leanRelative] = "lean"
		addExpectedParents(expectedDirs, leanRelative)
		if w.compiled[name] {
			oleanRelative := moduleRelativePath(name, ".olean")
			expectedFiles[oleanRelative] = "olean"
			addExpectedParents(expectedDirs, oleanRelative)
		}
	}
	visitedFiles := make(map[string]bool)
	visitedDirs := make(map[string]bool)
	err := filepath.WalkDir(w.root, func(path string, entry os.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		relative, err := filepath.Rel(w.root, path)
		if err != nil {
			return err
		}
		if relative == "." {
			info, err := entry.Info()
			if err != nil {
				return err
			}
			if !info.IsDir() || info.Mode()&os.ModeSymlink != 0 {
				return fmt.Errorf("workspace root is not a real directory")
			}
			return nil
		}
		if relative == ".." || strings.HasPrefix(relative, ".."+string(filepath.Separator)) {
			return fmt.Errorf("workspace entry escapes root: %q", relative)
		}
		if entry.Type()&os.ModeSymlink != 0 {
			return fmt.Errorf("workspace contains symlink %q", relative)
		}
		info, err := entry.Info()
		if err != nil {
			return err
		}
		if entry.IsDir() {
			if !expectedDirs[relative] {
				return fmt.Errorf("workspace contains unexpected directory %q", relative)
			}
			visitedDirs[relative] = true
			return nil
		}
		if !info.Mode().IsRegular() {
			return fmt.Errorf("workspace contains non-regular artifact %q", relative)
		}
		kind, expected := expectedFiles[relative]
		if !expected {
			return fmt.Errorf("workspace contains unexpected artifact %q", relative)
		}
		if kind == "olean" && info.Size() == 0 {
			return fmt.Errorf("compiled artifact %q is empty", relative)
		}
		visitedFiles[relative] = true
		return nil
	})
	if err != nil {
		return err
	}
	for relative := range expectedFiles {
		if !visitedFiles[relative] {
			return fmt.Errorf("workspace is missing expected file %q", relative)
		}
	}
	for relative := range expectedDirs {
		if !visitedDirs[relative] {
			return fmt.Errorf("workspace is missing expected directory %q", relative)
		}
	}
	for name, module := range w.modules {
		relative := moduleRelativePath(name, ".lean")
		data, err := os.ReadFile(filepath.Join(w.root, relative))
		if err != nil {
			return fmt.Errorf("read module source %q: %w", name, err)
		}
		if !bytes.Equal(data, module.Source) || sha256.Sum256(data) != module.SHA256 {
			return fmt.Errorf("workspace source %q changed after writing", name)
		}
	}
	return nil
}

// AuditAxioms runs an import-only #print axioms module through lean --stdin
// over all compiled modules and enforces the standard axiom allowlist.
func (w *Workspace) AuditAxioms(ctx context.Context, closure []string) (AxiomReport, error) {
	if ctx == nil {
		return AxiomReport{}, fmt.Errorf("context is nil")
	}
	if err := w.checkUsable(); err != nil {
		return AxiomReport{}, err
	}
	if len(w.order) == 0 {
		return AxiomReport{}, fmt.Errorf("workspace has no compiled modules to audit")
	}
	if len(closure) == 0 {
		return AxiomReport{}, fmt.Errorf("audit closure is empty")
	}
	if err := validateLeanNames(closure); err != nil {
		return AxiomReport{}, err
	}
	if err := w.verifyTree(); err != nil {
		return AxiomReport{}, err
	}
	var source bytes.Buffer
	imports := w.CompiledModules()
	for _, importName := range imports {
		if !w.compiled[importName] {
			return AxiomReport{}, fmt.Errorf("audit import %q is not compiled", importName)
		}
		fmt.Fprintf(&source, "import %s\n", importName)
	}
	for _, declaration := range closure {
		fmt.Fprintf(&source, "#print axioms %s\n", declaration)
	}
	result, err := runCommand(ctx, w.options.Runner, Command{
		Path:          w.options.Toolchain.LeanPath,
		Args:          []string{"--stdin"},
		Env:           w.options.Toolchain.Environment(w.root),
		Dir:           w.root,
		Stdin:         append([]byte(nil), source.Bytes()...),
		WorkspaceRoot: w.root,
	}, w.options.Timeout)
	if err != nil {
		return AxiomReport{}, fmt.Errorf("run Lean axiom audit: %w%s", err, formatCommandOutput(result))
	}
	if len(result.Stderr) != 0 {
		return AxiomReport{}, fmt.Errorf("Lean axiom audit wrote stderr %q", truncateBytes(result.Stderr, 1024))
	}
	report, err := ParseAxiomReport(result.Stdout, closure)
	if err != nil {
		return AxiomReport{}, fmt.Errorf("parse Lean axiom audit: %w", err)
	}
	if err := w.verifyTree(); err != nil {
		return AxiomReport{}, fmt.Errorf("after Lean axiom audit: %w", err)
	}
	return report, nil
}

// Close removes the private workspace and verifies its pathname no longer
// exists. It is idempotent.
func (w *Workspace) Close() error {
	if w == nil {
		return nil
	}
	if w.closed {
		return nil
	}
	w.closed = true
	if w.root == "" {
		return nil
	}
	root := w.root
	w.root = ""
	if err := os.RemoveAll(root); err != nil {
		return fmt.Errorf("remove private Lean workspace: %w", err)
	}
	if _, err := os.Lstat(root); err == nil {
		return fmt.Errorf("private Lean workspace path still exists after cleanup")
	} else if !errors.Is(err, os.ErrNotExist) {
		return fmt.Errorf("verify private Lean workspace cleanup: %w", err)
	}
	return nil
}
