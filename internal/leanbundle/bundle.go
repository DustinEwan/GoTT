package leanbundle

import (
	"crypto/sha256"
	"fmt"
	"sort"
	"strings"
	"unicode/utf8"
)

const (
	// PinnedLeanToolchain is the only Lean toolchain accepted by this package.
	PinnedLeanToolchain = "leanprover/lean4:v4.37.0"
	// PinnedLeanVersion is the exact version reported by `lean --version`.
	PinnedLeanVersion = "4.37.0"

	// ModuleRuntime is the generated Lean runtime module root.
	ModuleRuntime = "GoTTRuntime"
	// ModuleGeneratedTypes is the generated input/output types module.
	ModuleGeneratedTypes = "GoTTGenerated.Types"
	// ModuleGeneratedImplementation is the generated implementation module.
	ModuleGeneratedImplementation = "GoTTGenerated.Implementation"
	// ModuleAppSpec is the app-owned specification module.
	ModuleAppSpec = "GoTTAppSpec"
	// ModuleAppSpecProof is the app-owned proof module.
	ModuleAppSpecProof = "GoTTAppSpecProof"
	// ModuleCheck is the generated proof/witness contract-check module.
	ModuleCheck = "GoTTCheck"
	// ModuleSpecPhaseCheck is the generated front-end module that requires the
	// app specification closure to define its required declarations before
	// implementation or proof modules are compiled.
	ModuleSpecPhaseCheck = "GoTTGenerated.SpecPhaseCheck"
)

// Module is an exact Lean source module entry. SHA256 is the raw digest of
// Source; validation rejects any mismatch.
type Module struct {
	Name   string
	Source []byte
	SHA256 [sha256.Size]byte
}

// NewModule constructs a Module and computes its exact SHA-256 digest. Source
// is copied so later mutations cannot change the entry without detection.
func NewModule(name string, source []byte) Module {
	copied := append([]byte(nil), source...)
	return Module{Name: name, Source: copied, SHA256: sha256.Sum256(copied)}
}

func cloneModule(module Module) Module {
	return Module{
		Name:   module.Name,
		Source: append([]byte(nil), module.Source...),
		SHA256: module.SHA256,
	}
}

// ValidateModuleName checks the conservative ASCII Lean module name grammar
// used for workspace paths. Names are dot-separated components; each starts
// with an ASCII letter or underscore followed by ASCII letters, digits,
// underscores, or apostrophes. This rejects all path traversal forms.
func ValidateModuleName(name string) error {
	if name == "" {
		return fmt.Errorf("Lean module name is empty")
	}
	if !utf8.ValidString(name) || len(name) > 1024 {
		return fmt.Errorf("Lean module name %q is not valid bounded UTF-8", name)
	}
	for _, component := range strings.Split(name, ".") {
		if component == "" {
			return fmt.Errorf("Lean module name %q has an empty component", name)
		}
		if component == "_" {
			return fmt.Errorf("Lean module name %q has a reserved underscore component", name)
		}
		first := component[0]
		if !((first >= 'A' && first <= 'Z') || (first >= 'a' && first <= 'z') || first == '_') {
			return fmt.Errorf("Lean module name %q has invalid component %q", name, component)
		}
		for i := 1; i < len(component); i++ {
			c := component[i]
			if (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || (c >= '0' && c <= '9') || c == '_' || c == '\'' {
				continue
			}
			return fmt.Errorf("Lean module name %q has invalid component %q", name, component)
		}
	}
	return nil
}

func isRuntimeModuleName(name string) bool {
	return name == ModuleRuntime || strings.HasPrefix(name, ModuleRuntime+".")
}

func isGeneratedTypesModuleName(name string) bool {
	return name == ModuleGeneratedTypes || strings.HasPrefix(name, ModuleGeneratedTypes+".")
}

func isImplementationModuleName(name string) bool {
	return name == ModuleGeneratedImplementation || strings.HasPrefix(name, ModuleGeneratedImplementation+".")
}

func isAppSpecModuleName(name string) bool {
	return name == ModuleAppSpec || strings.HasPrefix(name, ModuleAppSpec+".")
}

func isAppProofModuleName(name string) bool {
	return name == ModuleAppSpecProof || strings.HasPrefix(name, ModuleAppSpecProof+".")
}

func isCheckModuleName(name string) bool {
	return name == ModuleCheck || strings.HasPrefix(name, ModuleCheck+".")
}

func isSpecPhaseCheckModuleName(name string) bool {
	return name == ModuleSpecPhaseCheck || strings.HasPrefix(name, ModuleSpecPhaseCheck+".")
}

// isReservedGeneratedModuleName reports names that application bundles may
// not define because the pipeline generates these modules.
func isReservedGeneratedModuleName(name string) bool {
	return name == "GoTTGenerated" ||
		isRuntimeModuleName(name) ||
		isGeneratedTypesModuleName(name) ||
		isImplementationModuleName(name) ||
		isCheckModuleName(name) ||
		isSpecPhaseCheckModuleName(name)
}

// isGeneratedModuleName is the exact set CompileGenerated accepts.
func isGeneratedModuleName(name string) bool {
	return isRuntimeModuleName(name) ||
		isGeneratedTypesModuleName(name) ||
		isImplementationModuleName(name) ||
		name == ModuleCheck
}

// isGeneratedExternalImport reports fixed generated workspace roles that an
// app module may import without defining them inside the app bundle.
func isGeneratedExternalImport(name string) bool {
	return isRuntimeModuleName(name) ||
		isGeneratedTypesModuleName(name) ||
		isImplementationModuleName(name)
}

// allowlistedCoreModules is a deliberately small set of Lean core/prelude
// modules that contain no Lean meta, system IO, or unsafe import roots.
var allowlistedCoreModules = map[string]struct{}{
	"Init":                  {},
	"Init.Prelude":          {},
	"Init.Core":             {},
	"Init.Notation":         {},
	"Init.NotationExtra":    {},
	"Init.Tactic":           {},
	"Init.Tactics":          {},
	"Init.TacticsExtra":     {},
	"Init.SimpLemmas":       {},
	"Init.Simproc":          {},
	"Init.Omega":            {},
	"Init.Classical":        {},
	"Init.PropLemmas":       {},
	"Init.Data":             {},
	"Init.Control":          {},
	"Init.WF":               {},
	"Init.WFComputable":     {},
	"Init.WFTactics":        {},
	"Init.SizeOf":           {},
	"Init.SizeOfLemmas":     {},
	"Init.GetElem":          {},
	"Init.ByCases":          {},
	"Init.RCases":           {},
	"Init.Coe":              {},
	"Init.Conv":             {},
	"Init.Ext":              {},
	"Init.Sym":              {},
	"Init.Guard":            {},
	"Init.Hints":            {},
	"Init.LawfulBEqTactics": {},
	"Init.MethodSpecsSimp":  {},
	"Init.BinderNameHint":   {},
	"Init.BinderPredicates": {},
	"Init.Try":              {},
	"Init.While":            {},
}

func isAllowedCoreModule(name string) bool {
	if _, ok := allowlistedCoreModules[name]; ok {
		return true
	}
	for _, prefix := range []string{"Init.Data.", "Init.Control.", "Init.Internal."} {
		if strings.HasPrefix(name, prefix) {
			return true
		}
	}
	return false
}

func forbiddenImportReason(name string) (string, bool) {
	switch {
	case name == "Lean" || strings.HasPrefix(name, "Lean."):
		return "Lean meta module", true
	case name == "Lake" || strings.HasPrefix(name, "Lake."):
		return "Lake build module", true
	case name == "Init.Meta" || strings.HasPrefix(name, "Init.Meta."):
		return "Lean meta module", true
	case name == "Init.System" || strings.HasPrefix(name, "Init.System."):
		return "unsafe system module", true
	case name == "Init.Dynamic":
		return "unsafe dynamic module", true
	default:
		return "", false
	}
}

func validateModuleSource(module Module) ([]string, error) {
	if err := ValidateModuleName(module.Name); err != nil {
		return nil, err
	}
	if !utf8.Valid(module.Source) {
		return nil, fmt.Errorf("module %q source is not valid UTF-8", module.Name)
	}
	for _, b := range module.Source {
		if b == 0 {
			return nil, fmt.Errorf("module %q source contains NUL", module.Name)
		}
		if b == '\r' {
			return nil, fmt.Errorf("module %q source contains carriage return", module.Name)
		}
	}
	if sha256.Sum256(module.Source) != module.SHA256 {
		return nil, fmt.Errorf("module %q SHA-256 does not match source bytes", module.Name)
	}
	imports, err := scanLeanModule(module.Name, module.Source)
	if err != nil {
		return nil, err
	}
	return imports, nil
}

func validateImportBase(moduleName, importName string) error {
	if err := ValidateModuleName(importName); err != nil {
		return fmt.Errorf("module %q imports invalid module name %q: %w", moduleName, importName, err)
	}
	if reason, forbidden := forbiddenImportReason(importName); forbidden {
		return fmt.Errorf("module %q imports forbidden %s %q", moduleName, reason, importName)
	}
	return nil
}

// Bundle is a validated, immutable app-owned module bundle with a
// deterministic topological compilation order.
type Bundle struct {
	modules map[string]Module
	order   []string
	imports map[string][]string
}

// ValidateBundle validates a slice of app-owned modules without retaining it.
func ValidateBundle(modules []Module) error {
	_, err := NewBundle(modules)
	return err
}

// NewBundle validates app-owned modules and returns the canonical bundle.
// Reserved generated module names are rejected, imports must be acyclic and
// confined to the bundle, allowlisted Init modules, or fixed generated roles,
// and the GoTTAppSpec import closure must not reach implementation, proof, or
// check modules.
func NewBundle(modules []Module) (*Bundle, error) {
	if len(modules) == 0 {
		return nil, fmt.Errorf("module bundle is empty")
	}
	byName := make(map[string]Module, len(modules))
	imports := make(map[string][]string, len(modules))
	for _, module := range modules {
		if err := ValidateModuleName(module.Name); err != nil {
			return nil, err
		}
		if isReservedGeneratedModuleName(module.Name) {
			return nil, fmt.Errorf("module %q collides with a reserved generated module", module.Name)
		}
		if _, duplicate := byName[module.Name]; duplicate {
			return nil, fmt.Errorf("module bundle contains duplicate module %q", module.Name)
		}
		copied := cloneModule(module)
		moduleImports, err := validateModuleSource(copied)
		if err != nil {
			return nil, err
		}
		byName[copied.Name] = copied
		imports[copied.Name] = moduleImports
	}

	for name, moduleImports := range imports {
		for _, importName := range moduleImports {
			if err := validateImportBase(name, importName); err != nil {
				return nil, err
			}
			if _, internal := byName[importName]; internal {
				continue
			}
			if isAllowedCoreModule(importName) || isGeneratedExternalImport(importName) {
				continue
			}
			return nil, fmt.Errorf("module %q imports %q, which is neither in the bundle nor an allowlisted Lean core/prelude or fixed generated module", name, importName)
		}
	}

	order, err := topologicalOrder(byName, imports)
	if err != nil {
		return nil, err
	}
	if err := validateSpecIndependence(byName, imports); err != nil {
		return nil, err
	}
	return &Bundle{modules: byName, order: order, imports: imports}, nil
}

func validateSpecIndependence(modules map[string]Module, imports map[string][]string) error {
	if _, ok := modules[ModuleAppSpec]; !ok {
		return nil
	}
	visited := map[string]bool{ModuleAppSpec: true}
	stack := []string{ModuleAppSpec}
	for len(stack) > 0 {
		current := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, importName := range imports[current] {
			if isImplementationModuleName(importName) || isAppProofModuleName(importName) || isCheckModuleName(importName) {
				return fmt.Errorf("GoTTAppSpec import closure must be independent of %q (reached from %q)", importName, current)
			}
			if _, internal := modules[importName]; internal && !visited[importName] {
				visited[importName] = true
				stack = append(stack, importName)
			}
		}
	}
	return nil
}

func validateGeneratedModules(modules []Module) ([]Module, map[string][]string, []string, error) {
	if len(modules) == 0 {
		return nil, nil, nil, fmt.Errorf("generated module set is empty")
	}
	byName := make(map[string]Module, len(modules))
	imports := make(map[string][]string, len(modules))
	orderedInput := make([]Module, 0, len(modules))
	for _, module := range modules {
		if err := ValidateModuleName(module.Name); err != nil {
			return nil, nil, nil, err
		}
		if !isGeneratedModuleName(module.Name) {
			return nil, nil, nil, fmt.Errorf("module %q is not a reserved generated module role", module.Name)
		}
		if _, duplicate := byName[module.Name]; duplicate {
			return nil, nil, nil, fmt.Errorf("generated module set contains duplicate module %q", module.Name)
		}
		copied := cloneModule(module)
		moduleImports, err := validateModuleSource(copied)
		if err != nil {
			return nil, nil, nil, err
		}
		byName[copied.Name] = copied
		imports[copied.Name] = moduleImports
		orderedInput = append(orderedInput, copied)
	}
	for name, moduleImports := range imports {
		for _, importName := range moduleImports {
			if err := validateImportBase(name, importName); err != nil {
				return nil, nil, nil, err
			}
			if _, internal := byName[importName]; internal {
				continue
			}
			if isAllowedCoreModule(importName) || isGeneratedModuleName(importName) || isAppSpecModuleName(importName) || isAppProofModuleName(importName) {
				continue
			}
			return nil, nil, nil, fmt.Errorf("generated module %q imports %q, which is neither generated, an app role, nor an allowlisted Lean core/prelude module", name, importName)
		}
	}
	order, err := topologicalOrder(byName, imports)
	if err != nil {
		return nil, nil, nil, err
	}
	return orderedInput, imports, order, nil
}

func topologicalOrder(modules map[string]Module, imports map[string][]string) ([]string, error) {
	remaining := make(map[string]map[string]struct{}, len(modules))
	for name := range modules {
		deps := make(map[string]struct{})
		for _, importName := range imports[name] {
			if _, internal := modules[importName]; internal {
				deps[importName] = struct{}{}
			}
		}
		remaining[name] = deps
	}
	order := make([]string, 0, len(modules))
	emitted := make(map[string]bool, len(modules))
	for len(order) < len(modules) {
		pick := ""
		for name := range remaining {
			if emitted[name] || len(remaining[name]) != 0 {
				continue
			}
			if pick == "" || name < pick {
				pick = name
			}
		}
		if pick == "" {
			cycle := make([]string, 0, len(remaining))
			for name := range remaining {
				if !emitted[name] {
					cycle = append(cycle, name)
				}
			}
			sort.Strings(cycle)
			return nil, fmt.Errorf("module import cycle or unresolved order among %s", strings.Join(cycle, ", "))
		}
		order = append(order, pick)
		emitted[pick] = true
		for _, deps := range remaining {
			delete(deps, pick)
		}
	}
	return order, nil
}

// Modules returns deep copies of the bundle modules in topological order.
func (b *Bundle) Modules() []Module {
	if b == nil {
		return nil
	}
	out := make([]Module, 0, len(b.order))
	for _, name := range b.order {
		out = append(out, cloneModule(b.modules[name]))
	}
	return out
}

// CompileOrder returns the deterministic topological module order.
func (b *Bundle) CompileOrder() []string {
	if b == nil {
		return nil
	}
	return append([]string(nil), b.order...)
}

// Module returns a deep copy of the named module.
func (b *Bundle) Module(name string) (Module, bool) {
	if b == nil {
		return Module{}, false
	}
	module, ok := b.modules[name]
	if !ok {
		return Module{}, false
	}
	return cloneModule(module), true
}

// Imports returns a copy of the module's explicit imports in source order.
func (b *Bundle) Imports(name string) []string {
	if b == nil {
		return nil
	}
	return append([]string(nil), b.imports[name]...)
}
