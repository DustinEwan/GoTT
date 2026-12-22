package leanbundle

import (
	"context"
	"errors"
	"fmt"
	"strings"
)

// ContractSpec configures the generated GoTTCheck module.
type ContractSpec struct {
	// Entry is the Lean declaration component under
	// GoTTGenerated.Implementation, for example "step".
	Entry string
	// AuditClosure optionally overrides DefaultContractClosure for RunCheck.
	AuditClosure []string
}

// DefaultContractClosure returns the declarations audited for a contract
// check in deterministic order.
func DefaultContractClosure(entry string) []string {
	return []string{
		ModuleAppSpec + ".domain",
		ModuleAppSpec + ".domainWitness",
		ModuleAppSpec + ".specification",
		ModuleGeneratedImplementation + "." + entry,
		ModuleAppSpecProof + ".proof",
		ModuleCheck + ".contract",
		ModuleCheck + ".witness",
	}
}

// ContractModule generates the GoTTCheck module that mechanically checks the
// exact proof declaration type and the non-vacuity witness subtype.
func ContractModule(spec ContractSpec) (Module, error) {
	if err := validateLeanName(spec.Entry); err != nil {
		return Module{}, fmt.Errorf("contract entrypoint: %w", err)
	}
	var source strings.Builder
	source.WriteString("import GoTTAppSpec\n")
	source.WriteString("import GoTTGenerated.Implementation\n")
	source.WriteString("import GoTTAppSpecProof\n")
	source.WriteString("import GoTTRuntime\n")
	source.WriteString("\nnamespace GoTTCheck\n\n")
	source.WriteString("theorem contract :\n")
	source.WriteString("    (forall inputs, GoTTAppSpec.domain inputs ->\n")
	fmt.Fprintf(&source, "      GoTTGenerated.Implementation.%s inputs = GoTT.Runtime.Outcome.ok (GoTTAppSpec.specification inputs)) :=\n", spec.Entry)
	source.WriteString("  GoTTAppSpecProof.proof\n\n")
	source.WriteString("def witness : { x // GoTTAppSpec.domain x } :=\n")
	source.WriteString("  GoTTAppSpec.domainWitness\n\n")
	source.WriteString("end GoTTCheck\n")
	return NewModule(ModuleCheck, []byte(source.String())), nil
}

const specPhaseCheckSource = `import GoTTAppSpec

namespace GoTTGenerated.SpecPhaseCheck

def domain := GoTTAppSpec.domain
def domainWitness := PLift.up GoTTAppSpec.domainWitness
def specification := GoTTAppSpec.specification

end GoTTGenerated.SpecPhaseCheck
`

// specPhaseCheckModule requires the three GoTTAppSpec declarations to exist in
// the independently compiled specification closure before implementation or
// proof modules can be compiled. This prevents proof-phase declarations from
// supplying or shadowing the specification namespace.
func specPhaseCheckModule() Module {
	return NewModule(ModuleSpecPhaseCheck, []byte(specPhaseCheckSource))
}

// CheckRequest is the input to the one-shot RunCheck pipeline.
type CheckRequest struct {
	// GeneratedModules contains generated runtime/types/implementation modules
	// (not GoTTCheck, which RunCheck generates).
	GeneratedModules []Module
	// App is the validated app-owned bundle containing specification, proof,
	// and model modules.
	App *Bundle
	// Contract configures the generated proof/witness check.
	Contract ContractSpec
	// AuditClosure defaults to DefaultContractClosure when empty.
	AuditClosure []string
}

// CheckResult reports a successful one-shot check. It never contains private
// temporary paths.
type CheckResult struct {
	CompileOrder []string
	Contract     Module
	Axioms       AxiomReport
}

func subsetBundle(bundle *Bundle, names map[string]bool) *Bundle {
	if bundle == nil {
		return nil
	}
	modules := make(map[string]Module, len(names))
	imports := make(map[string][]string, len(names))
	order := make([]string, 0, len(names))
	for _, name := range bundle.order {
		if !names[name] {
			continue
		}
		modules[name] = cloneModule(bundle.modules[name])
		imports[name] = append([]string(nil), bundle.imports[name]...)
		order = append(order, name)
	}
	return &Bundle{modules: modules, order: order, imports: imports}
}

func specClosure(bundle *Bundle) map[string]bool {
	names := make(map[string]bool)
	if _, ok := bundle.modules[ModuleAppSpec]; !ok {
		return names
	}
	stack := []string{ModuleAppSpec}
	names[ModuleAppSpec] = true
	for len(stack) > 0 {
		current := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		for _, importName := range bundle.imports[current] {
			if _, internal := bundle.modules[importName]; !internal || names[importName] {
				continue
			}
			names[importName] = true
			stack = append(stack, importName)
		}
	}
	return names
}

// RunCheck compiles a workspace in independent phases:
//
//  1. generated runtime/types modules,
//  2. the app specification import closure (without Implementation or Proof),
//  3. the specification shape check proving the required GoTTAppSpec
//     declarations already exist in the specification phase,
//  4. generated implementation modules,
//  5. the app proof modules,
//  6. generated GoTTCheck,
//  7. import-only #print axioms audit.
//
// Every phase runs in the same private temporary workspace and the workspace
// is removed before RunCheck returns.
func RunCheck(ctx context.Context, options Options, request CheckRequest) (result CheckResult, retErr error) {
	if ctx == nil {
		return CheckResult{}, fmt.Errorf("context is nil")
	}
	if request.App == nil {
		return CheckResult{}, fmt.Errorf("app bundle is nil")
	}
	if _, ok := request.App.Module(ModuleAppSpec); !ok {
		return CheckResult{}, fmt.Errorf("app bundle is missing required module %q", ModuleAppSpec)
	}
	if _, ok := request.App.Module(ModuleAppSpecProof); !ok {
		return CheckResult{}, fmt.Errorf("app bundle is missing required module %q", ModuleAppSpecProof)
	}
	contractModule, err := ContractModule(request.Contract)
	if err != nil {
		return CheckResult{}, err
	}
	closure := request.AuditClosure
	if len(closure) == 0 {
		closure = DefaultContractClosure(request.Contract.Entry)
	}
	if err := validateLeanNames(closure); err != nil {
		return CheckResult{}, err
	}

	var preImplementation, implementation []Module
	for _, module := range request.GeneratedModules {
		if module.Name == ModuleCheck || isCheckModuleName(module.Name) {
			return CheckResult{}, fmt.Errorf("generated modules must not include %q; RunCheck generates it", module.Name)
		}
		if isImplementationModuleName(module.Name) {
			implementation = append(implementation, cloneModule(module))
		} else {
			preImplementation = append(preImplementation, cloneModule(module))
		}
	}
	if len(preImplementation) == 0 {
		return CheckResult{}, fmt.Errorf("generated modules must include runtime/types modules")
	}
	if len(implementation) == 0 {
		return CheckResult{}, fmt.Errorf("generated modules must include %q", ModuleGeneratedImplementation)
	}

	specNames := specClosure(request.App)
	specBundle := subsetBundle(request.App, specNames)
	proofNames := make(map[string]bool)
	for name := range request.App.modules {
		if !specNames[name] {
			proofNames[name] = true
		}
	}
	proofBundle := subsetBundle(request.App, proofNames)
	if _, ok := proofBundle.Module(ModuleAppSpecProof); !ok {
		return CheckResult{}, fmt.Errorf("app proof phase is missing required module %q", ModuleAppSpecProof)
	}

	workspace, err := NewWorkspace(options)
	if err != nil {
		return CheckResult{}, err
	}
	defer func() {
		if closeErr := workspace.Close(); closeErr != nil {
			retErr = errors.Join(retErr, closeErr)
			result = CheckResult{}
			return
		}
		if retErr != nil {
			result = CheckResult{}
		}
	}()

	if err := workspace.CompileGenerated(ctx, preImplementation); err != nil {
		return CheckResult{}, fmt.Errorf("compile generated runtime/types phase: %w", err)
	}
	if err := workspace.CompileApp(ctx, specBundle); err != nil {
		return CheckResult{}, fmt.Errorf("compile independent specification phase: %w", err)
	}
	shapeCheck := specPhaseCheckModule()
	shapeImports, err := validateModuleSource(shapeCheck)
	if err != nil {
		return CheckResult{}, fmt.Errorf("validate specification shape check: %w", err)
	}
	shapeBundle := &Bundle{
		modules: map[string]Module{shapeCheck.Name: shapeCheck},
		order:   []string{shapeCheck.Name},
		imports: map[string][]string{shapeCheck.Name: append([]string(nil), shapeImports...)},
	}
	if err := workspace.CompileApp(ctx, shapeBundle); err != nil {
		return CheckResult{}, fmt.Errorf("compile independent specification shape phase: %w", err)
	}
	if err := workspace.CompileGenerated(ctx, implementation); err != nil {
		return CheckResult{}, fmt.Errorf("compile generated implementation phase: %w", err)
	}
	if len(proofBundle.order) > 0 {
		if err := workspace.CompileApp(ctx, proofBundle); err != nil {
			return CheckResult{}, fmt.Errorf("compile app proof phase: %w", err)
		}
	}
	if err := workspace.CompileGenerated(ctx, []Module{contractModule}); err != nil {
		return CheckResult{}, fmt.Errorf("compile GoTTCheck contract phase: %w", err)
	}
	report, err := workspace.AuditAxioms(ctx, closure)
	if err != nil {
		return CheckResult{}, fmt.Errorf("audit axiom closure: %w", err)
	}
	return CheckResult{
		CompileOrder: workspace.CompiledModules(),
		Contract:     cloneModule(contractModule),
		Axioms:       report,
	}, nil
}
