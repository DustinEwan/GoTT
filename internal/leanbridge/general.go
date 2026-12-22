package leanbridge

import (
	"context"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"reflect"
	"sort"
	"strings"

	"github.com/DustinEwan/GoTT/internal/gosem"
	"github.com/DustinEwan/GoTT/internal/leanbundle"
	"github.com/DustinEwan/GoTT/internal/leanlower"
	"github.com/DustinEwan/GoTT/internal/leanruntime"
)

const generalEvidenceSchema = "gottt.general-evidence.v1"

// GeneralSpecModule is one app-owned Lean module supplied by the caller. The
// source is validated and hashed by leanbundle during verification.
type GeneralSpecModule struct {
	Name   string
	Source string
	SHA256 string
}

// GeneralSpecBinding is the self-contained app-owned specification bundle
// bound to an implementation entrypoint. It contains no implementation
// symbols and requires no persistent manifest or global registry.
type GeneralSpecBinding struct {
	ID      string
	Modules []GeneralSpecModule
}

// GeneralModuleEvidence records exact app-owned module bytes and their digest.
type GeneralModuleEvidence struct {
	Name   string
	SHA256 [sha256.Size]byte
	Source []byte
}

// GeneralSourceEvidence records one extracted Go source file.
type GeneralSourceEvidence struct {
	Name   string
	SHA256 [sha256.Size]byte
	Source []byte
}

// GeneralTCBEvidence records the pinned toolchain, executable identity, and
// axiom boundary used for the check.
type GeneralTCBEvidence struct {
	FunctionResolution     string
	SemanticExtraction     string
	Lowering               string
	LeanBundle             string
	LeanToolchain          string
	LeanRunner             string
	LeanExecutable         string
	LeanExecutableSHA256   string
	ELANHome               string
	WorkspaceBinding       string
	StandardAxioms         []string
	ObservedStandardAxioms []string
}

// GeneralEvidence is the complete, deterministic evidence returned only after
// a successful one-shot Lean contract check.
type GeneralEvidence struct {
	SpecID                        string
	BindingSHA256                 [sha256.Size]byte
	GoEntrypoint                  string
	Entrypoint                    string
	EntryName                     string
	InputType                     string
	ResultType                    string
	PackagePath                   string
	PackageName                   string
	Sources                       []GeneralSourceEvidence
	SourceSHA256                  [sha256.Size]byte
	SemanticIR                    []byte
	SemanticIRSHA256              [sha256.Size]byte
	RuntimeSource                 []byte
	RuntimeSHA256                 [sha256.Size]byte
	GeneratedTypes                []byte
	GeneratedTypesSHA256          [sha256.Size]byte
	GeneratedImplementation       []byte
	GeneratedImplementationSHA256 [sha256.Size]byte
	LoweringMetadata              []byte
	LoweringMetadataSHA256        [sha256.Size]byte
	AppModules                    []GeneralModuleEvidence
	AppBundleSHA256               [sha256.Size]byte
	Contract                      []byte
	ContractSHA256                [sha256.Size]byte
	Manifest                      []byte
	ManifestSHA256                [sha256.Size]byte
	CompileOrder                  []string
	Closure                       []string
	Axioms                        map[string][]string
	TCB                           GeneralTCBEvidence
}

type generalManifestEntry struct {
	Name   string `json:"name"`
	SHA256 string `json:"sha256"`
}

type generalManifest struct {
	Schema                        string                 `json:"schema"`
	SpecID                        string                 `json:"specId"`
	BindingSHA256                 string                 `json:"bindingSha256"`
	GoEntrypoint                  string                 `json:"goEntrypoint"`
	Entrypoint                    string                 `json:"entrypoint"`
	EntryName                     string                 `json:"entryName"`
	InputType                     string                 `json:"inputType"`
	ResultType                    string                 `json:"resultType"`
	PackagePath                   string                 `json:"packagePath"`
	PackageName                   string                 `json:"packageName"`
	Sources                       []generalManifestEntry `json:"sources"`
	SourceSHA256                  string                 `json:"sourceSha256"`
	SemanticIRSHA256              string                 `json:"semanticIrSha256"`
	RuntimeSHA256                 string                 `json:"runtimeSha256"`
	GeneratedTypesSHA256          string                 `json:"generatedTypesSha256"`
	GeneratedImplementationSHA256 string                 `json:"generatedImplementationSha256"`
	LoweringSchema                string                 `json:"loweringSchema"`
	LoweringMetadataSHA256        string                 `json:"loweringMetadataSha256"`
	AppModules                    []generalManifestEntry `json:"appModules"`
	AppBundleSHA256               string                 `json:"appBundleSha256"`
	Contract                      string                 `json:"contract"`
	ContractSHA256                string                 `json:"contractSha256"`
	CompileOrder                  []string               `json:"compileOrder"`
	Closure                       []string               `json:"closure"`
	Axioms                        map[string][]string    `json:"axioms"`
	ObservedStandardAxioms        []string               `json:"observedStandardAxioms"`
	LeanToolchain                 string                 `json:"leanToolchain"`
	LeanRunner                    string                 `json:"leanRunner"`
	LeanExecutableSHA256          string                 `json:"leanExecutableSha256"`
	WorkspaceBinding              string                 `json:"workspaceBinding"`
}

type generalPrepared struct {
	binding       GeneralSpecBinding
	bundle        *leanbundle.Bundle
	bundleModules []leanbundle.Module
	bindingSHA    [sha256.Size]byte
	appBundleSHA  [sha256.Size]byte
	entry         *resolvedGeneralEntry
	module        *gosem.Module
	ir            []byte
	irSHA         [sha256.Size]byte
	sources       []GeneralSourceEvidence
	sourceSHA     [sha256.Size]byte
	lowered       *leanlower.Result
	lowerMeta     []byte
	lowerMetaSHA  [sha256.Size]byte
	runtimeSource []byte
	runtimeSHA    [sha256.Size]byte
	contract      leanbundle.Module
	closure       []string
	generated     []leanbundle.Module
	goEntrypoint  string
}

func hashDigestBytes(data []byte) [sha256.Size]byte {
	return sha256.Sum256(data)
}

func hexDigest(sum [sha256.Size]byte) string {
	return hex.EncodeToString(sum[:])
}

func parseDigestHex(value string) ([sha256.Size]byte, error) {
	var out [sha256.Size]byte
	if len(value) != sha256.Size*2 {
		return out, fmt.Errorf("digest has %d hex characters, want %d", len(value), sha256.Size*2)
	}
	if value != strings.ToLower(value) {
		return out, fmt.Errorf("digest must be lower-case hexadecimal")
	}
	decoded, err := hex.DecodeString(value)
	if err != nil {
		return out, fmt.Errorf("digest is not hexadecimal: %w", err)
	}
	copy(out[:], decoded)
	return out, nil
}

func writeHashField(h interface{ Write([]byte) (int, error) }, value []byte) {
	var length [8]byte
	binary.BigEndian.PutUint64(length[:], uint64(len(value)))
	_, _ = h.Write(length[:])
	_, _ = h.Write(value)
}

func generalBindingDigest(id string, modules []leanbundle.Module, includeID bool) [sha256.Size]byte {
	h := sha256.New()
	writeHashField(h, []byte("gottt.spec-binding.v1"))
	if includeID {
		writeHashField(h, []byte(id))
	}
	for _, module := range modules {
		writeHashField(h, []byte(module.Name))
		writeHashField(h, []byte(hexDigest(module.SHA256)))
	}
	var out [sha256.Size]byte
	copy(out[:], h.Sum(nil))
	return out
}

func prepareGeneralBinding(binding GeneralSpecBinding) (*leanbundle.Bundle, []leanbundle.Module, [sha256.Size]byte, [sha256.Size]byte, error) {
	if strings.TrimSpace(binding.ID) == "" {
		return nil, nil, [sha256.Size]byte{}, [sha256.Size]byte{}, fmt.Errorf("spec bundle ID is empty")
	}
	if len(binding.ID) > 256 || strings.ContainsAny(binding.ID, "\x00\r\n") {
		return nil, nil, [sha256.Size]byte{}, [sha256.Size]byte{}, fmt.Errorf("spec bundle ID is invalid")
	}
	if len(binding.Modules) == 0 {
		return nil, nil, [sha256.Size]byte{}, [sha256.Size]byte{}, fmt.Errorf("spec bundle is empty")
	}
	modules := make([]leanbundle.Module, 0, len(binding.Modules))
	for _, input := range binding.Modules {
		if input.Name == "" {
			return nil, nil, [sha256.Size]byte{}, [sha256.Size]byte{}, fmt.Errorf("spec bundle module name is empty")
		}
		expected, err := parseDigestHex(input.SHA256)
		if err != nil {
			return nil, nil, [sha256.Size]byte{}, [sha256.Size]byte{}, fmt.Errorf("spec bundle module %q %s: %w", input.Name, input.SHA256, err)
		}
		source := []byte(input.Source)
		actual := hashDigestBytes(source)
		if actual != expected {
			return nil, nil, [sha256.Size]byte{}, [sha256.Size]byte{}, fmt.Errorf("spec bundle module %q SHA-256 does not match source bytes", input.Name)
		}
		modules = append(modules, leanbundle.Module{
			Name:   input.Name,
			Source: source,
			SHA256: actual,
		})
	}
	bundle, err := leanbundle.NewBundle(modules)
	if err != nil {
		return nil, nil, [sha256.Size]byte{}, [sha256.Size]byte{}, fmt.Errorf("validate spec bundle: %w", err)
	}
	canonical := bundle.Modules()
	bindingSHA := generalBindingDigest(binding.ID, canonical, true)
	appSHA := generalBindingDigest(binding.ID, canonical, false)
	return bundle, canonical, bindingSHA, appSHA, nil
}

func readGeneralSources(module *gosem.Module) ([]GeneralSourceEvidence, [sha256.Size]byte, error) {
	if module == nil || len(module.Sources) == 0 {
		return nil, [sha256.Size]byte{}, fmt.Errorf("semantic module has no source files")
	}
	sources := make([]gosem.SourceFile, len(module.Sources))
	copy(sources, module.Sources)
	sort.Slice(sources, func(i, j int) bool {
		if sources[i].Name != sources[j].Name {
			return sources[i].Name < sources[j].Name
		}
		return sources[i].SHA256 < sources[j].SHA256
	})
	evidence := make([]GeneralSourceEvidence, 0, len(sources))
	entries := make([]generalManifestEntry, 0, len(sources))
	seen := make(map[string]bool)
	for _, source := range sources {
		if source.Name == "" || source.Path == "" {
			return nil, [sha256.Size]byte{}, fmt.Errorf("semantic source file lacks name or path")
		}
		if seen[source.Name] {
			return nil, [sha256.Size]byte{}, fmt.Errorf("duplicate semantic source file %q", source.Name)
		}
		seen[source.Name] = true
		data, err := os.ReadFile(source.Path)
		if err != nil {
			return nil, [sha256.Size]byte{}, fmt.Errorf("read source file %q: %w", source.Name, err)
		}
		expected, err := parseDigestHex(source.SHA256)
		if err != nil {
			return nil, [sha256.Size]byte{}, fmt.Errorf("semantic source %q digest: %w", source.Name, err)
		}
		actual := hashDigestBytes(data)
		if actual != expected {
			return nil, [sha256.Size]byte{}, fmt.Errorf("semantic source %q changed after extraction", source.Name)
		}
		evidence = append(evidence, GeneralSourceEvidence{
			Name:   source.Name,
			SHA256: actual,
			Source: append([]byte(nil), data...),
		})
		entries = append(entries, generalManifestEntry{Name: source.Name, SHA256: hexDigest(actual)})
	}
	encoded, err := json.Marshal(entries)
	if err != nil {
		return nil, [sha256.Size]byte{}, err
	}
	return evidence, hashDigestBytes(encoded), nil
}

func prepareGeneral(fn any, binding GeneralSpecBinding) (*generalPrepared, error) {
	bundle, bundleModules, bindingSHA, appSHA, err := prepareGeneralBinding(binding)
	if err != nil {
		return nil, err
	}
	entry, err := resolveGeneralFunction(fn)
	if err != nil {
		return nil, fmt.Errorf("resolve entrypoint: %w", err)
	}
	module := entry.Module
	if module == nil {
		return nil, fmt.Errorf("resolve entrypoint: nil semantic module")
	}
	if err := module.Validate(); err != nil {
		return nil, fmt.Errorf("validate semantic module: %w", err)
	}
	ir, err := module.CanonicalBytes()
	if err != nil {
		return nil, fmt.Errorf("canonical semantic IR: %w", err)
	}
	sources, sourceSHA, err := readGeneralSources(module)
	if err != nil {
		return nil, err
	}
	lowered, err := leanlower.Lower(module)
	if err != nil {
		return nil, fmt.Errorf("lower semantic module: %w", err)
	}
	lowerMeta, err := lowered.Metadata.CanonicalBytes()
	if err != nil {
		return nil, fmt.Errorf("canonical lowering metadata: %w", err)
	}
	runtimeSource := leanruntime.Source()
	runtimeSHA := hashDigestBytes(runtimeSource)
	contract, err := leanbundle.ContractModule(leanbundle.ContractSpec{Entry: lowered.EntryName})
	if err != nil {
		return nil, fmt.Errorf("build generated contract: %w", err)
	}
	runtimeModule := leanbundle.Module{
		Name:   leanruntime.ModuleName,
		Source: runtimeSource,
		SHA256: runtimeSHA,
	}
	typesModule := leanbundle.Module{
		Name:   lowered.Types.Name,
		Source: []byte(lowered.Types.Source),
		SHA256: hashDigestBytes([]byte(lowered.Types.Source)),
	}
	if typesModule.Name != leanlower.TypesModuleName {
		return nil, fmt.Errorf("generated types module name %q is unexpected", typesModule.Name)
	}
	implModule := leanbundle.Module{
		Name:   lowered.Implementation.Name,
		Source: []byte(lowered.Implementation.Source),
		SHA256: hashDigestBytes([]byte(lowered.Implementation.Source)),
	}
	if implModule.Name != leanlower.ImplementationModule {
		return nil, fmt.Errorf("generated implementation module name %q is unexpected", implModule.Name)
	}
	if hexDigest(typesModule.SHA256) != lowered.Types.SHA256 {
		return nil, fmt.Errorf("generated types digest differs from lowering result")
	}
	if hexDigest(implModule.SHA256) != lowered.Implementation.SHA256 {
		return nil, fmt.Errorf("generated implementation digest differs from lowering result")
	}
	closure := leanbundle.DefaultContractClosure(lowered.EntryName)
	goEntrypoint := entry.PackagePath + "." + entry.EntryName
	return &generalPrepared{
		binding:       binding,
		bundle:        bundle,
		bundleModules: bundleModules,
		bindingSHA:    bindingSHA,
		appBundleSHA:  appSHA,
		entry:         entry,
		module:        module,
		ir:            ir,
		irSHA:         hashDigestBytes(ir),
		sources:       sources,
		sourceSHA:     sourceSHA,
		lowered:       lowered,
		lowerMeta:     lowerMeta,
		lowerMetaSHA:  hashDigestBytes(lowerMeta),
		runtimeSource: runtimeSource,
		runtimeSHA:    runtimeSHA,
		contract:      contract,
		closure:       closure,
		generated:     []leanbundle.Module{runtimeModule, typesModule, implModule},
		goEntrypoint:  goEntrypoint,
	}, nil
}

func generalAppModuleEvidence(modules []leanbundle.Module) []GeneralModuleEvidence {
	out := make([]GeneralModuleEvidence, 0, len(modules))
	for _, module := range modules {
		out = append(out, GeneralModuleEvidence{
			Name:   module.Name,
			SHA256: module.SHA256,
			Source: append([]byte(nil), module.Source...),
		})
	}
	return out
}

func generalManifestFor(prepared *generalPrepared, compileOrder, closure []string, axioms map[string][]string, tcb GeneralTCBEvidence) (generalManifest, error) {
	sourceEntries := make([]generalManifestEntry, 0, len(prepared.sources))
	for _, source := range prepared.sources {
		sourceEntries = append(sourceEntries, generalManifestEntry{Name: source.Name, SHA256: hexDigest(source.SHA256)})
	}
	appEntries := make([]generalManifestEntry, 0, len(prepared.bundleModules))
	for _, module := range prepared.bundleModules {
		appEntries = append(appEntries, generalManifestEntry{Name: module.Name, SHA256: hexDigest(module.SHA256)})
	}
	typesModule := prepared.generated[1]
	implModule := prepared.generated[2]
	return generalManifest{
		Schema:                        generalEvidenceSchema,
		SpecID:                        prepared.binding.ID,
		BindingSHA256:                 hexDigest(prepared.bindingSHA),
		GoEntrypoint:                  prepared.goEntrypoint,
		Entrypoint:                    prepared.lowered.Entry,
		EntryName:                     prepared.lowered.EntryName,
		InputType:                     prepared.lowered.InputType,
		ResultType:                    prepared.lowered.ResultType,
		PackagePath:                   prepared.module.Package.Path,
		PackageName:                   prepared.module.Package.Name,
		Sources:                       sourceEntries,
		SourceSHA256:                  hexDigest(prepared.sourceSHA),
		SemanticIRSHA256:              hexDigest(prepared.irSHA),
		RuntimeSHA256:                 hexDigest(prepared.runtimeSHA),
		GeneratedTypesSHA256:          hexDigest(typesModule.SHA256),
		GeneratedImplementationSHA256: hexDigest(implModule.SHA256),
		LoweringSchema:                prepared.lowered.Metadata.Schema,
		LoweringMetadataSHA256:        hexDigest(prepared.lowerMetaSHA),
		AppModules:                    appEntries,
		AppBundleSHA256:               hexDigest(prepared.appBundleSHA),
		Contract:                      string(prepared.contract.Source),
		ContractSHA256:                hexDigest(prepared.contract.SHA256),
		CompileOrder:                  append([]string(nil), compileOrder...),
		Closure:                       append([]string(nil), closure...),
		Axioms:                        cloneAxiomMap(axioms),
		ObservedStandardAxioms:        append([]string(nil), tcb.ObservedStandardAxioms...),
		LeanToolchain:                 tcb.LeanToolchain,
		LeanRunner:                    tcb.LeanRunner,
		LeanExecutableSHA256:          tcb.LeanExecutableSHA256,
		WorkspaceBinding:              tcb.WorkspaceBinding,
	}, nil
}

func cloneAxiomMap(in map[string][]string) map[string][]string {
	if in == nil {
		return nil
	}
	out := make(map[string][]string, len(in))
	for key, values := range in {
		out[key] = append([]string(nil), values...)
	}
	return out
}

func cloneGeneralEvidence(in GeneralEvidence) GeneralEvidence {
	out := in
	out.Sources = make([]GeneralSourceEvidence, len(in.Sources))
	for i := range in.Sources {
		out.Sources[i] = in.Sources[i]
		out.Sources[i].Source = append([]byte(nil), in.Sources[i].Source...)
	}
	out.SemanticIR = append([]byte(nil), in.SemanticIR...)
	out.RuntimeSource = append([]byte(nil), in.RuntimeSource...)
	out.GeneratedTypes = append([]byte(nil), in.GeneratedTypes...)
	out.GeneratedImplementation = append([]byte(nil), in.GeneratedImplementation...)
	out.LoweringMetadata = append([]byte(nil), in.LoweringMetadata...)
	out.AppModules = make([]GeneralModuleEvidence, len(in.AppModules))
	for i := range in.AppModules {
		out.AppModules[i] = in.AppModules[i]
		out.AppModules[i].Source = append([]byte(nil), in.AppModules[i].Source...)
	}
	out.Contract = append([]byte(nil), in.Contract...)
	out.Manifest = append([]byte(nil), in.Manifest...)
	out.CompileOrder = append([]string(nil), in.CompileOrder...)
	out.Closure = append([]string(nil), in.Closure...)
	out.Axioms = cloneAxiomMap(in.Axioms)
	out.TCB.StandardAxioms = append([]string(nil), in.TCB.StandardAxioms...)
	out.TCB.ObservedStandardAxioms = append([]string(nil), in.TCB.ObservedStandardAxioms...)
	return out
}

func standardAxiomSet() map[string]bool {
	return map[string]bool{
		"propext":          true,
		"Classical.choice": true,
		"Quot.sound":       true,
	}
}

func validateGeneralAxioms(closure []string, report map[string][]string, observed []string) error {
	if len(closure) == 0 {
		return fmt.Errorf("axiom closure is empty")
	}
	if len(report) != len(closure) {
		return fmt.Errorf("axiom report has %d declarations, want %d closure declarations", len(report), len(closure))
	}
	allowed := standardAxiomSet()
	ranks := map[string]int{"propext": 0, "Classical.choice": 1, "Quot.sound": 2}
	seenObserved := make(map[string]bool)
	for _, declaration := range closure {
		values, ok := report[declaration]
		if !ok {
			return fmt.Errorf("axiom report is missing closure declaration %q", declaration)
		}
		previousRank := -1
		for i, value := range values {
			if i > 0 && value == values[i-1] {
				return fmt.Errorf("axiom list for %q contains duplicate %q", declaration, value)
			}
			if !allowed[value] {
				return fmt.Errorf("declaration %q depends on forbidden axiom %q", declaration, value)
			}
			rank := ranks[value]
			if rank <= previousRank {
				return fmt.Errorf("axiom list for %q is not in standard order", declaration)
			}
			previousRank = rank
			seenObserved[value] = true
		}
	}
	wantObserved := make([]string, 0, len(seenObserved))
	for _, name := range []string{"propext", "Classical.choice", "Quot.sound"} {
		if seenObserved[name] {
			wantObserved = append(wantObserved, name)
		}
	}
	if len(observed) != len(wantObserved) {
		return fmt.Errorf("observed standard axioms = %v, want %v", observed, wantObserved)
	}
	for i := range observed {
		if observed[i] != wantObserved[i] {
			return fmt.Errorf("observed standard axioms = %v, want %v", observed, wantObserved)
		}
	}
	return nil
}

func validateGeneralEvidenceBase(evidence *GeneralEvidence, prepared *generalPrepared, tcb runnerTCBView, manifest []byte, manifestSHA [sha256.Size]byte) error {
	if evidence == nil {
		return fmt.Errorf("evidence is nil")
	}
	checks := []struct {
		name string
		got  string
		want string
	}{
		{"spec ID", evidence.SpecID, prepared.binding.ID},
		{"go entrypoint", evidence.GoEntrypoint, prepared.goEntrypoint},
		{"entrypoint", evidence.Entrypoint, prepared.lowered.Entry},
		{"entry name", evidence.EntryName, prepared.lowered.EntryName},
		{"input type", evidence.InputType, prepared.lowered.InputType},
		{"result type", evidence.ResultType, prepared.lowered.ResultType},
		{"package path", evidence.PackagePath, prepared.module.Package.Path},
		{"package name", evidence.PackageName, prepared.module.Package.Name},
		{"binding digest", hexDigest(evidence.BindingSHA256), hexDigest(prepared.bindingSHA)},
		{"app bundle digest", hexDigest(evidence.AppBundleSHA256), hexDigest(prepared.appBundleSHA)},
		{"source digest", hexDigest(evidence.SourceSHA256), hexDigest(prepared.sourceSHA)},
		{"semantic IR digest", hexDigest(evidence.SemanticIRSHA256), hexDigest(prepared.irSHA)},
		{"runtime digest", hexDigest(evidence.RuntimeSHA256), hexDigest(prepared.runtimeSHA)},
		{"generated types digest", hexDigest(evidence.GeneratedTypesSHA256), hexDigest(prepared.generated[1].SHA256)},
		{"generated implementation digest", hexDigest(evidence.GeneratedImplementationSHA256), hexDigest(prepared.generated[2].SHA256)},
		{"lowering metadata digest", hexDigest(evidence.LoweringMetadataSHA256), hexDigest(prepared.lowerMetaSHA)},
		{"contract digest", hexDigest(evidence.ContractSHA256), hexDigest(prepared.contract.SHA256)},
		{"manifest digest", hexDigest(evidence.ManifestSHA256), hexDigest(manifestSHA)},
		{"lean toolchain", evidence.TCB.LeanToolchain, tcb.LeanToolchain},
		{"lean runner", evidence.TCB.LeanRunner, tcb.Runner},
		{"lean executable digest", evidence.TCB.LeanExecutableSHA256, tcb.LeanExecutableSHA256},
		{"workspace binding", evidence.TCB.WorkspaceBinding, tcb.WorkspaceBinding},
	}
	for _, check := range checks {
		if check.got != check.want {
			return fmt.Errorf("%s mismatch: got %q want %q", check.name, check.got, check.want)
		}
	}
	if len(evidence.Sources) != len(prepared.sources) {
		return fmt.Errorf("source evidence count = %d, want %d", len(evidence.Sources), len(prepared.sources))
	}
	for i := range prepared.sources {
		want := prepared.sources[i]
		got := evidence.Sources[i]
		if got.Name != want.Name || got.SHA256 != want.SHA256 || string(got.Source) != string(want.Source) {
			return fmt.Errorf("source evidence %q differs from fresh extraction", want.Name)
		}
	}
	if string(evidence.SemanticIR) != string(prepared.ir) {
		return fmt.Errorf("semantic IR bytes differ from fresh extraction")
	}
	if string(evidence.RuntimeSource) != string(prepared.runtimeSource) {
		return fmt.Errorf("runtime source bytes differ from embedded runtime")
	}
	if string(evidence.GeneratedTypes) != string(prepared.generated[1].Source) {
		return fmt.Errorf("generated types bytes differ from fresh lowering")
	}
	if string(evidence.GeneratedImplementation) != string(prepared.generated[2].Source) {
		return fmt.Errorf("generated implementation bytes differ from fresh lowering")
	}
	if string(evidence.LoweringMetadata) != string(prepared.lowerMeta) {
		return fmt.Errorf("lowering metadata bytes differ from fresh lowering")
	}
	if string(evidence.Contract) != string(prepared.contract.Source) {
		return fmt.Errorf("contract bytes differ from fresh generation")
	}
	if len(evidence.AppModules) != len(prepared.bundleModules) {
		return fmt.Errorf("app module evidence count = %d, want %d", len(evidence.AppModules), len(prepared.bundleModules))
	}
	for i := range prepared.bundleModules {
		want := prepared.bundleModules[i]
		got := evidence.AppModules[i]
		if got.Name != want.Name || got.SHA256 != want.SHA256 || string(got.Source) != string(want.Source) {
			return fmt.Errorf("app module evidence %q differs from exact binding bytes", want.Name)
		}
	}
	if err := validateGeneralAxioms(prepared.closure, evidence.Axioms, evidence.TCB.ObservedStandardAxioms); err != nil {
		return err
	}
	if string(evidence.Manifest) != string(manifest) {
		return fmt.Errorf("evidence manifest differs from freshly recomputed manifest")
	}
	return nil
}

// runnerTCBView is a small adapter so general evidence validation can compare
// the pinned runner identity without depending on private runner internals.
type runnerTCBView struct {
	Runner               string
	LeanToolchain        string
	LeanExecutable       string
	LeanExecutableSHA256 string
	ELANHome             string
	WorkspaceBinding     string
}

func tcbFromRunner(runner *secureBundleRunner) runnerTCBView {
	if runner == nil {
		return runnerTCBView{}
	}
	tcb := runner.TCB()
	return runnerTCBView{
		Runner:               tcb.Runner,
		LeanToolchain:        tcb.LeanToolchain,
		LeanExecutable:       tcb.LeanExecutable,
		LeanExecutableSHA256: tcb.LeanExecutableSHA256,
		ELANHome:             tcb.ELANHome,
		WorkspaceBinding:     tcb.WorkspaceBinding,
	}
}

// VerifyGeneralSpecBundle executes the complete fail-closed pipeline and
// returns authenticated evidence only on success.
func VerifyGeneralSpecBundle(ctx context.Context, fn any, binding GeneralSpecBinding) (evidence GeneralEvidence, retErr error) {
	if ctx == nil {
		return GeneralEvidence{}, fmt.Errorf("context is nil")
	}
	prepared, err := prepareGeneral(fn, binding)
	if err != nil {
		return GeneralEvidence{}, err
	}
	runner, _, err := newSecureBundleRunner(bundleRunnerOptions{})
	if err != nil {
		return GeneralEvidence{}, fmt.Errorf("initialize secure Lean runner: %w", err)
	}
	if err := runner.VerifyVersion(ctx); err != nil {
		return GeneralEvidence{}, fmt.Errorf("verify pinned Lean version: %w", err)
	}
	options := leanbundle.Options{
		Toolchain: runner.Toolchain(),
		Runner:    runner,
		Timeout:   defaultSecureBundleRunnerTimeout,
	}
	result, err := leanbundle.RunCheck(ctx, options, leanbundle.CheckRequest{
		GeneratedModules: prepared.generated,
		App:              prepared.bundle,
		Contract:         leanbundle.ContractSpec{Entry: prepared.lowered.EntryName},
		AuditClosure:     prepared.closure,
	})
	if err != nil {
		return GeneralEvidence{}, fmt.Errorf("run Lean bundle check: %w", err)
	}
	if result.Contract.Name != leanbundle.ModuleCheck || result.Contract.SHA256 != prepared.contract.SHA256 {
		return GeneralEvidence{}, fmt.Errorf("Lean bundle check returned a different contract module")
	}
	observedTCB := tcbFromRunner(runner)
	standard := []string{"propext", "Classical.choice", "Quot.sound"}
	if err := validateGeneralAxioms(prepared.closure, result.Axioms.Axioms, result.Axioms.ObservedStandardAxioms); err != nil {
		return GeneralEvidence{}, err
	}
	tcb := GeneralTCBEvidence{
		FunctionResolution:     "runtime.FuncForPC + go/packages + go/ssa declaration resolution",
		SemanticExtraction:     gosem.Schema + " deterministic semantic IR",
		Lowering:               leanlower.Schema + " deterministic GoTTGenerated.Types/Implementation",
		LeanBundle:             "leanbundle v1 phased independent specification/proof/check/axiom audit",
		LeanToolchain:          observedTCB.LeanToolchain,
		LeanRunner:             observedTCB.Runner,
		LeanExecutable:         observedTCB.LeanExecutable,
		LeanExecutableSHA256:   observedTCB.LeanExecutableSHA256,
		ELANHome:               observedTCB.ELANHome,
		WorkspaceBinding:       observedTCB.WorkspaceBinding,
		StandardAxioms:         append([]string(nil), standard...),
		ObservedStandardAxioms: append([]string(nil), result.Axioms.ObservedStandardAxioms...),
	}
	manifestStruct, err := generalManifestFor(prepared, result.CompileOrder, prepared.closure, result.Axioms.Axioms, tcb)
	if err != nil {
		return GeneralEvidence{}, err
	}
	manifestBytes, err := json.Marshal(&manifestStruct)
	if err != nil {
		return GeneralEvidence{}, fmt.Errorf("marshal evidence manifest: %w", err)
	}
	manifestSHA := hashDigestBytes(manifestBytes)
	evidence = GeneralEvidence{
		SpecID:                        prepared.binding.ID,
		BindingSHA256:                 prepared.bindingSHA,
		GoEntrypoint:                  prepared.goEntrypoint,
		Entrypoint:                    prepared.lowered.Entry,
		EntryName:                     prepared.lowered.EntryName,
		InputType:                     prepared.lowered.InputType,
		ResultType:                    prepared.lowered.ResultType,
		PackagePath:                   prepared.module.Package.Path,
		PackageName:                   prepared.module.Package.Name,
		Sources:                       prepared.sources,
		SourceSHA256:                  prepared.sourceSHA,
		SemanticIR:                    append([]byte(nil), prepared.ir...),
		SemanticIRSHA256:              prepared.irSHA,
		RuntimeSource:                 append([]byte(nil), prepared.runtimeSource...),
		RuntimeSHA256:                 prepared.runtimeSHA,
		GeneratedTypes:                append([]byte(nil), prepared.generated[1].Source...),
		GeneratedTypesSHA256:          prepared.generated[1].SHA256,
		GeneratedImplementation:       append([]byte(nil), prepared.generated[2].Source...),
		GeneratedImplementationSHA256: prepared.generated[2].SHA256,
		LoweringMetadata:              append([]byte(nil), prepared.lowerMeta...),
		LoweringMetadataSHA256:        prepared.lowerMetaSHA,
		AppModules:                    generalAppModuleEvidence(prepared.bundleModules),
		AppBundleSHA256:               prepared.appBundleSHA,
		Contract:                      append([]byte(nil), prepared.contract.Source...),
		ContractSHA256:                prepared.contract.SHA256,
		Manifest:                      manifestBytes,
		ManifestSHA256:                manifestSHA,
		CompileOrder:                  append([]string(nil), result.CompileOrder...),
		Closure:                       append([]string(nil), prepared.closure...),
		Axioms:                        cloneAxiomMap(result.Axioms.Axioms),
		TCB:                           tcb,
	}
	if err := ReauthenticateGeneralEvidence(ctx, fn, binding, evidence); err != nil {
		return GeneralEvidence{}, fmt.Errorf("reauthenticate evidence: %w", err)
	}
	return cloneGeneralEvidence(evidence), nil
}

// ReauthenticateGeneralEvidence independently re-resolves the function,
// re-extracts/re-hashes source and semantic IR, re-lowers, validates the exact
// spec bundle and generated contract, revalidates the axiom closure report,
// and re-discovers the pinned runner identity. Any mismatch fails closed.
func ReauthenticateGeneralEvidence(ctx context.Context, fn any, binding GeneralSpecBinding, evidence GeneralEvidence) error {
	if ctx == nil {
		return fmt.Errorf("context is nil")
	}
	prepared, err := prepareGeneral(fn, binding)
	if err != nil {
		return err
	}
	if evidence.SpecID == "" {
		return fmt.Errorf("evidence is empty")
	}
	if err := validateGeneralAxioms(prepared.closure, evidence.Axioms, evidence.TCB.ObservedStandardAxioms); err != nil {
		return err
	}
	runner, _, err := newSecureBundleRunner(bundleRunnerOptions{})
	if err != nil {
		return fmt.Errorf("initialize secure Lean runner: %w", err)
	}
	if err := runner.VerifyVersion(ctx); err != nil {
		return fmt.Errorf("verify pinned Lean version: %w", err)
	}
	view := tcbFromRunner(runner)
	if evidence.TCB.LeanExecutable != view.LeanExecutable || evidence.TCB.ELANHome != view.ELANHome {
		return fmt.Errorf("pinned runner identity differs from freshly discovered toolchain")
	}
	manifestStruct, err := generalManifestFor(prepared, evidence.CompileOrder, evidence.Closure, evidence.Axioms, evidence.TCB)
	if err != nil {
		return err
	}
	manifestBytes, err := json.Marshal(&manifestStruct)
	if err != nil {
		return fmt.Errorf("marshal recomputed manifest: %w", err)
	}
	manifestSHA := hashDigestBytes(manifestBytes)
	if err := validateGeneralEvidenceBase(&evidence, prepared, view, manifestBytes, manifestSHA); err != nil {
		return err
	}
	if !reflect.DeepEqual(evidence.Closure, prepared.closure) {
		return fmt.Errorf("evidence closure differs from default contract closure")
	}
	if !containsAll(evidence.CompileOrder, []string{
		leanruntime.ModuleName,
		leanlower.TypesModuleName,
		leanlower.ImplementationModule,
		leanbundle.ModuleAppSpec,
		leanbundle.ModuleSpecPhaseCheck,
		leanbundle.ModuleAppSpecProof,
		leanbundle.ModuleCheck,
	}) {
		return fmt.Errorf("evidence compile order omits a required contract module")
	}
	return nil
}

// Small local comparisons avoid importing reflect in this file's hot path;
// reflect.DeepEqual is intentionally used by the public facade as well.
func equalStrings(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func containsAll(have, required []string) bool {
	set := make(map[string]bool, len(have))
	for _, value := range have {
		set[value] = true
	}
	for _, value := range required {
		if !set[value] {
			return false
		}
	}
	return true
}
