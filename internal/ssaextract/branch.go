package ssaextract

import (
	"encoding/hex"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"reflect"
	"runtime"

	"github.com/DustinEwan/GoTT/internal/ir"
	branchproof "github.com/DustinEwan/GoTT/internal/proofs/branch"
)

const (
	branchPackagePath = "github.com/DustinEwan/GoTT/examples/branch"
	branchFunctionID  = branchPackagePath + ".Toggle"
	// branchSourceSHA256 pins the complete production source, including its
	// declaration and body. It is staleness metadata, not a proof rule.
	branchSourceSHA256 = "c0559376d85c318cf6e5a12c05d0f65cbb57dd398814ccf0db974f6f38b9f450"
)

// CheckBranchRefinement checks a certificate only against the pinned
// production Toggle function. It always performs the source, identity, CFG,
// root, mapping, and independent-property checks; it has no generic or
// synthetic fallback.
func CheckBranchRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error {
	return checkBranchRefinement(fn, want, mapping, property)
}

func checkBranchRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property) error {
	return checkBranchRefinementWithResolver(fn, want, mapping, property, resolveBranchSource)
}

func checkBranchRefinementWithResolver(fn *ir.Function, want Entrypoint, mapping *Mapping, property Property, resolve refinementSourceResolver) error {
	// Preflight is deliberately first, including for the direct pinned API.
	if err := preflightRefinementFunction(fn); err != nil {
		return err
	}
	if mapping == nil {
		return fmt.Errorf("%w: nil mapping", ErrMapping)
	}

	sourcePath, err := resolve()
	if err != nil {
		return fmt.Errorf("%w: resolve production branch source: %v", ErrIdentity, err)
	}
	actualSource, err := ir.HashFile(sourcePath)
	if err != nil {
		return fmt.Errorf("%w: hash production branch: %v", ErrIdentity, err)
	}
	if hex.EncodeToString(actualSource.SHA256[:]) != branchSourceSHA256 {
		return fmt.Errorf("%w: production branch SHA-256 is %x, want %s", ErrIdentity, actualSource.SHA256, branchSourceSHA256)
	}

	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, sourcePath, nil, 0)
	if err != nil {
		return fmt.Errorf("%w: parse production branch: %v", ErrIdentity, err)
	}
	declaration, parameterSources, err := parseBranchDeclaration(file, fset)
	if err != nil {
		return fmt.Errorf("%w: %v", ErrIdentity, err)
	}
	declarationPosition := fset.PositionFor(declaration.Name.Pos(), false)
	expected := Entrypoint{
		PackagePath: branchPackagePath,
		Name:        "Toggle",
		ID:          branchFunctionID,
		Signature: ir.Signature{
			Params:  []ir.Type{ir.TypeBool, ir.TypeBool},
			Results: []ir.Type{ir.TypeBool},
		},
		Source: actualSource,
		Position: ir.SourcePos{
			File:   declarationPosition.Filename,
			Line:   declarationPosition.Line,
			Column: declarationPosition.Column,
		},
	}
	fnEntry := Entrypoint{
		PackagePath: fn.PackagePath,
		Name:        fn.Name,
		ID:          fn.ID,
		Signature:   fn.Signature,
		Source:      fn.Source,
		Position:    fn.Position,
	}
	if !guardEntryMatches(fnEntry, expected) {
		return fmt.Errorf("%w: extracted Toggle identity or declaration differs from production source", ErrIdentity)
	}

	bindings, err := branchParameterBindings(fn, parameterSources, sourcePath)
	if err != nil {
		return err
	}
	expected.Params = bindings
	if !guardEntryMatches(want, expected) {
		return fmt.Errorf("%w: want entrypoint differs from pinned Toggle", ErrIdentity)
	}
	if !guardEntryMatches(mapping.Entry, expected) {
		return fmt.Errorf("%w: mapping entrypoint differs from pinned Toggle", ErrMapping)
	}
	if mapping.Root == nil {
		return fmt.Errorf("%w: nil root", ErrMapping)
	}
	if err := checkBranchCFG(fn, bindings); err != nil {
		return err
	}
	if err := validateWholeInputSourceProvenance(fn, want); err != nil {
		return err
	}

	// The certificate checker independently derives every local rule, including
	// the predecessor-specific phi choice on each merge path.
	checker, err := newCertificateChecker(fn, bindings)
	if err != nil {
		return err
	}
	if err := checker.checkRoot(mapping.Root); err != nil {
		return err
	}
	if !reflect.DeepEqual(mapping.Root.Term, branchproof.ToggleTerm()) {
		return fmt.Errorf("%w: root is not structurally ToggleTerm", ErrMapping)
	}

	// Do not permit a caller-selected self-property or a weaker altered property
	// to replace the independent model certificate.
	pinnedProperty := Property{Expected: branchproof.ExpectedTerm(), Proof: branchproof.ToggleCertificate()}
	if !reflect.DeepEqual(property, pinnedProperty) {
		return fmt.Errorf("%w: property differs from the pinned Toggle property", ErrMapping)
	}
	return checkProperty(checker.ttEnv, mapping.Root.Term, pinnedProperty)
}

func resolveBranchSource() (string, error) {
	_, thisFile, _, ok := runtime.Caller(0)
	if !ok || thisFile == "" {
		return "", errors.New("could not locate branch.go")
	}
	root := filepath.Clean(filepath.Join(filepath.Dir(thisFile), "..", ".."))
	sourcePath, err := filepath.Abs(filepath.Join(root, "examples", "branch", "branch.go"))
	if err != nil {
		return "", fmt.Errorf("resolve production branch source: %w", err)
	}
	if _, err := os.Stat(sourcePath); err != nil {
		return "", fmt.Errorf("stat production branch source: %w", err)
	}
	return filepath.Clean(sourcePath), nil
}

func parseBranchDeclaration(file *ast.File, fset *token.FileSet) (*ast.FuncDecl, []guardParameterSource, error) {
	if file == nil || file.Name == nil || file.Name.Name != "branch" {
		return nil, nil, errors.New("production branch has the wrong package")
	}
	var declaration *ast.FuncDecl
	for _, decl := range file.Decls {
		candidate, ok := decl.(*ast.FuncDecl)
		if !ok || candidate.Recv != nil || candidate.Name.Name != "Toggle" {
			continue
		}
		if declaration != nil {
			return nil, nil, errors.New("production branch has duplicate Toggle declarations")
		}
		declaration = candidate
	}
	if declaration == nil || declaration.Type == nil || declaration.Type.Params == nil {
		return nil, nil, errors.New("production branch has no package-level Toggle declaration")
	}
	if declaration.Type.TypeParams != nil {
		return nil, nil, errors.New("production Toggle must not be generic")
	}

	var sources []guardParameterSource
	for _, field := range declaration.Type.Params.List {
		if !isBoolSyntax(field.Type) || len(field.Names) == 0 {
			return nil, nil, errors.New("Toggle parameters must be named Bool parameters")
		}
		for _, name := range field.Names {
			position := fset.PositionFor(name.Pos(), false)
			sources = append(sources, guardParameterSource{
				name: name.Name,
				position: ir.SourcePos{
					File:   position.Filename,
					Line:   position.Line,
					Column: position.Column,
				},
			})
		}
	}
	if len(sources) != 2 || sources[0].name != "condition" || sources[1].name != "value" {
		return nil, nil, errors.New("Toggle declaration must bind condition then value")
	}
	if declaration.Type.Results == nil || len(declaration.Type.Results.List) != 1 {
		return nil, nil, errors.New("Toggle must have one result")
	}
	result := declaration.Type.Results.List[0]
	if len(result.Names) != 0 || !isBoolSyntax(result.Type) {
		return nil, nil, errors.New("Toggle result must be an unnamed Bool")
	}
	return declaration, sources, nil
}

func branchParameterBindings(fn *ir.Function, sources []guardParameterSource, sourcePath string) ([]ParameterBinding, error) {
	ordered := functionParameters(fn)
	if len(ordered) != len(sources) {
		return nil, fmt.Errorf("%w: Toggle has %d IR parameters, want %d", ErrMapping, len(ordered), len(sources))
	}
	bindings := make([]ParameterBinding, len(sources))
	for i, source := range sources {
		var matches []*ir.Value
		for _, value := range fn.Values {
			if value.Kind == ir.ValueParameter && sourcePositionMatches(value.Source, source.position, sourcePath) {
				matches = append(matches, value)
			}
		}
		if len(matches) != 1 {
			return nil, fmt.Errorf("%w: parameter %s has %d source-position matches, want 1", ErrMapping, source.name, len(matches))
		}
		if matches[0] != ordered[i] {
			return nil, fmt.Errorf("%w: parameter %s is not in signature order", ErrMapping, source.name)
		}
		bindings[i] = ParameterBinding{Value: matches[0].ID, Name: source.name}
	}
	return bindings, nil
}

// checkBranchCFG pins the actual extracted four-block graph. The merge is b2
// in the extractor's block order even though the false arm is b3; arm identity
// comes from the ordered entry successors, not from stored block order alone.
func checkBranchCFG(fn *ir.Function, bindings []ParameterBinding) error {
	if len(bindings) != 2 {
		return fmt.Errorf("%w: Toggle needs condition and value bindings", ErrMapping)
	}
	ordered := functionParameters(fn)
	if len(ordered) != 2 || ordered[0].ID != bindings[0].Value || ordered[1].ID != bindings[1].Value {
		return fmt.Errorf("%w: Toggle parameters are not in condition,value signature order", ErrMapping)
	}
	condition, value := ordered[0], ordered[1]
	if len(fn.Blocks) != 4 || fn.Entry == nil || fn.Entry.ID != "b0" || fn.Blocks[0] != fn.Entry {
		return fmt.Errorf("%w: Toggle must have exactly four extracted blocks with b0 as the first entry", ErrMapping)
	}
	entry := fn.Entry
	if len(entry.Instructions) != 1 || entry.Instructions[0].Op != ir.OpBranch || entry.Instructions[0].Result != nil {
		return fmt.Errorf("%w: Toggle entry must contain only a branch", ErrMapping)
	}
	branch := entry.Instructions[0]
	if len(branch.Operands) != 1 || branch.Operands[0] != condition {
		return fmt.Errorf("%w: Toggle entry branch must use source-bound condition", ErrMapping)
	}
	if len(entry.Successors) != 2 || entry.Successors[0] == nil || entry.Successors[1] == nil || entry.Successors[0] == entry.Successors[1] {
		return fmt.Errorf("%w: Toggle branch must have distinct true and false successors", ErrMapping)
	}
	trueBlock, falseBlock := entry.Successors[0], entry.Successors[1]
	if trueBlock == entry || falseBlock == entry || trueBlock == falseBlock {
		return fmt.Errorf("%w: Toggle branch destinations do not form the pinned four-block CFG", ErrMapping)
	}
	if trueBlock.ID != "b1" || falseBlock.ID != "b3" || fn.Blocks[1] != trueBlock || fn.Blocks[3] != falseBlock {
		return fmt.Errorf("%w: Toggle arms do not match extracted b1/b3 order", ErrMapping)
	}
	if len(trueBlock.Instructions) != 2 || len(trueBlock.Successors) != 1 {
		return fmt.Errorf("%w: Toggle true arm must contain Not/jump and one successor", ErrMapping)
	}
	notInstruction, trueJump := trueBlock.Instructions[0], trueBlock.Instructions[1]
	if notInstruction.Op != ir.OpNot || notInstruction.Result == nil || notInstruction.Result.Kind != ir.ValueInstruction ||
		notInstruction.Result.Type != ir.TypeBool || len(notInstruction.Operands) != 1 || notInstruction.Operands[0] != value {
		return fmt.Errorf("%w: Toggle true arm must negate source-bound value", ErrMapping)
	}
	notValue := notInstruction.Result
	if trueJump.Op != ir.OpJump || trueJump.Result != nil || len(trueJump.Operands) != 0 {
		return fmt.Errorf("%w: Toggle true arm second instruction must be a jump", ErrMapping)
	}
	merge := trueBlock.Successors[0]
	if merge == nil || merge == entry || merge == trueBlock || merge == falseBlock {
		return fmt.Errorf("%w: Toggle true arm has an invalid merge successor", ErrMapping)
	}
	if len(falseBlock.Instructions) != 1 || len(falseBlock.Successors) != 1 || falseBlock.Successors[0] != merge {
		return fmt.Errorf("%w: Toggle false arm must be one jump to the same merge", ErrMapping)
	}
	falseJump := falseBlock.Instructions[0]
	if falseJump.Op != ir.OpJump || falseJump.Result != nil || len(falseJump.Operands) != 0 {
		return fmt.Errorf("%w: Toggle false arm instruction must be a jump", ErrMapping)
	}
	if merge.ID != "b2" || fn.Blocks[2] != merge {
		return fmt.Errorf("%w: Toggle merge must be extracted b2 in stored block order", ErrMapping)
	}
	if len(merge.Instructions) != 2 || len(merge.Successors) != 0 {
		return fmt.Errorf("%w: Toggle merge must contain phi/return and no successors", ErrMapping)
	}
	phiInstruction, returnInstruction := merge.Instructions[0], merge.Instructions[1]
	if phiInstruction.Op != ir.OpPhi || phiInstruction.Result == nil || phiInstruction.Phi == nil ||
		phiInstruction.Result.Kind != ir.ValuePhi || phiInstruction.Result.Type != ir.TypeBool ||
		phiInstruction.Phi.Result != phiInstruction.Result || len(phiInstruction.Operands) != 0 || len(phiInstruction.Phi.Inputs) != 2 {
		return fmt.Errorf("%w: Toggle merge first instruction must be a two-input Boolean phi", ErrMapping)
	}
	inputs := phiInstruction.Phi.Inputs
	if inputs[0].Block != trueBlock || inputs[0].Value != notValue ||
		inputs[1].Block != falseBlock || inputs[1].Value != value {
		return fmt.Errorf("%w: Toggle phi input order differs from fresh extraction: want [(true arm,%s),(false arm,%s)]", ErrMapping, notValue.ID, value.ID)
	}
	if returnInstruction.Op != ir.OpReturn || returnInstruction.Result != nil ||
		len(returnInstruction.Operands) != 1 || returnInstruction.Operands[0] != phiInstruction.Result {
		return fmt.Errorf("%w: Toggle merge second instruction must return the phi result", ErrMapping)
	}
	if err := checkPinnedExtractedValues(fn, "Toggle", condition, value, notValue, phiInstruction.Result); err != nil {
		return err
	}
	if err := checkAcyclicReachableCFG(fn); err != nil {
		return err
	}
	return nil
}

// isBranchIdentity treats any retained production Toggle identity component as
// a production claim. Coordinated tampering therefore cannot select a weaker
// generic path.
func isBranchIdentity(packagePath, name, id string) bool {
	return packagePath == branchPackagePath || name == "Toggle" || id == branchFunctionID
}

// shouldCheckBranchRefinement is the branch-aware dispatch guard shared by the
// generic and synthetic APIs. It uses all retained provenance, not just the
// function entrypoint, before considering the synthetic exception.
func shouldCheckBranchRefinement(fn *ir.Function, want Entrypoint, mapping *Mapping, allowSynthetic bool) (bool, error) {
	return shouldCheckBranchRefinementWithResolver(fn, want, mapping, allowSynthetic, resolveBranchSource)
}

func shouldCheckBranchRefinementWithResolver(fn *ir.Function, want Entrypoint, mapping *Mapping, allowSynthetic bool, resolve refinementSourceResolver) (bool, error) {
	return shouldCheckBranchRefinementWithResolverAndFallback(fn, want, mapping, allowSynthetic, resolve, false)
}

func shouldCheckBranchRefinementWithResolverAndFallback(fn *ir.Function, want Entrypoint, mapping *Mapping, allowSynthetic bool, resolve refinementSourceResolver, deferFallback bool) (bool, error) {
	if mapping == nil {
		return false, nil
	}
	if isBranchIdentity(fn.PackagePath, fn.Name, fn.ID) ||
		isBranchIdentity(want.PackagePath, want.Name, want.ID) ||
		isBranchIdentity(mapping.Entry.PackagePath, mapping.Entry.Name, mapping.Entry.ID) {
		return true, nil
	}
	pinnedShape := hasBranchPinnedShape(fn)
	metadata := inspectRefinementSourceMetadata(fn, want, mapping.Entry)
	if !metadata.present && allowSynthetic && !pinnedShape {
		// Only a genuinely different, completely metadata-free non-production
		// shape may use the synthetic exception. Production-shaped IR must still
		// resolve and enter the pinned checker, which rejects erased identity.
		if deferFallback {
			return false, nil
		}
		if err := checkAcyclicReachableCFG(fn); err != nil {
			return false, err
		}
		return false, nil
	}
	branchSource, err := resolve()
	if err != nil {
		return false, fmt.Errorf("%w: resolve production branch source: %v", ErrIdentity, err)
	}
	for _, path := range metadata.paths {
		matches, err := matchProductionSourcePath(path, branchSource)
		if err != nil {
			return false, err
		}
		if matches {
			return true, nil
		}
	}
	if !pinnedShape {
		return false, nil
	}
	// A branch shape fails closed to pinned checking even after all provenance
	// is erased; the synthetic exception is limited to other shapes.
	return true, nil
}
