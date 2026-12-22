package leanbridge

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"go/types"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"strconv"
	"strings"
	"unicode/utf8"

	"github.com/DustinEwan/GoTT/internal/ir"
	"golang.org/x/mod/module"
	"golang.org/x/tools/go/packages"
)

const (
	appOwnedInt64Min = "-9223372036854775808"
	appOwnedInt64Max = "9223372036854775807"
)

var (
	appOwnedIDPattern           = regexp.MustCompile(`^[A-Za-z0-9][A-Za-z0-9._:-]*$`)
	appOwnedDeclPattern         = regexp.MustCompile(`^[A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*$`)
	appOwnedHashPattern         = regexp.MustCompile(`^[0-9a-f]{64}$`)
	appOwnedHeaderPattern       = regexp.MustCompile(`\A/-\s*Exact bounded signed int64 entrypoint:\s*\x60([A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*) \(arg0 : Int\) : Bool\x60, with\s*\x60([A-Za-z_][A-Za-z0-9_]*)\x60 in\s*\x60\[(-?[0-9]+), (-?[0-9]+)\](?:\x60\.|\.\x60)`)
	appOwnedDefPattern          = regexp.MustCompile(`\Adef ([A-Z][A-Za-z0-9_]*(?:\.[A-Z][A-Za-z0-9_]*)*) \(([A-Za-z_][A-Za-z0-9_]*) : Int\) : Bool := if ([A-Za-z_][A-Za-z0-9_]*) < \((-?(?:0|[1-9][0-9]*)) : Int\) then false else true\z`)
	appOwnedForbiddenProofToken = regexp.MustCompile(`(^|[[:space:](])(sorry|admit|axiom)([[:space:](:]|$)`)
)

type appOwnedSpecMetadata struct {
	implementationDeclaration string
	specificationDeclaration  string
	proofDeclaration          string
	parameter                 string
	functionName              string
	id                        string
	constant                  int64
	domain                    appSemanticDomain
}

// appOwnedBindingOperations is a test seam only. Production uses the real
// resolver and source reader; callers cannot supply a registry or resolver.
type appOwnedBindingOperations struct {
	intSize  int
	resolve  func(any) (*ResolvedFunction, error)
	readFile func(string) ([]byte, error)
}

// bindAppEntrypoint authenticates an app-owned specification and binds it to
// one supported Go entrypoint. It deliberately does not execute Lean or return
// a verification result. The fixed RestartCap path remains separate.
func bindAppEntrypoint(fn any, binding SpecBinding) (*appEntrypointBinding, error) {
	return bindAppEntrypointWithOperations(fn, binding, appOwnedBindingOperations{
		intSize:  strconv.IntSize,
		resolve:  ResolveFunction,
		readFile: os.ReadFile,
	})
}

func bindAppEntrypointWithOperations(fn any, binding SpecBinding, operations appOwnedBindingOperations) (*appEntrypointBinding, error) {
	if operations.intSize != 64 {
		return nil, verificationUnsupportedMessage("app binding requires strconv.IntSize == 64 before extraction; got %d", operations.intSize)
	}
	if operations.resolve == nil {
		return nil, verificationUnsupportedMessage("app binding resolver is nil")
	}
	if operations.readFile == nil {
		return nil, verificationUnsupportedMessage("app binding source reader is nil")
	}

	// Authentication and domain parsing are deliberately completed before the
	// resolver can extract SSA. SpecFile is source text, never a path.
	specBytes := []byte(binding.SpecFile)
	metadata, err := authenticateAppOwnedSpec(binding, specBytes)
	if err != nil {
		return nil, verificationUnsupportedError("app specification authentication/domain", err)
	}

	resolved, err := operations.resolve(fn)
	if err != nil {
		return nil, verificationUnsupportedError("app binding resolve function", err)
	}
	if err := validateAppOwnedResolvedFunction(fn, resolved, metadata); err != nil {
		return nil, verificationUnsupportedError("app binding identity/signature/SSA", err)
	}

	// ResolveFunction hashes the bytes it extracted. Re-read the resolved path
	// and require the same digest so a source change cannot be paired with old
	// IR after extraction.
	sourceBytes, err := operations.readFile(resolved.IR.Source.Path)
	if err != nil {
		return nil, verificationUnsupportedError("app binding re-read resolved source", err)
	}
	if len(sourceBytes) == 0 || sha256.Sum256(sourceBytes) != resolved.IR.Source.SHA256 {
		return nil, verificationUnsupportedMessage("app binding re-read source is empty or its hash differs from resolved extraction")
	}

	if _, err := appSemanticDomainJSON(metadata.domain); err != nil {
		return nil, verificationUnsupportedError("app binding canonical domain", err)
	}
	domainDigest := appSemanticDomainDigest(metadata.domain)
	return &appEntrypointBinding{
		Spec:                      binding,
		Implementation:            fn,
		Resolved:                  resolved,
		SpecBytes:                 append([]byte(nil), specBytes...),
		Domain:                    metadata.domain,
		DomainSHA256:              domainDigest,
		SpecificationDeclaration:  metadata.specificationDeclaration,
		ImplementationDeclaration: metadata.implementationDeclaration,
		ProofDeclaration:          metadata.proofDeclaration,
	}, nil
}

func authenticateAppOwnedSpec(binding SpecBinding, specBytes []byte) (appOwnedSpecMetadata, error) {
	if binding.ID == "" || !appOwnedIDPattern.MatchString(binding.ID) {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec ID must be a non-empty conservative identifier")
	}
	// The fixed ID names a different, reviewed binding. Allowing it here would
	// create a second route to the fixed RestartCap proof with different bytes.
	if binding.ID == GOTTRestartCapReachedSpecID {
		return appOwnedSpecMetadata{}, fmt.Errorf("fixed RestartCap spec ID is not valid for an app-owned binding")
	}
	if binding.SpecFile == "" {
		return appOwnedSpecMetadata{}, fmt.Errorf("embedded spec text is empty")
	}
	if !utf8.ValidString(binding.SpecFile) || strings.ContainsRune(binding.SpecFile, '\x00') {
		return appOwnedSpecMetadata{}, fmt.Errorf("embedded spec text is not valid UTF-8 source")
	}
	if !appOwnedHashPattern.MatchString(binding.SpecSHA256) {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec SHA256 must be exactly 64 lowercase hexadecimal digits")
	}
	digest := sha256.Sum256(specBytes)
	if hex.EncodeToString(digest[:]) != binding.SpecSHA256 {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec SHA256 does not match embedded spec bytes")
	}
	metadata, err := parseAppOwnedSpec(binding.SpecFile, specBytes)
	if err != nil {
		return appOwnedSpecMetadata{}, err
	}
	if binding.ID != metadata.id {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec ID %q does not match the specification identity %q", binding.ID, metadata.id)
	}
	return metadata, nil
}

// parseAppOwnedSpec recognizes the small, explicit spec format supported by
// this slice. It is intentionally stricter than accepting arbitrary Lean text:
// the header, definition, theorem signature, and parameter/domain must all
// agree before any Go SSA is extracted.
func parseAppOwnedSpec(spec string, specBytes []byte) (appOwnedSpecMetadata, error) {
	if len(specBytes) == 0 || spec == "" {
		return appOwnedSpecMetadata{}, fmt.Errorf("empty spec")
	}
	if strings.ContainsRune(spec, '\r') {
		return appOwnedSpecMetadata{}, fmt.Errorf("CRLF spec text is unsupported; use exact canonical LF source")
	}
	headerEnd := strings.Index(spec, "-/")
	if headerEnd < 0 || !strings.HasPrefix(spec, "/-") {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec must start with one closed header comment")
	}
	header := spec[:headerEnd+2]
	matches := appOwnedHeaderPattern.FindStringSubmatch(header)
	if matches == nil || len(matches) != 5 {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec header does not declare the supported signed-int64 entrypoint")
	}
	if matches[3] != appOwnedInt64Min || matches[4] != appOwnedInt64Max {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec bounds must be the complete signed int64 domain")
	}
	implementationDeclaration := matches[1]
	parameter := matches[2]
	if !appOwnedDeclPattern.MatchString(implementationDeclaration) {
		return appOwnedSpecMetadata{}, fmt.Errorf("unsupported implementation declaration name")
	}
	remainder := spec[headerEnd+2:]
	remainder = strings.TrimLeft(remainder, " \t\n")
	if remainder == "" {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec has no definition or theorem")
	}

	theoremStart := strings.Index(remainder, "theorem")
	if theoremStart < 0 {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec definition must be followed by a theorem")
	}
	// Whitespace between Lean tokens is not semantic. Normalize it only for
	// this small grammar so both one-line and conventional multiline defs are
	// accepted without accepting extra declarations or commands.
	definition := strings.Join(strings.Fields(remainder[:theoremStart]), " ")
	defMatches := appOwnedDefPattern.FindStringSubmatch(definition)
	if defMatches == nil || len(defMatches) != 5 {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec must contain exactly one supported comparison definition")
	}
	specificationDeclaration := defMatches[1]
	if defMatches[2] != parameter || defMatches[3] != parameter {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec definition parameter does not match header")
	}
	constant, err := strconv.ParseInt(defMatches[4], 10, 64)
	if err != nil {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec threshold is not a signed int64 constant: %w", err)
	}
	if specificationDeclaration == implementationDeclaration {
		return appOwnedSpecMetadata{}, fmt.Errorf("implementation and specification declarations must differ")
	}

	remainder = remainder[theoremStart:]
	if !strings.HasPrefix(remainder, "theorem") {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec must contain one theorem after its definition")
	}
	signatureEnd := strings.Index(remainder, ":= by")
	if signatureEnd < 0 {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec theorem has no proof")
	}
	signature := remainder[:signatureEnd+len(":= by")]
	normalized := strings.Join(strings.Fields(signature), " ")
	theoremPrefix := "theorem "
	if !strings.HasPrefix(normalized, theoremPrefix) {
		return appOwnedSpecMetadata{}, fmt.Errorf("invalid theorem declaration")
	}
	nameEnd := strings.Index(normalized[len(theoremPrefix):], " (")
	if nameEnd < 0 {
		return appOwnedSpecMetadata{}, fmt.Errorf("theorem declaration has no name")
	}
	proofDeclaration := normalized[len(theoremPrefix) : len(theoremPrefix)+nameEnd]
	if !appOwnedDeclPattern.MatchString(proofDeclaration) || proofDeclaration == implementationDeclaration || proofDeclaration == specificationDeclaration {
		return appOwnedSpecMetadata{}, fmt.Errorf("invalid or duplicate theorem declaration")
	}
	expectedSignature := "theorem " + proofDeclaration +
		" (" + parameter + " : Int)" +
		" (_lowerBound : -(" + appOwnedInt64Min[1:] + " : Int) ≤ " + parameter + ")" +
		" (_upperBound : " + parameter + " ≤ " + appOwnedInt64Max + ")" +
		" : " + implementationDeclaration + " " + parameter + " = " + specificationDeclaration + " " + parameter + " := by"
	if normalized != expectedSignature {
		return appOwnedSpecMetadata{}, fmt.Errorf("theorem signature/domain/declarations do not match the spec header and definition")
	}
	proof := remainder[signatureEnd+len(":= by"):]
	if strings.TrimSpace(proof) == "" {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec theorem has an empty proof")
	}
	if appOwnedForbiddenProofToken.MatchString(proof) {
		return appOwnedSpecMetadata{}, fmt.Errorf("spec proof contains an unsupported placeholder or axiom command")
	}

	functionName, specID, err := appOwnedIdentityFromProofDeclaration(proofDeclaration)
	if err != nil {
		return appOwnedSpecMetadata{}, err
	}
	metadata := appOwnedSpecMetadata{
		implementationDeclaration: implementationDeclaration,
		specificationDeclaration:  specificationDeclaration,
		proofDeclaration:          proofDeclaration,
		parameter:                 parameter,
		functionName:              functionName,
		id:                        specID,
		constant:                  constant,
		domain: appSemanticDomain{
			GoType:         "int",
			LeanType:       "Int",
			Representation: "signed-int64",
			Width:          64,
			Signed:         true,
			Min:            appOwnedInt64Min,
			Max:            appOwnedInt64Max,
		},
	}
	if err := validateAppOwnedProof(proof, metadata); err != nil {
		return appOwnedSpecMetadata{}, err
	}
	return metadata, nil
}

// validateAppOwnedProof accepts only the reviewed by_cases/simp/omega proof
// used by the supported signed-int64 lowering. In particular, the proof is the
// entire remainder of the specification: an appended theorem, command, import,
// or native_decide declaration cannot become an unaudited declaration outside
// the three-name closure audited by the runner.
func validateAppOwnedProof(proof string, metadata appOwnedSpecMetadata) error {
	normalized := strings.Join(strings.Fields(proof), " ")
	thresholdForms := []string{
		strconv.FormatInt(metadata.constant, 10),
		fmt.Sprintf("(%d : Int)", metadata.constant),
	}
	simp := "simp [" + metadata.implementationDeclaration + ", " +
		metadata.specificationDeclaration + ", h]"
	for _, threshold := range thresholdForms {
		expected := "by_cases h : " + metadata.parameter + " < " + threshold +
			" · " + simp + " · " + simp + " omega"
		if normalized == expected {
			return nil
		}
	}
	return fmt.Errorf("spec proof must be exactly the reviewed by_cases/simp/omega proof; additional declarations or commands are unsupported")
}

// appOwnedIdentityFromProofDeclaration binds the app ID to the reviewed Lean
// declaration identity. The supported app layout uses
// <Namespace>.<GoFunction>MatchesSpecification and the corresponding
// GOTT-<FUNCTION-WORDS>-001 ID. This prevents a valid hash from being relabeled
// with a different spec ID.
func appOwnedIdentityFromProofDeclaration(declaration string) (string, string, error) {
	const suffix = "MatchesSpecification"
	lastDot := strings.LastIndexByte(declaration, '.')
	name := declaration[lastDot+1:]
	if lastDot < 0 || !strings.HasSuffix(name, suffix) {
		return "", "", fmt.Errorf("theorem declaration does not follow the supported app identity layout")
	}
	functionName := strings.TrimSuffix(name, suffix)
	if functionName == "" || functionName[0] < 'A' || functionName[0] > 'Z' {
		return "", "", fmt.Errorf("theorem declaration does not name an exported Go entrypoint")
	}
	var id strings.Builder
	id.WriteString("GOTT-")
	for i := 0; i < len(functionName); i++ {
		c := functionName[i]
		if c >= 'A' && c <= 'Z' {
			if i > 0 {
				previous := functionName[i-1]
				nextIsLower := i+1 < len(functionName) && functionName[i+1] >= 'a' && functionName[i+1] <= 'z'
				if (previous >= 'a' && previous <= 'z') || (previous >= '0' && previous <= '9') || nextIsLower {
					id.WriteByte('-')
				}
			}
			id.WriteByte(c)
			continue
		}
		if c >= 'a' && c <= 'z' {
			id.WriteByte(c - ('a' - 'A'))
			continue
		}
		if c >= '0' && c <= '9' {
			id.WriteByte(c)
			continue
		}
		return "", "", fmt.Errorf("entrypoint name contains unsupported ID characters")
	}
	id.WriteString("-001")
	return functionName, id.String(), nil
}

func (metadata appOwnedSpecMetadata) specID() string { return metadata.id }

func validateAppOwnedResolvedFunction(value any, resolved *ResolvedFunction, metadata appOwnedSpecMetadata) error {
	if resolved == nil || resolved.IR == nil || resolved.Package == nil || resolved.Function == nil {
		return fmt.Errorf("resolved function, IR, package, or SSA function is missing")
	}
	if reflect.TypeOf(value) != reflect.TypeOf((func(int) bool)(nil)) {
		return fmt.Errorf("supplied value must have exact type func(int) bool, got %T", value)
	}
	if resolved.IR.PackagePath == restartCapPackagePath && resolved.IR.Name == restartCapFunctionName {
		return fmt.Errorf("fixed RestartCapReached binding must use bindRestartCapEntrypoint")
	}
	if err := validateAppOwnedModuleLayout(resolved.Package, resolved.IR.Source.Path); err != nil {
		return err
	}
	pkg := resolved.Package
	if pkg.Types == nil || pkg.Fset == nil || !packageContainsSource(pkg, resolved.IR.Source.Path) {
		return fmt.Errorf("resolved package lacks the authenticated source or type information")
	}
	function := resolved.Function
	object, ok := function.Object().(*types.Func)
	if !ok || object == nil || object.Pkg() == nil || function.Name() != object.Name() ||
		function.Parent() != nil || function.Synthetic != "" || function.Pkg == nil ||
		function.Pkg.Pkg != pkg.Types || object.Pkg() != pkg.Types || pkg.Types.Scope().Lookup(object.Name()) != object {
		return fmt.Errorf("resolved SSA object is not a unique package-level Go declaration")
	}
	if function.Name() == "init" || strings.HasPrefix(function.Name(), "init#") ||
		function.Signature == nil || function.Signature.Recv() != nil || object.Signature().Recv() != nil ||
		!types.Identical(function.Signature, object.Signature()) || !appOwnedGoSignature(function.Signature) ||
		function.Signature.Variadic() || function.Signature.TypeParams() != nil && function.Signature.TypeParams().Len() != 0 ||
		function.TypeParams() != nil && function.TypeParams().Len() != 0 || len(function.TypeArgs()) != 0 || len(function.FreeVars) != 0 {
		return fmt.Errorf("function is a method, wrapper, generic, closure, or unsupported signature")
	}
	extracted := resolved.IR
	if extracted.PackagePath != object.Pkg().Path() || extracted.Name != object.Name() ||
		!appOwnedIRSignature(extracted.Signature) {
		return fmt.Errorf("IR identity or signature does not match resolved Go object")
	}
	if extracted.Source.Path == "" || !filepath.IsAbs(extracted.Source.Path) || filepath.Clean(extracted.Source.Path) != extracted.Source.Path ||
		extracted.Position.File != extracted.Source.Path {
		return fmt.Errorf("resolved source identity is not a canonical absolute path")
	}
	if err := validateAppOwnedSupportedIR(extracted, metadata.constant); err != nil {
		return err
	}
	if object.Name() != metadata.functionName {
		return fmt.Errorf("Go entrypoint %q does not match spec identity %q", object.Name(), metadata.functionName)
	}
	if err := validateAppOwnedSuppliedIdentity(value, resolved); err != nil {
		return err
	}
	return nil
}

func validateAppOwnedModuleLayout(pkg *packages.Package, sourcePath string) error {
	if pkg == nil || pkg.Module == nil {
		return fmt.Errorf("resolved package has no module metadata")
	}
	m := pkg.Module
	if !m.Main || m.Replace != nil || m.Path == "" || module.CheckPath(m.Path) != nil {
		return fmt.Errorf("resolved package does not belong to a supported main module")
	}
	if m.Dir == "" || !filepath.IsAbs(m.Dir) || filepath.Clean(m.Dir) != m.Dir ||
		pkg.Dir == "" || !filepath.IsAbs(pkg.Dir) || filepath.Clean(pkg.Dir) != pkg.Dir {
		return fmt.Errorf("module or package directory is not canonical and absolute")
	}
	if !appOwnedPathWithin(m.Dir, pkg.Dir) || !appOwnedPathWithin(m.Dir, sourcePath) || !appOwnedPathWithin(pkg.Dir, sourcePath) ||
		!appOwnedPathWithinResolved(m.Dir, pkg.Dir) || !appOwnedPathWithinResolved(m.Dir, sourcePath) ||
		!appOwnedPathWithinResolved(pkg.Dir, sourcePath) || !appOwnedPathWithinResolved(m.Dir, m.GoMod) {
		return fmt.Errorf("source or package escapes the resolved module layout")
	}
	if info, err := os.Stat(sourcePath); err != nil || !info.Mode().IsRegular() {
		return fmt.Errorf("resolved source is not a regular file")
	}
	if info, err := os.Stat(m.Dir); err != nil || !info.IsDir() {
		return fmt.Errorf("module directory is not a directory")
	}
	if info, err := os.Stat(pkg.Dir); err != nil || !info.IsDir() {
		return fmt.Errorf("package directory is not a directory")
	}
	if m.GoMod == "" || !filepath.IsAbs(m.GoMod) || filepath.Clean(m.GoMod) != m.GoMod || filepath.Base(m.GoMod) != "go.mod" ||
		!appOwnedPathWithin(m.Dir, m.GoMod) {
		return fmt.Errorf("module go.mod metadata is missing or unsupported")
	}
	if info, err := os.Stat(m.GoMod); err != nil || !info.Mode().IsRegular() {
		return fmt.Errorf("module go.mod is not a regular file")
	}
	if pkg.PkgPath != m.Path && !strings.HasPrefix(pkg.PkgPath, m.Path+"/") && pkg.PkgPath != m.Path+"_test" {
		return fmt.Errorf("package path %q does not belong to module %q", pkg.PkgPath, m.Path)
	}
	return nil
}

func appOwnedPathWithinResolved(base, path string) bool {
	baseResolved, baseErr := filepath.EvalSymlinks(base)
	pathResolved, pathErr := filepath.EvalSymlinks(path)
	return baseErr == nil && pathErr == nil && appOwnedPathWithin(baseResolved, pathResolved)
}

func appOwnedPathWithin(base, path string) bool {
	if base == "" || path == "" || !filepath.IsAbs(base) || !filepath.IsAbs(path) {
		return false
	}
	rel, err := filepath.Rel(base, path)
	return err == nil && rel != ".." && !strings.HasPrefix(rel, ".."+string(filepath.Separator))
}

func validateAppOwnedSuppliedIdentity(value any, resolved *ResolvedFunction) error {
	identity, err := identifyFunction(value)
	if err != nil {
		return fmt.Errorf("supplied function identity: %w", err)
	}
	object, ok := resolved.Function.Object().(*types.Func)
	if !ok || object == nil || identity.name != object.FullName() || identity.file != resolved.IR.Source.Path ||
		identity.source.SHA256 != resolved.IR.Source.SHA256 {
		return fmt.Errorf("supplied function value differs from resolved declaration or source")
	}
	return nil
}

func appOwnedGoSignature(signature *types.Signature) bool {
	if signature == nil || signature.Recv() != nil || signature.Variadic() {
		return false
	}
	return signature.Params().Len() == 1 && signature.Results().Len() == 1 &&
		types.Identical(signature.Params().At(0).Type(), types.Typ[types.Int]) &&
		types.Identical(signature.Results().At(0).Type(), types.Typ[types.Bool])
}

func appOwnedIRSignature(signature ir.Signature) bool {
	return len(signature.Params) == 1 && len(signature.Results) == 1 &&
		signature.Params[0] == ir.TypeInt && signature.Results[0] == ir.TypeBool
}

func validateAppOwnedSupportedIR(function *ir.Function, constant int64) error {
	if function == nil {
		return fmt.Errorf("nil IR function")
	}
	if err := ir.ValidateFunction(function); err != nil {
		return fmt.Errorf("invalid extracted IR: %w", err)
	}
	if len(function.Blocks) != 1 || function.Entry == nil || function.Entry != function.Blocks[0] ||
		len(function.Entry.Successors) != 0 || len(function.Values) != 3 || len(function.Entry.Instructions) != 2 {
		return fmt.Errorf("supported app IR must have one block, three values, and two instructions")
	}
	var parameter, constantValue, result *ir.Value
	for _, value := range function.Values {
		if value == nil {
			return fmt.Errorf("supported app IR contains a nil value")
		}
		switch value.Kind {
		case ir.ValueParameter:
			if parameter != nil {
				return fmt.Errorf("supported app IR has multiple parameters")
			}
			parameter = value
		case ir.ValueConstant:
			if constantValue != nil {
				return fmt.Errorf("supported app IR has multiple constants")
			}
			constantValue = value
		case ir.ValueInstruction:
			if result != nil {
				return fmt.Errorf("supported app IR has multiple instruction results")
			}
			result = value
		default:
			return fmt.Errorf("supported app IR contains an unsupported value kind")
		}
	}
	if parameter == nil || constantValue == nil || result == nil ||
		parameter.ID == "" || parameter.Type != ir.TypeInt || parameter.Constant != nil ||
		constantValue.ID == "" || constantValue.Type != ir.TypeInt || constantValue.Constant == nil ||
		constantValue.Constant.Type != ir.TypeInt || constantValue.Constant.Int != constant ||
		result.ID == "" || result.Type != ir.TypeBool || result.Constant != nil {
		return fmt.Errorf("supported app IR values do not match the signed-int64 comparison domain")
	}
	geq, ret := function.Entry.Instructions[0], function.Entry.Instructions[1]
	if geq == nil || ret == nil || geq.Op != ir.OpGeq || geq.Phi != nil || geq.Result != result ||
		len(geq.Operands) != 2 || geq.Operands[0] != parameter || geq.Operands[1] != constantValue ||
		ret.Op != ir.OpReturn || ret.Phi != nil || ret.Result != nil || len(ret.Operands) != 1 || ret.Operands[0] != result {
		return fmt.Errorf("supported app IR must be exactly one Geq followed by Return")
	}
	return nil
}
