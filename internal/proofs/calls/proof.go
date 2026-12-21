// Package calls provides a model-only TT proof for the pinned Boolean call
// chain: a TT model proof plus structural static Go/SSA reachable-closure and
// source-identity checks. It makes no implementation-level refinement or
// whole-program claim.
package calls

import "github.com/DustinEwan/GoTT/internal/tt"

const (
	// ProofID identifies this exact, pinned call-chain model.
	ProofID = "GoTT-CALLCHAIN-DOUBLENOT-001"
	// PackagePath is the only Go package covered by the integration checks.
	PackagePath = "github.com/DustinEwan/GoTT/examples/calls"
	// RootFunction and CalleeFunction are the declared package-level functions.
	RootFunction   = "Outer"
	CalleeFunction = "Inner"
	// SourcePath and SourceSHA256 pin the complete source file containing both
	// declarations. The integration test independently repeats the digest.
	SourcePath   = "examples/calls/calls.go"
	SourceSHA256 = "e195e770a662d77ac1cd222bae03b7a8b5dfda961dea697f3c0715e3e35f0ff5"
	// Classification is the roadmap's exact model-only result token. The
	// package scope and non-claims are described above.
	Classification = "model-only"
)

// ProofMetadata describes the exact scope and source pin of the proof.
type ProofMetadata struct {
	ID             string
	PackagePath    string
	Root           string
	Callee         string
	Source         string
	SourceSHA256   string
	Classification string
}

// Metadata returns the pinned proof identity, source, and classification.
func Metadata() ProofMetadata {
	return ProofMetadata{
		ID:             ProofID,
		PackagePath:    PackagePath,
		Root:           RootFunction,
		Callee:         CalleeFunction,
		Source:         SourcePath,
		SourceSHA256:   SourceSHA256,
		Classification: Classification,
	}
}

// DeclaredFunctions returns the complete declared function set in a stable
// order. The root is first; the integration closure check treats it as a set.
func DeclaredFunctions() []string {
	return []string{RootFunction, CalleeFunction}
}

// NotTerm models Boolean negation with an explicit TT function and application.
// In particular, it does not introduce a production Eval operation.
func NotTerm(argument tt.Term) tt.Term {
	return tt.App{
		Function: tt.Fun{
			Param:      "notValue",
			ParamType:  tt.BoolType(),
			ResultType: tt.BoolType(),
			Body: tt.If{
				Condition: tt.Var{Name: "notValue"},
				Then:      tt.BoolConst{Value: false},
				Else:      tt.BoolConst{Value: true},
			},
		},
		Argument: argument,
	}
}

// InnerFun is the explicit TT model of Inner(value) = !value.
func InnerFun() tt.Fun {
	return tt.Fun{
		Param:      "value",
		ParamType:  tt.BoolType(),
		ResultType: tt.BoolType(),
		Body:       NotTerm(tt.Var{Name: "value"}),
	}
}

// OuterFun is the explicit TT model of Outer(value) = Inner(!value). The callee
// is InnerFun itself, so beta reduction composes the two checked models.
func OuterFun() tt.Fun {
	return tt.Fun{
		Param:      "value",
		ParamType:  tt.BoolType(),
		ResultType: tt.BoolType(),
		Body: tt.App{
			Function: InnerFun(),
			Argument: NotTerm(tt.Var{Name: "value"}),
		},
	}
}

// InnerTerm applies the explicit InnerFun to the Boolean variable value.
func InnerTerm() tt.Term {
	return tt.App{Function: InnerFun(), Argument: tt.Var{Name: "value"}}
}

// OuterTerm applies the explicit OuterFun to the Boolean variable value.
func OuterTerm() tt.Term {
	return tt.App{Function: OuterFun(), Argument: tt.Var{Name: "value"}}
}

// InnerExpectedTerm is the inner postcondition Inner(value) == !value.
func InnerExpectedTerm() tt.Term {
	return NotTerm(tt.Var{Name: "value"})
}

// OuterExpectedTerm is the composed postcondition Outer(value) == value.
func OuterExpectedTerm() tt.Term {
	return tt.Var{Name: "value"}
}

// booleanCases splits on value and leaves reflexivity obligations for false and
// true. Every leaf is checked by tt.CheckProof after substitution/normalization.
func booleanCases() tt.Proof {
	return tt.Proof{
		Kind:     tt.ProofCases,
		Variable: "value",
		Cases: []tt.ProofCase{
			{Value: false, Proof: tt.Proof{Kind: tt.ProofRefl}},
			{Value: true, Proof: tt.Proof{Kind: tt.ProofRefl}},
		},
	}
}

// InnerCertificate proves the inner postcondition for both Boolean inputs.
func InnerCertificate() tt.Proof { return booleanCases() }

// OuterCertificate proves the composed postcondition for both Boolean inputs.
func OuterCertificate() tt.Proof { return booleanCases() }

// CheckProof checks one Boolean postcondition without evaluating terms.
func CheckProof(left, expected tt.Term, certificate tt.Proof) error {
	return tt.CheckProof(tt.TypeEnv{"value": tt.BoolType()}, left, expected, certificate)
}

// CheckInnerPostcondition checks the inner model obligation.
func CheckInnerPostcondition(left, expected tt.Term, certificate tt.Proof) error {
	return CheckProof(left, expected, certificate)
}

// CheckComposedPostcondition checks the composed model obligation.
func CheckComposedPostcondition(left, expected tt.Term, certificate tt.Proof) error {
	return CheckProof(left, expected, certificate)
}

// CheckCallChainProof statically checks both function models and then checks
// the inner and composed postconditions through tt.CheckProof. It intentionally
// does not call Eval, CheckRefinement, or any whole-program verifier.
func CheckCallChainProof() error {
	if _, err := tt.Check(InnerFun(), nil); err != nil {
		return err
	}
	if _, err := tt.Check(OuterFun(), nil); err != nil {
		return err
	}
	if err := CheckInnerPostcondition(InnerTerm(), InnerExpectedTerm(), InnerCertificate()); err != nil {
		return err
	}
	return CheckComposedPostcondition(OuterTerm(), OuterExpectedTerm(), OuterCertificate())
}
