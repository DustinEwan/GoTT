import GoTTGenerated.Types
import model.Policy

namespace GoTTAppSpec

abbrev Input := GoTTGenerated.Types.ModelbundlePolicyAllowsInput

/-- The predicate has no partial operations, so the domain is universal. -/
def domain (_inputs : Input) : Prop := True

def domainWitness : { x // domain x } :=
  ⟨{ role := [], attempts := GoTT.Runtime.GoInt64.ofInt 0, locked := false }, trivial⟩

/-- Independent app-owned policy specification delegating to the multi-module model. -/
def specification (inputs : Input) : Bool :=
  ModelBundle.Policy.allowed inputs.role inputs.attempts inputs.locked

end GoTTAppSpec
