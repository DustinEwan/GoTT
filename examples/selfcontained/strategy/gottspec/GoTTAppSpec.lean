import GoTTGenerated.Types
import StrategyModel

namespace GoTTAppSpec

abbrev Input := GoTTGenerated.Types.StrategyConfigDecideInput

def toModel (c : GoTTGenerated.Types.StrategyConfig) : StrategyModel.Config :=
  { limit := c.Limit, strict := c.Strict, label := c.Label }

def domain (inputs : Input) : Prop :=
  StrategyModel.inDomain (toModel inputs.c) inputs.attempts inputs.tag

def domainWitness : { x // domain x } :=
  ⟨{ c := { Limit := GoTT.Runtime.GoInt64.ofInt 1, Strict := false, Label := [] },
     attempts := GoTT.Runtime.GoInt64.ofInt 0,
     tag := [] }, trivial⟩

def specification (inputs : Input) : Bool :=
  StrategyModel.decide (toModel inputs.c) inputs.attempts inputs.tag

end GoTTAppSpec
