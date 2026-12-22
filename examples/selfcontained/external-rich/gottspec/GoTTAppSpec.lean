import GoTTGenerated.Types
import model.Quota

namespace GoTTAppSpec

abbrev Input := GoTTGenerated.Types.GottExternalRichQuotaAllowsInput

def toModel (q : GoTTGenerated.Types.GottExternalRichQuota) : ExternalRich.Quota.Quota :=
  { used := q.Used, limit := q.Limit, burst := q.Burst }

def domain (_inputs : Input) : Prop := True

def domainWitness : { x // domain x } :=
  ⟨{ tier := [],
     quota := { Used := GoTT.Runtime.GoInt64.ofInt 0,
                Limit := GoTT.Runtime.GoInt64.ofInt 1,
                Burst := false },
     request := GoTT.Runtime.GoInt64.ofInt 1 }, trivial⟩

def specification (inputs : Input) : Bool :=
  ExternalRich.Quota.allows inputs.tier (toModel inputs.quota) inputs.request

end GoTTAppSpec
