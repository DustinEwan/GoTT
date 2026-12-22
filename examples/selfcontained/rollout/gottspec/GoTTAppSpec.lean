import GoTTGenerated.Types
import model.RolloutModel

namespace GoTTAppSpec

abbrev Input := GoTTGenerated.Types.RolloutApplyRolloutInput

def domain (inputs : Input) : Prop :=
  RolloutModel.applyRolloutSafe inputs.state inputs.updates inputs.blockedID

private def emptyUnit : GoTTGenerated.Types.RolloutUnit :=
  { ID := [], Ready := false, Revision := GoTT.Runtime.GoInt64.ofInt 0 }

private def emptyState : GoTTGenerated.Types.RolloutState :=
  { Epoch := GoTT.Runtime.GoInt64.ofInt 0
    Units := GoTT.Runtime.GoSlice.nil
    Failed := GoTT.Runtime.GoSlice.nil
    Blocked := false }

def domainWitness : { x // domain x } :=
  ⟨{ state := emptyState
     updates := GoTT.Runtime.GoSlice.nil
     blockedID := [] },
   by
     unfold domain
     unfold RolloutModel.applyRolloutSafe
     unfold RolloutModel.initialState
     unfold RolloutModel.applyRolloutFuel
     unfold emptyState
     unfold RolloutModel.applyRolloutLoopSafe
     simp only [GoTT.Runtime.GoSlice.len_nil]
     have hcond :
         ((GoTT.Runtime.GoInt64.ofInt (-1)).add
             (GoTT.Runtime.GoInt64.ofInt 1)).lt
           (GoTT.Runtime.GoInt64.ofInt 0) = false := by
       decide
     simp only [hcond, Bool.false_eq_true, ite_false]⟩

def specification (inputs : Input) : GoTTGenerated.Types.RolloutState :=
  RolloutModel.applyRollout inputs.state inputs.updates inputs.blockedID

end GoTTAppSpec
