import GoTTAppSpec
import GoTTGenerated.Implementation

namespace GoTTAppSpecProof

open GoTT.Runtime

theorem proof :
    forall inputs, GoTTAppSpec.domain inputs ->
      GoTTGenerated.Implementation.ModelbundlePolicyAllows inputs =
        Outcome.ok (GoTTAppSpec.specification inputs) := by
  intro inputs _
  unfold GoTTGenerated.Implementation.ModelbundlePolicyAllows
  unfold GoTTAppSpec.specification
  unfold ModelBundle.Policy.allowed ModelBundle.Base.withinEditorBudget
    ModelBundle.Base.editorAttemptBudget
  cases inputs.locked <;>
    by_cases hAdmin : inputs.role = [97, 100, 109, 105, 110] <;>
    by_cases hEditor : inputs.role = [101, 100, 105, 116, 111, 114] <;>
    simp [GoTT.Runtime.GoString.eq, hAdmin, hEditor]

end GoTTAppSpecProof
