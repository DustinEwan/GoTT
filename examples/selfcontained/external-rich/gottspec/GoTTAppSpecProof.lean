import GoTTAppSpec
import GoTTGenerated.Implementation

namespace GoTTAppSpecProof

open GoTT.Runtime

private theorem outcome_ok_ite {α : Type} (c : Prop) [Decidable c] (a b : α) :
    Outcome.ok (if c then a else b) =
      (if c then Outcome.ok a else Outcome.ok b) := by
  split <;> rfl

theorem proof :
    forall inputs, GoTTAppSpec.domain inputs ->
      GoTTGenerated.Implementation.GottExternalRichQuotaAllows inputs =
        Outcome.ok (GoTTAppSpec.specification inputs) := by
  intro inputs _
  unfold GoTTGenerated.Implementation.GottExternalRichQuotaAllows
  unfold GoTTAppSpec.specification GoTTAppSpec.toModel
  unfold ExternalRich.Quota.allows ExternalRich.Quota.headroom
  unfold ExternalRich.Base.burstAllowance
  cases hBurst : inputs.quota.Burst <;>
    simp only [hBurst, Bool.false_eq_true, ite_false, ite_true]
  all_goals simp only [outcome_ok_ite]

end GoTTAppSpecProof
