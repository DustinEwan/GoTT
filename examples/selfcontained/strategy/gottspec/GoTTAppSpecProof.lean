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
      GoTTGenerated.Implementation.StrategyConfigDecide inputs =
        Outcome.ok (GoTTAppSpec.specification inputs) := by
  intro inputs _
  unfold GoTTGenerated.Implementation.StrategyConfigDecide
  unfold GoTTAppSpec.specification GoTTAppSpec.toModel
  unfold StrategyModel.decide StrategyModel.remaining
  unfold StrategyModel.decide.labelChecks StrategyModel.decide.stopChecks
  cases hStrict : inputs.c.Strict <;>
    simp only [hStrict, Bool.false_eq_true, ite_false, ite_true]
  all_goals simp only [outcome_ok_ite]
  all_goals simp only [outcome_ok_ite]
  all_goals simp only [outcome_ok_ite]

end GoTTAppSpecProof
