import GoTTRuntime

namespace ModelBundle.Base

/-- Shared editor attempt budget used by the policy model. -/
def editorAttemptBudget : GoTT.Runtime.GoInt64 :=
  GoTT.Runtime.GoInt64.ofInt 3

def withinEditorBudget (attempts : GoTT.Runtime.GoInt64) : Bool :=
  GoTT.Runtime.GoInt64.lt attempts editorAttemptBudget

theorem editorAttemptBudget_eq : editorAttemptBudget = GoTT.Runtime.GoInt64.ofInt 3 := rfl

theorem withinEditorBudget_iff (attempts : GoTT.Runtime.GoInt64) :
    withinEditorBudget attempts = true ↔
      attempts.toInt < (GoTT.Runtime.GoInt64.ofInt 3).toInt := by
  unfold withinEditorBudget
  simp [editorAttemptBudget, GoTT.Runtime.GoInt64.lt_iff]

end ModelBundle.Base
