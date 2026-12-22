import GoTTRuntime

namespace ExternalRich.Base

/-- Burst allowance shared by the quota model. -/
def burstAllowance : GoTT.Runtime.GoInt64 :=
  GoTT.Runtime.GoInt64.ofInt 5

def requestPositive (request : GoTT.Runtime.GoInt64) : Bool :=
  GoTT.Runtime.GoInt64.lt (GoTT.Runtime.GoInt64.ofInt 0) request

theorem burstAllowance_eq : burstAllowance = GoTT.Runtime.GoInt64.ofInt 5 := rfl

theorem requestPositive_iff (request : GoTT.Runtime.GoInt64) :
    requestPositive request = true ↔
      (GoTT.Runtime.GoInt64.ofInt 0).toInt < request.toInt := by
  unfold requestPositive
  simp [GoTT.Runtime.GoInt64.lt_iff]

end ExternalRich.Base
