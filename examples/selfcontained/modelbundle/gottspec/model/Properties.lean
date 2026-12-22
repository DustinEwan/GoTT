import model.Base
import model.Policy

namespace ModelBundle.Properties

/-- Reuses the policy model's locked-denial theorem directly. -/
theorem locked_denies_every_role (role : GoTT.Runtime.GoString)
    (attempts : GoTT.Runtime.GoInt64) :
    ModelBundle.Policy.allowed role attempts true = false :=
  ModelBundle.Policy.allowed_locked_false role attempts

theorem admin_allowed_unlocked :
    ModelBundle.Policy.allowed ([97, 100, 109, 105, 110] : GoTT.Runtime.GoString)
      (GoTT.Runtime.GoInt64.ofInt 0) false = true := by
  simp [ModelBundle.Policy.allowed, GoTT.Runtime.GoString.eq]

theorem guest_denied (attempts : GoTT.Runtime.GoInt64) (locked : Bool) :
    ModelBundle.Policy.allowed ([103, 117, 101, 115, 116] : GoTT.Runtime.GoString) attempts locked = false := by
  cases locked <;> simp [ModelBundle.Policy.allowed, GoTT.Runtime.GoString.eq]

end ModelBundle.Properties
