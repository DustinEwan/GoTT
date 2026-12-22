import model.Base

namespace ModelBundle.Policy

inductive Role where
  | admin
  | editor
  | guest
  deriving Repr, DecidableEq

def adminBytes : GoTT.Runtime.GoString := [97, 100, 109, 105, 110]
def editorBytes : GoTT.Runtime.GoString := [101, 100, 105, 116, 111, 114]
def guestBytes : GoTT.Runtime.GoString := [103, 117, 101, 115, 116]

/-- Parse a Go role string into the policy enum using the runtime byte-faithful equality. -/
def parseRole (raw : GoTT.Runtime.GoString) : Option Role :=
  if GoTT.Runtime.GoString.eq raw adminBytes then
    some Role.admin
  else if GoTT.Runtime.GoString.eq raw editorBytes then
    some Role.editor
  else if GoTT.Runtime.GoString.eq raw guestBytes then
    some Role.guest
  else
    none

/-- Independent policy model importing the shared base budget. -/
def allowedByRole (role : Role) (attempts : GoTT.Runtime.GoInt64) (locked : Bool) : Bool :=
  if locked then
    false
  else
    match role with
    | Role.admin => true
    | Role.editor => ModelBundle.Base.withinEditorBudget attempts
    | Role.guest => false

def allowed (rawRole : GoTT.Runtime.GoString)
    (attempts : GoTT.Runtime.GoInt64) (locked : Bool) : Bool :=
  if locked then
    false
  else if GoTT.Runtime.GoString.eq rawRole [97, 100, 109, 105, 110] then
    true
  else if GoTT.Runtime.GoString.eq rawRole [101, 100, 105, 116, 111, 114] then
    ModelBundle.Base.withinEditorBudget attempts
  else
    false

theorem allowed_locked_false (rawRole : GoTT.Runtime.GoString)
    (attempts : GoTT.Runtime.GoInt64) :
    allowed rawRole attempts true = false := by
  simp [allowed]

theorem editor_allowed_iff (attempts : GoTT.Runtime.GoInt64) :
    allowed editorBytes attempts false = true ↔
      attempts.toInt < (GoTT.Runtime.GoInt64.ofInt 3).toInt := by
  simp [allowed, editorBytes, ModelBundle.Base.withinEditorBudget,
    ModelBundle.Base.editorAttemptBudget, GoTT.Runtime.GoString.eq,
    GoTT.Runtime.GoInt64.lt_iff]

end ModelBundle.Policy
