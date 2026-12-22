import model.Base

namespace ExternalRich.Quota

structure Quota where
  used : GoTT.Runtime.GoInt64
  limit : GoTT.Runtime.GoInt64
  burst : Bool
  deriving Repr, DecidableEq

def headroom (q : Quota) : GoTT.Runtime.GoInt64 :=
  GoTT.Runtime.GoInt64.sub q.limit q.used

/-- Independent quota decision model importing the shared burst allowance. -/
def allows (tier : GoTT.Runtime.GoString) (q : Quota)
    (request : GoTT.Runtime.GoInt64) : Bool :=
  if GoTT.Runtime.GoInt64.le request (GoTT.Runtime.GoInt64.ofInt 0) then
    false
  else if GoTT.Runtime.GoInt64.le q.limit (GoTT.Runtime.GoInt64.ofInt 0) then
    false
  else if GoTT.Runtime.GoString.eq tier [115, 99, 97, 108, 101] then
    true
  else if GoTT.Runtime.GoInt64.lt (headroom q) (GoTT.Runtime.GoInt64.ofInt 0) then
    false
  else if GoTT.Runtime.GoString.eq tier [116, 101, 97, 109] then
    if q.burst then
      if GoTT.Runtime.GoInt64.le request
          (GoTT.Runtime.GoInt64.add (headroom q) ExternalRich.Base.burstAllowance) then
        true
      else
        GoTT.Runtime.GoInt64.le request (headroom q)
    else
      GoTT.Runtime.GoInt64.le request (headroom q)
  else if GoTT.Runtime.GoString.eq tier [102, 114, 101, 101] then
    if GoTT.Runtime.GoInt64.eq request (GoTT.Runtime.GoInt64.ofInt 1) then
      GoTT.Runtime.GoInt64.gt (headroom q) (GoTT.Runtime.GoInt64.ofInt 0)
    else
      false
  else
    false

theorem allows_rejects_zero_request (tier : GoTT.Runtime.GoString) (q : Quota) :
    allows tier q (GoTT.Runtime.GoInt64.ofInt 0) = false := by
  simp [allows, GoTT.Runtime.GoInt64.le]

end ExternalRich.Quota
