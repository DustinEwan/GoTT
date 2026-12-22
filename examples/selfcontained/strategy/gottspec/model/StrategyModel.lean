import GoTTRuntime

namespace StrategyModel

/-- Independent model configuration matching the Go Config value shape over
GoTT's semantic runtime values. -/
structure Config where
  limit : GoTT.Runtime.GoInt64
  strict : Bool
  label : GoTT.Runtime.GoString
  deriving Repr, DecidableEq

def remaining (c : Config) (attempts : GoTT.Runtime.GoInt64) : GoTT.Runtime.GoInt64 :=
  GoTT.Runtime.GoInt64.sub c.limit attempts

/-- Independent total decision model using GoTT's exact signed-64-bit and
byte-faithful string semantics. -/
def decide (c : Config) (attempts : GoTT.Runtime.GoInt64)
    (tag : GoTT.Runtime.GoString) : Bool :=
  if GoTT.Runtime.GoInt64.lt attempts (GoTT.Runtime.GoInt64.ofInt 0) then
    false
  else if GoTT.Runtime.GoInt64.le c.limit (GoTT.Runtime.GoInt64.ofInt 0) then
    false
  else
    let rest := remaining c attempts
    if c.strict then
      if GoTT.Runtime.GoInt64.le rest (GoTT.Runtime.GoInt64.ofInt 0) then
        false
      else
        labelChecks c attempts tag
    else
      if GoTT.Runtime.GoInt64.lt rest (GoTT.Runtime.GoInt64.ofInt (-1)) then
        false
      else
        labelChecks c attempts tag
where
  labelChecks (c : Config) (attempts : GoTT.Runtime.GoInt64)
      (tag : GoTT.Runtime.GoString) : Bool :=
    if !(GoTT.Runtime.GoString.eq c.label []) then
      if !(GoTT.Runtime.GoString.eq tag c.label) then
        if GoTT.Runtime.GoInt64.le attempts c.limit then
          false
        else
          stopChecks c tag
      else
        stopChecks c tag
    else
      stopChecks c tag

  stopChecks (c : Config) (tag : GoTT.Runtime.GoString) : Bool :=
    if GoTT.Runtime.GoString.eq tag [115, 116, 111, 112] then
      false
    else if GoTT.Runtime.GoString.eq c.label [98, 108, 111, 99, 107, 101, 100] then
      false
    else
      true

def inDomain (_c : Config) (_attempts : GoTT.Runtime.GoInt64)
    (_tag : GoTT.Runtime.GoString) : Prop :=
  True

theorem decide_rejects_negative (c : Config) (attempts : GoTT.Runtime.GoInt64)
    (tag : GoTT.Runtime.GoString)
    (h : GoTT.Runtime.GoInt64.lt attempts (GoTT.Runtime.GoInt64.ofInt 0) = true) :
    decide c attempts tag = false := by
  simp [decide, h]

theorem decide_accepts_unlabelled_relaxed
    (c : Config) (attempts : GoTT.Runtime.GoInt64) (tag : GoTT.Runtime.GoString)
    (hlimit : GoTT.Runtime.GoInt64.le c.limit (GoTT.Runtime.GoInt64.ofInt 0) = false)
    (hattempts : GoTT.Runtime.GoInt64.lt attempts (GoTT.Runtime.GoInt64.ofInt 0) = false)
    (hstrict : c.strict = false)
    (hrest : GoTT.Runtime.GoInt64.lt (remaining c attempts) (GoTT.Runtime.GoInt64.ofInt (-1)) = false)
    (hstop : tag ≠ [115, 116, 111, 112])
    (hlabelEmpty : c.label = []) :
    decide c attempts tag = true := by
  simp [decide, decide.labelChecks, decide.stopChecks,
    GoTT.Runtime.GoString.eq, hlimit, hattempts, hstrict, hrest, hstop, hlabelEmpty]

end StrategyModel
