import GoTTRuntime
import GoTTGenerated.Types

namespace RolloutModel

open GoTT.Runtime
open GoTTGenerated.Types

def updatedUnit (unit update : RolloutUnit) : RolloutUnit :=
  { ID := unit.ID, Ready := update.Ready, Revision := update.Revision }

def containsFromAux : Nat → GoSlice GoString → GoInt64 → GoString → Bool
  | 0, _, _, _ => false
  | fuel + 1, ids, remaining, target =>
      let bound := GoInt64.ofInt (GoSlice.len ids)
      let idx := GoInt64.sub bound remaining
      if GoInt64.le remaining (GoInt64.ofInt 0) then
        false
      else if GoInt64.lt idx (GoInt64.ofInt 0) then
        false
      else if GoInt64.ge idx bound then
        false
      else
        match GoSlice.get? ids (GoInt64.toInt idx) with
        | none => false
        | some id =>
            if GoString.eq id target then
              true
            else
              containsFromAux fuel ids (GoInt64.sub remaining (GoInt64.ofInt 1)) target

def containsFromSafe : Nat → GoSlice GoString → GoInt64 → GoString → Prop
  | 0, _, _, _ => False
  | fuel + 1, ids, remaining, target =>
      let bound := GoInt64.ofInt (GoSlice.len ids)
      let idx := GoInt64.sub bound remaining
      if GoInt64.le remaining (GoInt64.ofInt 0) then
        True
      else if GoInt64.lt idx (GoInt64.ofInt 0) then
        True
      else if GoInt64.ge idx bound then
        True
      else
        match GoSlice.get? ids (GoInt64.toInt idx) with
        | none => False
        | some id =>
            if GoString.eq id target then
              True
            else
              containsFromSafe fuel ids (GoInt64.sub remaining (GoInt64.ofInt 1)) target

def containsFromFuel (remaining : GoInt64) : Nat :=
  Nat.succ (Int.toNat (GoInt64.toInt remaining))

def containsID (ids : GoSlice GoString) (target : GoString) : Bool :=
  let remaining := GoInt64.ofInt (GoSlice.len ids)
  containsFromAux (containsFromFuel remaining) ids remaining target

def containsIDSafe (ids : GoSlice GoString) (target : GoString) : Prop :=
  let remaining := GoInt64.ofInt (GoSlice.len ids)
  containsFromSafe (containsFromFuel remaining) ids remaining target

def upsertFromAux :
    Nat → GoSlice RolloutUnit → RolloutUnit → GoInt64 →
      GoSlice RolloutUnit → Bool → GoSlice RolloutUnit
  | 0, _, _, _, acc, _ => acc
  | fuel + 1, units, update, remaining, acc, found =>
      if GoInt64.le remaining (GoInt64.ofInt 0) then
        if found then acc else GoSlice.append acc [update]
      else
        let bound := GoInt64.ofInt (GoSlice.len units)
        let idx := GoInt64.sub bound remaining
        if GoInt64.lt idx (GoInt64.ofInt 0) then
          acc
        else if GoInt64.ge idx bound then
          acc
        else
          match GoSlice.get? units (GoInt64.toInt idx) with
          | none => acc
          | some unit =>
              let next := GoSlice.append acc [unit]
              if found then
                upsertFromAux fuel units update
                  (GoInt64.sub remaining (GoInt64.ofInt 1)) next found
              else if GoString.eq unit.ID update.ID then
                upsertFromAux fuel units update
                  (GoInt64.sub remaining (GoInt64.ofInt 1))
                  (GoSlice.append acc [updatedUnit unit update]) true
              else
                upsertFromAux fuel units update
                  (GoInt64.sub remaining (GoInt64.ofInt 1)) next false

def upsertFromSafe :
    Nat → GoSlice RolloutUnit → RolloutUnit → GoInt64 →
      GoSlice RolloutUnit → Bool → Prop
  | 0, _, _, _, _, _ => False
  | fuel + 1, units, update, remaining, acc, found =>
      if GoInt64.le remaining (GoInt64.ofInt 0) then
        True
      else
        let bound := GoInt64.ofInt (GoSlice.len units)
        let idx := GoInt64.sub bound remaining
        if GoInt64.lt idx (GoInt64.ofInt 0) then
          True
        else if GoInt64.ge idx bound then
          True
        else
          match GoSlice.get? units (GoInt64.toInt idx) with
          | none => False
          | some unit =>
              let next := GoSlice.append acc [unit]
              if found then
                upsertFromSafe fuel units update
                  (GoInt64.sub remaining (GoInt64.ofInt 1)) next found
              else if GoString.eq unit.ID update.ID then
                upsertFromSafe fuel units update
                  (GoInt64.sub remaining (GoInt64.ofInt 1))
                  (GoSlice.append acc [updatedUnit unit update]) true
              else
                upsertFromSafe fuel units update
                  (GoInt64.sub remaining (GoInt64.ofInt 1)) next false

def upsertUnit (units : GoSlice RolloutUnit) (update : RolloutUnit) : GoSlice RolloutUnit :=
  let remaining := GoInt64.ofInt (GoSlice.len units)
  upsertFromAux (containsFromFuel remaining) units update remaining
    (GoSlice.mk false []) false

def upsertUnitSafe (units : GoSlice RolloutUnit) (update : RolloutUnit) : Prop :=
  let remaining := GoInt64.ofInt (GoSlice.len units)
  upsertFromSafe (containsFromFuel remaining) units update remaining
    (GoSlice.mk false []) false

def finalize (seen : GoMap GoString Bool) (blockedID : GoString)
    (current : RolloutState) : RolloutState :=
  if GoInt64.gt (GoInt64.ofInt (GoMap.len seen)) (GoInt64.ofInt 0) then
    let found :=
      match GoMap.lookup seen blockedID with
      | some value => value
      | none => false
    if found then { current with Blocked := true } else current
  else
    current

def applyRolloutLoop (fuel : Nat) (idx : GoInt64) (current original : RolloutState)
    (updates : GoSlice RolloutUnit) (blockedID : GoString)
    (seen : GoMap GoString Bool) : RolloutState :=
  let next := GoInt64.add idx (GoInt64.ofInt 1)
  let bound := GoInt64.ofInt (GoSlice.len updates)
  if GoInt64.lt next bound then
    match fuel with
    | 0 => current
    | fuel' + 1 =>
        match GoSlice.get? updates (GoInt64.toInt next) with
        | none => current
        | some update =>
            let id := update.ID
            if GoString.eq id [] then
              applyRolloutLoop fuel' next current original updates blockedID seen
            else
              let already :=
                match GoMap.lookup seen id with
                | some value => value
                | none => false
              if already then
                applyRolloutLoop fuel' next current original updates blockedID seen
              else
                let seen' := GoMap.insert seen id true
                if containsID original.Failed id then
                  applyRolloutLoop fuel' next { current with Blocked := true }
                    original updates blockedID seen'
                else if GoString.eq id blockedID then
                  applyRolloutLoop fuel' next current original updates blockedID seen'
                else
                  let units := upsertUnit current.Units update
                  let current' := { current with Units := units }
                  if update.Ready then
                    applyRolloutLoop fuel' next current' original updates blockedID seen'
                  else
                    let failed := GoSlice.append current'.Failed [id]
                    applyRolloutLoop fuel' next { current' with Failed := failed }
                      original updates blockedID seen'
  else
    finalize seen blockedID current

def applyRolloutLoopSafe (fuel : Nat) (idx : GoInt64) (current original : RolloutState)
    (updates : GoSlice RolloutUnit) (blockedID : GoString)
    (seen : GoMap GoString Bool) : Prop :=
  let next := GoInt64.add idx (GoInt64.ofInt 1)
  let bound := GoInt64.ofInt (GoSlice.len updates)
  if GoInt64.lt next bound then
    match fuel with
    | 0 => False
    | fuel' + 1 =>
        match GoSlice.get? updates (GoInt64.toInt next) with
        | none => False
        | some update =>
            let id := update.ID
            if GoString.eq id [] then
              applyRolloutLoopSafe fuel' next current original updates blockedID seen
            else
              let already :=
                match GoMap.lookup seen id with
                | some value => value
                | none => false
              if already then
                applyRolloutLoopSafe fuel' next current original updates blockedID seen
              else
                let seen' := GoMap.insert seen id true
                containsIDSafe original.Failed id ∧
                  (if containsID original.Failed id then
                    applyRolloutLoopSafe fuel' next { current with Blocked := true }
                      original updates blockedID seen'
                  else if GoString.eq id blockedID then
                    applyRolloutLoopSafe fuel' next current original updates blockedID seen'
                  else
                    upsertUnitSafe current.Units update ∧
                      (let units := upsertUnit current.Units update
                       let current' := { current with Units := units }
                       if update.Ready then
                         applyRolloutLoopSafe fuel' next current' original updates blockedID seen'
                       else
                         let failed := GoSlice.append current'.Failed [id]
                         applyRolloutLoopSafe fuel' next { current' with Failed := failed }
                           original updates blockedID seen'))
  else
    True

def initialState (state : RolloutState) : RolloutState :=
  { Epoch := GoInt64.add state.Epoch (GoInt64.ofInt 1)
    Units := GoSlice.clone state.Units
    Failed := GoSlice.mk false []
    Blocked := state.Blocked }

def applyRolloutFuel (updates : GoSlice RolloutUnit) : Nat :=
  let bound := GoInt64.ofInt (GoSlice.len updates)
  let start := GoInt64.ofInt (-1)
  Nat.succ (Int.toNat (GoInt64.toInt bound - GoInt64.toInt start))

def applyRollout (state : RolloutState) (updates : GoSlice RolloutUnit)
    (blockedID : GoString) : RolloutState :=
  let start := GoInt64.ofInt (-1)
  applyRolloutLoop (applyRolloutFuel updates) start (initialState state) state
    updates blockedID (GoMap.empty : GoMap GoString Bool)

def applyRolloutSafe (state : RolloutState) (updates : GoSlice RolloutUnit)
    (blockedID : GoString) : Prop :=
  let start := GoInt64.ofInt (-1)
  applyRolloutLoopSafe (applyRolloutFuel updates) start (initialState state) state
    updates blockedID (GoMap.empty : GoMap GoString Bool)

theorem applyRollout_empty (state : RolloutState) (blockedID : GoString) :
    applyRollout state GoSlice.nil blockedID = initialState state := by
  unfold applyRollout
  unfold applyRolloutFuel
  dsimp only
  rw [applyRolloutLoop.eq_2]
  have hcond : GoInt64.lt
      (GoInt64.add (GoInt64.ofInt (-1)) (GoInt64.ofInt 1))
      (GoInt64.ofInt (GoSlice.len (GoSlice.nil : GoSlice RolloutUnit))) = false := by
    decide
  simp only [hcond, Bool.false_eq_true, ite_false]
  unfold finalize
  have hlen : GoMap.len (GoMap.empty : GoMap GoString Bool) = 0 := GoMap.len_empty
  simp only [hlen]
  have hgt : GoInt64.gt (GoInt64.ofInt 0) (GoInt64.ofInt 0) = false := by
    decide
  simp only [hgt, Bool.false_eq_true, ite_false]

theorem applyRolloutLoop_preserves_blocked (fuel : Nat) (idx : GoInt64)
    (current original : RolloutState) (updates : GoSlice RolloutUnit)
    (blockedID : GoString) (seen : GoMap GoString Bool)
    (h : current.Blocked = true) :
    (applyRolloutLoop fuel idx current original updates blockedID seen).Blocked = true := by
  induction fuel generalizing idx current seen with
  | zero =>
      rw [applyRolloutLoop.eq_1]
      dsimp only
      by_cases hcond : GoInt64.lt (GoInt64.add idx (GoInt64.ofInt 1))
          (GoInt64.ofInt (GoSlice.len updates)) = true
      · simp only [hcond, ite_true]
        exact h
      · have hcondF : GoInt64.lt (GoInt64.add idx (GoInt64.ofInt 1))
            (GoInt64.ofInt (GoSlice.len updates)) = false := by
          cases hb : GoInt64.lt (GoInt64.add idx (GoInt64.ofInt 1))
            (GoInt64.ofInt (GoSlice.len updates)) <;> simp_all
        simp only [hcondF, Bool.false_eq_true, ite_false]
        unfold finalize
        by_cases hlen : GoInt64.gt (GoInt64.ofInt (GoMap.len seen))
            (GoInt64.ofInt 0) = true
        · simp only [hlen, ite_true]
          cases hlookup : GoMap.lookup seen blockedID with
          | none => simp only [Bool.false_eq_true, ite_false]; exact h
          | some v =>
              cases v <;> simp only [ite_true, Bool.false_eq_true, ite_false]
              · exact h
        · have hlenF : GoInt64.gt (GoInt64.ofInt (GoMap.len seen))
              (GoInt64.ofInt 0) = false := by
            cases hb : GoInt64.gt (GoInt64.ofInt (GoMap.len seen))
              (GoInt64.ofInt 0) <;> simp_all
          simp only [hlenF, Bool.false_eq_true, ite_false]
          exact h
  | succ fuel ih =>
      rw [applyRolloutLoop.eq_2]
      dsimp only
      by_cases hcond : GoInt64.lt (GoInt64.add idx (GoInt64.ofInt 1))
          (GoInt64.ofInt (GoSlice.len updates)) = true
      · simp only [hcond, ite_true]
        cases hget : GoSlice.get? updates
            (GoInt64.toInt (GoInt64.add idx (GoInt64.ofInt 1))) with
        | none =>
            exact h
        | some update =>
            by_cases hEmpty : GoString.eq update.ID [] = true
            · simp only [hEmpty, ite_true]
              exact ih _ current seen h
            · have hEmptyF : GoString.eq update.ID [] = false := by
                cases hb : GoString.eq update.ID [] <;> simp_all
              simp only [hEmptyF, Bool.false_eq_true, ite_false]
              cases hlookup : GoMap.lookup seen update.ID with
              | none =>
                  simp only [Bool.false_eq_true, ite_false]
                  cases hContains : containsID original.Failed update.ID with
                  | true =>
                      simp only [ite_true]
                      exact ih _ { current with Blocked := true } (seen.insert update.ID true) rfl
                  | false =>
                      simp only [Bool.false_eq_true, ite_false]
                      by_cases hBlocked : GoString.eq update.ID blockedID = true
                      · simp only [hBlocked, ite_true]
                        exact ih _ current (seen.insert update.ID true) h
                      · have hBlockedF : GoString.eq update.ID blockedID = false := by
                          cases hb : GoString.eq update.ID blockedID <;> simp_all
                        simp only [hBlockedF, Bool.false_eq_true, ite_false]
                        by_cases hReady : update.Ready = true
                        · simp only [hReady, ite_true]
                          exact ih _ _ _ (by simpa using h)
                        · have hReadyF : update.Ready = false := by
                            cases hb : update.Ready <;> simp_all
                          simp only [hReadyF, Bool.false_eq_true, ite_false]
                          exact ih _ _ _ (by simpa using h)
              | some value =>
                  cases value
                  · simp only [Bool.false_eq_true, ite_false]
                    cases hContains : containsID original.Failed update.ID with
                    | true =>
                        simp only [ite_true]
                        exact ih _ { current with Blocked := true } (seen.insert update.ID true) rfl
                    | false =>
                        simp only [Bool.false_eq_true, ite_false]
                        by_cases hBlocked : GoString.eq update.ID blockedID = true
                        · simp only [hBlocked, ite_true]
                          exact ih _ current (seen.insert update.ID true) h
                        · have hBlockedF : GoString.eq update.ID blockedID = false := by
                            cases hb : GoString.eq update.ID blockedID <;> simp_all
                          simp only [hBlockedF, Bool.false_eq_true, ite_false]
                          by_cases hReady : update.Ready = true
                          · simp only [hReady, ite_true]
                            exact ih _ _ _ (by simpa using h)
                          · have hReadyF : update.Ready = false := by
                              cases hb : update.Ready <;> simp_all
                            simp only [hReadyF, Bool.false_eq_true, ite_false]
                            exact ih _ _ _ (by simpa using h)
                  · simp only [ite_true]
                    exact ih _ current seen h
      · have hcondF : GoInt64.lt (GoInt64.add idx (GoInt64.ofInt 1))
            (GoInt64.ofInt (GoSlice.len updates)) = false := by
          cases hb : GoInt64.lt (GoInt64.add idx (GoInt64.ofInt 1))
            (GoInt64.ofInt (GoSlice.len updates)) <;> simp_all
        simp only [hcondF, Bool.false_eq_true, ite_false]
        unfold finalize
        by_cases hlen : GoInt64.gt (GoInt64.ofInt (GoMap.len seen))
            (GoInt64.ofInt 0) = true
        · simp only [hlen, ite_true]
          cases hlookup : GoMap.lookup seen blockedID with
          | none => simp only [Bool.false_eq_true, ite_false]; exact h
          | some v =>
              cases v <;> simp only [ite_true, Bool.false_eq_true, ite_false]
              · exact h
        · have hlenF : GoInt64.gt (GoInt64.ofInt (GoMap.len seen))
              (GoInt64.ofInt 0) = false := by
            cases hb : GoInt64.gt (GoInt64.ofInt (GoMap.len seen))
              (GoInt64.ofInt 0) <;> simp_all
          simp only [hlenF, Bool.false_eq_true, ite_false]
          exact h

theorem applyRollout_preserves_blocked (state : RolloutState)
    (updates : GoSlice RolloutUnit) (blockedID : GoString)
    (h : state.Blocked = true) :
    (applyRollout state updates blockedID).Blocked = true := by
  unfold applyRollout
  apply applyRolloutLoop_preserves_blocked
  unfold initialState
  exact h

end RolloutModel

