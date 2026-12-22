import GoTTAppSpec
import GoTTGenerated.Implementation

namespace GoTTAppSpecProof
open GoTT.Runtime
open GoTTGenerated.Types

private theorem containsFromRec_eq :
    ∀ (fuel : Nat) (ids : GoSlice GoString) (remaining : GoInt64) (target : GoString),
      RolloutModel.containsFromSafe fuel ids remaining target →
      GoTTGenerated.Implementation.RolloutContainsFromRec fuel ids remaining target =
        Outcome.ok (RolloutModel.containsFromAux fuel ids remaining target) := by
  intro fuel
  induction fuel with
  | zero =>
      intro ids remaining target hsafe
      unfold RolloutModel.containsFromSafe at hsafe
      exact hsafe.elim
  | succ fuel ih =>
      intro ids remaining target hsafe
      simp only [RolloutModel.containsFromSafe] at hsafe
      rw [RolloutModel.containsFromAux.eq_2]
      rw [GoTTGenerated.Implementation.RolloutContainsFromRec.eq_1]
      by_cases hle : GoInt64.le remaining (GoInt64.ofInt 0) = true
      · simp only [hle, ite_true] at hsafe ⊢
      · have hleF : GoInt64.le remaining (GoInt64.ofInt 0) = false := by
          cases hb : GoInt64.le remaining (GoInt64.ofInt 0) <;> simp_all
        simp only [hleF, Bool.false_eq_true, ite_false] at hsafe ⊢
        by_cases hlt : GoInt64.lt
            (GoInt64.sub (GoInt64.ofInt (GoSlice.len ids)) remaining)
            (GoInt64.ofInt 0) = true
        · simp only [hlt, ite_true] at hsafe ⊢
        · have hltF : GoInt64.lt
              (GoInt64.sub (GoInt64.ofInt (GoSlice.len ids)) remaining)
              (GoInt64.ofInt 0) = false := by
            cases hb : GoInt64.lt
                (GoInt64.sub (GoInt64.ofInt (GoSlice.len ids)) remaining)
                (GoInt64.ofInt 0) <;> simp_all
          simp only [hltF, Bool.false_eq_true, ite_false] at hsafe ⊢
          by_cases hge : GoInt64.ge
              (GoInt64.sub (GoInt64.ofInt (GoSlice.len ids)) remaining)
              (GoInt64.ofInt (GoSlice.len ids)) = true
          · simp only [hge, ite_true] at hsafe ⊢
          · have hgeF : GoInt64.ge
                (GoInt64.sub (GoInt64.ofInt (GoSlice.len ids)) remaining)
                (GoInt64.ofInt (GoSlice.len ids)) = false := by
              cases hb : GoInt64.ge
                  (GoInt64.sub (GoInt64.ofInt (GoSlice.len ids)) remaining)
                  (GoInt64.ofInt (GoSlice.len ids)) <;> simp_all
            simp only [hgeF, Bool.false_eq_true, ite_false] at hsafe ⊢
            cases hget : GoSlice.get? ids (GoInt64.toInt
                (GoInt64.sub (GoInt64.ofInt (GoSlice.len ids)) remaining)) with
            | none =>
                simp [hget] at hsafe
            | some id =>
                simp only [hget] at hsafe ⊢
                by_cases heq : GoString.eq id target = true
                · simp only [Outcome.bind_ok, heq, ite_true]
                · have heqF : GoString.eq id target = false := by
                    cases hb : GoString.eq id target <;> simp_all
                  simp only [Outcome.bind_ok, heqF, Bool.false_eq_true, ite_false] at hsafe ⊢
                  rw [ih ids (GoInt64.sub remaining (GoInt64.ofInt 1)) target hsafe]
                  simp

private theorem containsID_eq (ids : GoSlice GoString) (target : GoString)
    (hsafe : RolloutModel.containsIDSafe ids target) :
    GoTTGenerated.Implementation.RolloutContainsID ids target =
      Outcome.ok (RolloutModel.containsID ids target) := by
  unfold GoTTGenerated.Implementation.RolloutContainsID
  unfold RolloutModel.containsID
  unfold RolloutModel.containsIDSafe at hsafe
  simp only [GoTTGenerated.Implementation.RolloutContainsFrom]
  have h := containsFromRec_eq
    (RolloutModel.containsFromFuel (GoInt64.ofInt (GoSlice.len ids)))
    ids (GoInt64.ofInt (GoSlice.len ids)) target hsafe
  simp only [RolloutModel.containsFromFuel] at h ⊢
  rw [h]
  simp

private theorem upsertFromRec_eq :
    ∀ (fuel : Nat) (units : GoSlice GoTTGenerated.Types.RolloutUnit)
      (update : GoTTGenerated.Types.RolloutUnit) (remaining : GoInt64)
      (acc : GoSlice GoTTGenerated.Types.RolloutUnit) (found : Bool),
      RolloutModel.upsertFromSafe fuel units update remaining acc found →
      GoTTGenerated.Implementation.RolloutUpsertFromRec fuel units update remaining acc found =
        Outcome.ok (RolloutModel.upsertFromAux fuel units update remaining acc found) := by
  intro fuel
  induction fuel with
  | zero =>
      intro units update remaining acc found hsafe
      simp [RolloutModel.upsertFromSafe] at hsafe
  | succ fuel ih =>
      intro units update remaining acc found hsafe
      simp only [RolloutModel.upsertFromSafe] at hsafe
      rw [RolloutModel.upsertFromAux.eq_2]
      rw [GoTTGenerated.Implementation.RolloutUpsertFromRec.eq_1]
      by_cases hle : GoInt64.le remaining (GoInt64.ofInt 0) = true
      · simp only [hle, ite_true] at hsafe ⊢
        cases found <;> simp
      · have hleF : GoInt64.le remaining (GoInt64.ofInt 0) = false := by
          cases hb : GoInt64.le remaining (GoInt64.ofInt 0) <;> simp_all
        simp only [hleF, Bool.false_eq_true, ite_false] at hsafe ⊢
        by_cases hlt : GoInt64.lt
            (GoInt64.sub (GoInt64.ofInt (GoSlice.len units)) remaining)
            (GoInt64.ofInt 0) = true
        · simp only [hlt, ite_true] at hsafe ⊢
        · have hltF : GoInt64.lt
              (GoInt64.sub (GoInt64.ofInt (GoSlice.len units)) remaining)
              (GoInt64.ofInt 0) = false := by
            cases hb : GoInt64.lt
                (GoInt64.sub (GoInt64.ofInt (GoSlice.len units)) remaining)
                (GoInt64.ofInt 0) <;> simp_all
          simp only [hltF, Bool.false_eq_true, ite_false] at hsafe ⊢
          by_cases hge : GoInt64.ge
              (GoInt64.sub (GoInt64.ofInt (GoSlice.len units)) remaining)
              (GoInt64.ofInt (GoSlice.len units)) = true
          · simp only [hge, ite_true] at hsafe ⊢
          · have hgeF : GoInt64.ge
                (GoInt64.sub (GoInt64.ofInt (GoSlice.len units)) remaining)
                (GoInt64.ofInt (GoSlice.len units)) = false := by
              cases hb : GoInt64.ge
                  (GoInt64.sub (GoInt64.ofInt (GoSlice.len units)) remaining)
                  (GoInt64.ofInt (GoSlice.len units)) <;> simp_all
            simp only [hgeF, Bool.false_eq_true, ite_false] at hsafe ⊢
            cases hget : GoSlice.get? units (GoInt64.toInt
                (GoInt64.sub (GoInt64.ofInt (GoSlice.len units)) remaining)) with
            | none => simp [hget] at hsafe
            | some unit =>
                simp only [hget] at hsafe ⊢
                cases found
                · simp only [Bool.false_eq_true, ite_false] at hsafe ⊢
                  by_cases heq : GoString.eq unit.ID update.ID = true
                  · simp only [Outcome.bind_ok, heq, ite_true]
                    simp only [heq] at hsafe
                    have hrec := ih units update
                      (GoInt64.sub remaining (GoInt64.ofInt 1))
                      (GoSlice.append acc [RolloutModel.updatedUnit unit update]) true hsafe
                    simp only [RolloutModel.updatedUnit] at hrec ⊢
                    rw [hrec]
                    simp
                  · have heqF : GoString.eq unit.ID update.ID = false := by
                      cases hb : GoString.eq unit.ID update.ID <;> simp_all
                    simp only [Outcome.bind_ok, heqF, Bool.false_eq_true, ite_false] at hsafe ⊢
                    have hrec := ih units update
                      (GoInt64.sub remaining (GoInt64.ofInt 1))
                      (GoSlice.append acc [unit]) false hsafe
                    rw [hrec]
                    simp
                · simp only [ite_true] at hsafe ⊢
                  simp only [Outcome.bind_ok]
                  have hrec := ih units update
                    (GoInt64.sub remaining (GoInt64.ofInt 1))
                    (GoSlice.append acc [unit]) true hsafe
                  rw [hrec]
                  simp

private theorem upsertUnit_eq (units : GoSlice GoTTGenerated.Types.RolloutUnit)
    (update : GoTTGenerated.Types.RolloutUnit)
    (hsafe : RolloutModel.upsertUnitSafe units update) :
    GoTTGenerated.Implementation.RolloutUpsertUnit units update =
      Outcome.ok (RolloutModel.upsertUnit units update) := by
  unfold GoTTGenerated.Implementation.RolloutUpsertUnit
  unfold RolloutModel.upsertUnit
  unfold RolloutModel.upsertUnitSafe at hsafe
  unfold GoTTGenerated.Implementation.RolloutUpsertFrom
  have h := upsertFromRec_eq
    (RolloutModel.containsFromFuel (GoInt64.ofInt (GoSlice.len units)))
    units update (GoInt64.ofInt (GoSlice.len units))
    (GoSlice.mk false []) false hsafe
  simp only [RolloutModel.containsFromFuel] at h ⊢
  rw [h]
  simp


private theorem applyRolloutLoop_eq
    (block_b3 : GoString → RolloutState → GoMap GoString Bool → Outcome RolloutState)
    (h3 : ∀ blockedID current seen,
      block_b3 blockedID current seen = Outcome.ok (RolloutModel.finalize seen blockedID current)) :
    ∀ (fuel : Nat) (idx : GoInt64) (current original : RolloutState)
      (updates : GoSlice RolloutUnit) (blockedID : GoString)
      (seen : GoMap GoString Bool),
      RolloutModel.applyRolloutLoopSafe fuel idx current original updates blockedID seen →
      GoTTGenerated.Implementation.RolloutApplyRollout.loop_b1 block_b3 fuel idx current
          seen original updates blockedID (GoInt64.ofInt (GoSlice.len updates)) =
        Outcome.ok (RolloutModel.applyRolloutLoop fuel idx current original updates blockedID seen) := by
  intro fuel
  induction fuel with
  | zero =>
      intro idx current original updates blockedID seen hsafe
      rw [GoTTGenerated.Implementation.RolloutApplyRollout.loop_b1.eq_1]
      rw [RolloutModel.applyRolloutLoop.eq_1]
      rw [RolloutModel.applyRolloutLoopSafe.eq_1] at hsafe
      dsimp only at hsafe ⊢
      by_cases hcond : GoInt64.lt (GoInt64.add idx (GoInt64.ofInt 1))
          (GoInt64.ofInt (GoSlice.len updates)) = true
      · simp only [hcond, ite_true] at hsafe ⊢
      · have hcondF : GoInt64.lt (GoInt64.add idx (GoInt64.ofInt 1))
            (GoInt64.ofInt (GoSlice.len updates)) = false := by
          cases hb : GoInt64.lt (GoInt64.add idx (GoInt64.ofInt 1))
            (GoInt64.ofInt (GoSlice.len updates)) <;> simp_all
        simp only [hcondF, Bool.false_eq_true, ite_false] at hsafe ⊢
        exact h3 blockedID current seen
  | succ fuel ih =>
      intro idx current original updates blockedID seen hsafe
      rw [GoTTGenerated.Implementation.RolloutApplyRollout.loop_b1.eq_2]
      rw [RolloutModel.applyRolloutLoop.eq_2]
      rw [RolloutModel.applyRolloutLoopSafe.eq_2] at hsafe
      dsimp only at hsafe ⊢
      by_cases hcond : GoInt64.lt (GoInt64.add idx (GoInt64.ofInt 1))
          (GoInt64.ofInt (GoSlice.len updates)) = true
      · simp only [hcond, ite_true] at hsafe ⊢
        cases hget : GoSlice.get? updates
            (GoInt64.toInt (GoInt64.add idx (GoInt64.ofInt 1))) with
        | none => simp only [hget] at hsafe ⊢
        | some update =>
            simp only [hget, Outcome.bind_ok] at hsafe ⊢
            by_cases hEmpty : GoString.eq update.ID [] = true
            · simp only [hEmpty, ite_true] at hsafe ⊢
              exact ih (GoInt64.add idx (GoInt64.ofInt 1)) current original
                updates blockedID seen hsafe
            · have hEmptyF : GoString.eq update.ID [] = false := by
                cases hb : GoString.eq update.ID [] <;> simp_all
              simp only [hEmptyF, Bool.false_eq_true, ite_false] at hsafe ⊢
              cases hlookup : GoMap.lookup seen update.ID with
              | none =>
                  simp only [hlookup, Bool.false_eq_true, ite_false] at hsafe ⊢
                  rcases hsafe with ⟨hsafeContains, hsafeRest⟩
                  cases hContains : RolloutModel.containsID original.Failed update.ID with
                  | true =>
                      simp only [hContains, ite_true] at hsafeRest ⊢
                      have hContainsEq := containsID_eq original.Failed update.ID hsafeContains
                      simp only [hContains] at hContainsEq
                      rw [hContainsEq]
                      simp only [Outcome.bind_ok, ite_true]
                      exact ih (GoInt64.add idx (GoInt64.ofInt 1))
                        { Epoch := current.Epoch, Units := current.Units,
                          Failed := current.Failed, Blocked := true }
                        original updates blockedID (seen.insert update.ID true) hsafeRest
                  | false =>
                      simp only [hContains, Bool.false_eq_true, ite_false] at hsafeRest ⊢
                      have hContainsEq := containsID_eq original.Failed update.ID hsafeContains
                      simp only [hContains] at hContainsEq
                      rw [hContainsEq]
                      simp only [Outcome.bind_ok, Bool.false_eq_true, ite_false]
                      by_cases hBlocked : GoString.eq update.ID blockedID = true
                      · simp only [hBlocked, ite_true] at hsafeRest ⊢
                        exact ih (GoInt64.add idx (GoInt64.ofInt 1)) current original
                          updates blockedID (seen.insert update.ID true) hsafeRest
                      · have hBlockedF : GoString.eq update.ID blockedID = false := by
                          cases hb : GoString.eq update.ID blockedID <;> simp_all
                        simp only [hBlockedF, Bool.false_eq_true, ite_false] at hsafeRest ⊢
                        rcases hsafeRest with ⟨hsafeUpsert, hsafeBody⟩
                        have hUpsertEq := upsertUnit_eq current.Units update hsafeUpsert
                        rw [hUpsertEq]
                        simp only [Outcome.bind_ok]
                        by_cases hReady : update.Ready = true
                        · simp only [hReady, ite_true] at hsafeBody ⊢
                          exact ih (GoInt64.add idx (GoInt64.ofInt 1))
                            { Epoch := current.Epoch,
                              Units := RolloutModel.upsertUnit current.Units update,
                              Failed := current.Failed, Blocked := current.Blocked }
                            original updates blockedID (seen.insert update.ID true) hsafeBody
                        · have hReadyF : update.Ready = false := by
                            cases hb : update.Ready <;> simp_all
                          simp only [hReadyF, Bool.false_eq_true, ite_false] at hsafeBody ⊢
                          exact ih (GoInt64.add idx (GoInt64.ofInt 1))
                            { Epoch := current.Epoch,
                              Units := RolloutModel.upsertUnit current.Units update,
                              Failed := current.Failed.append [update.ID],
                              Blocked := current.Blocked }
                            original updates blockedID (seen.insert update.ID true) hsafeBody
              | some value =>
                  simp only [hlookup] at hsafe ⊢
                  by_cases hval : value = true
                  · simp only [hval, ite_true] at hsafe ⊢
                    exact ih (GoInt64.add idx (GoInt64.ofInt 1)) current original
                      updates blockedID seen hsafe
                  · have hvalF : value = false := by cases value <;> simp_all
                    simp only [hvalF, Bool.false_eq_true, ite_false] at hsafe ⊢
                    rcases hsafe with ⟨hsafeContains, hsafeRest⟩
                    cases hContains : RolloutModel.containsID original.Failed update.ID with
                    | true =>
                        simp only [hContains, ite_true] at hsafeRest ⊢
                        have hContainsEq := containsID_eq original.Failed update.ID hsafeContains
                        simp only [hContains] at hContainsEq
                        rw [hContainsEq]
                        simp only [Outcome.bind_ok, ite_true]
                        exact ih (GoInt64.add idx (GoInt64.ofInt 1))
                          { Epoch := current.Epoch, Units := current.Units,
                            Failed := current.Failed, Blocked := true }
                          original updates blockedID (seen.insert update.ID true) hsafeRest
                    | false =>
                        simp only [hContains, Bool.false_eq_true, ite_false] at hsafeRest ⊢
                        have hContainsEq := containsID_eq original.Failed update.ID hsafeContains
                        simp only [hContains] at hContainsEq
                        rw [hContainsEq]
                        simp only [Outcome.bind_ok, Bool.false_eq_true, ite_false]
                        by_cases hBlocked : GoString.eq update.ID blockedID = true
                        · simp only [hBlocked, ite_true] at hsafeRest ⊢
                          exact ih (GoInt64.add idx (GoInt64.ofInt 1)) current original
                            updates blockedID (seen.insert update.ID true) hsafeRest
                        · have hBlockedF : GoString.eq update.ID blockedID = false := by
                            cases hb : GoString.eq update.ID blockedID <;> simp_all
                          simp only [hBlockedF, Bool.false_eq_true, ite_false] at hsafeRest ⊢
                          rcases hsafeRest with ⟨hsafeUpsert, hsafeBody⟩
                          have hUpsertEq := upsertUnit_eq current.Units update hsafeUpsert
                          rw [hUpsertEq]
                          simp only [Outcome.bind_ok]
                          by_cases hReady : update.Ready = true
                          · simp only [hReady, ite_true] at hsafeBody ⊢
                            exact ih (GoInt64.add idx (GoInt64.ofInt 1))
                              { Epoch := current.Epoch,
                                Units := RolloutModel.upsertUnit current.Units update,
                                Failed := current.Failed, Blocked := current.Blocked }
                              original updates blockedID (seen.insert update.ID true) hsafeBody
                          · have hReadyF : update.Ready = false := by
                              cases hb : update.Ready <;> simp_all
                            simp only [hReadyF, Bool.false_eq_true, ite_false] at hsafeBody ⊢
                            exact ih (GoInt64.add idx (GoInt64.ofInt 1))
                              { Epoch := current.Epoch,
                                Units := RolloutModel.upsertUnit current.Units update,
                                Failed := current.Failed.append [update.ID],
                                Blocked := current.Blocked }
                              original updates blockedID (seen.insert update.ID true) hsafeBody
      · have hcondF : GoInt64.lt (GoInt64.add idx (GoInt64.ofInt 1))
            (GoInt64.ofInt (GoSlice.len updates)) = false := by
          cases hb : GoInt64.lt (GoInt64.add idx (GoInt64.ofInt 1))
            (GoInt64.ofInt (GoSlice.len updates)) <;> simp_all
        simp only [hcondF, Bool.false_eq_true, ite_false] at hsafe ⊢
        exact h3 blockedID current seen


theorem proof : ∀ inputs : GoTTAppSpec.Input,
    GoTTAppSpec.domain inputs →
    GoTTGenerated.Implementation.RolloutApplyRollout inputs =
      Outcome.ok (GoTTAppSpec.specification inputs) := by
  intro inputs hdomain
  unfold GoTTAppSpec.domain at hdomain
  unfold GoTTAppSpec.specification
  unfold RolloutModel.applyRolloutSafe at hdomain
  unfold RolloutModel.applyRollout
  unfold RolloutModel.initialState at hdomain ⊢
  unfold RolloutModel.applyRolloutFuel at hdomain ⊢
  rw [GoTTGenerated.Implementation.RolloutApplyRollout.eq_1]
  dsimp only
  apply applyRolloutLoop_eq
  · intro blockedID current seen
    unfold RolloutModel.finalize
    by_cases hlen : GoInt64.gt (GoInt64.ofInt (GoMap.len seen))
        (GoInt64.ofInt 0) = true
    · simp only [hlen, ite_true]
      cases hlookup : GoMap.lookup seen blockedID with
      | none =>
          simp only [Bool.false_eq_true, ite_false]
      | some value =>
          cases value <;> simp only [ite_true, Bool.false_eq_true, ite_false]
    · have hlenF : GoInt64.gt (GoInt64.ofInt (GoMap.len seen))
          (GoInt64.ofInt 0) = false := by
        cases hb : GoInt64.gt (GoInt64.ofInt (GoMap.len seen))
          (GoInt64.ofInt 0) <;> simp_all
      simp only [hlenF, Bool.false_eq_true, ite_false]
  · exact hdomain

theorem implementation_preserves_blocked
    (inputs : GoTTAppSpec.Input) (hdomain : GoTTAppSpec.domain inputs)
    (hblocked : inputs.state.Blocked = true) :
    ∃ state, GoTTGenerated.Implementation.RolloutApplyRollout inputs = Outcome.ok state ∧
      state.Blocked = true := by
  refine ⟨GoTTAppSpec.specification inputs, proof inputs hdomain, ?_⟩
  unfold GoTTAppSpec.specification
  exact RolloutModel.applyRollout_preserves_blocked inputs.state inputs.updates
    inputs.blockedID hblocked

end GoTTAppSpecProof
