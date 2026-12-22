import GoTTAppSpec
import GoTTGenerated.Implementation

namespace GoTTAppSpecProof

open GoTT.Runtime

private theorem normalizedID_eq (s : GoTT.Runtime.GoString) :
    GoTTGenerated.Implementation.DependenciesNormalizedID s =
      Outcome.ok (DependenciesModel.normalizedID s) := by
  unfold GoTTGenerated.Implementation.DependenciesNormalizedID
  unfold DependenciesModel.normalizedID
  simp

private theorem ownerApproved_eq (o : Option GoTTGenerated.Types.DependenciesOwner) :
    GoTTGenerated.Implementation.DependenciesOwnerApproved o =
      Outcome.ok (DependenciesModel.ownerApproved (o.map GoTTAppSpec.toOwner)) := by
  unfold GoTTGenerated.Implementation.DependenciesOwnerApproved
  unfold DependenciesModel.ownerApproved
  unfold GoTTAppSpec.toOwner
  cases o with
  | none => simp
  | some owner =>
      cases hActive : owner.Active <;> cases hLevel : owner.Level <;>
        simp [hActive, hLevel, Outcome.bind_ok]

private theorem taskReady_eq (t : GoTTGenerated.Types.DependenciesTask) :
    GoTTGenerated.Implementation.DependenciesTaskReady t =
      Outcome.ok (DependenciesModel.taskReady (GoTTAppSpec.toTask t)) := by
  unfold GoTTGenerated.Implementation.DependenciesTaskReady
  unfold DependenciesModel.taskReady
  unfold GoTTAppSpec.toTask
  unfold DependenciesModel.doneStatus
  cases hStatus : GoTT.Runtime.GoString.eq t.Status [100, 111, 110, 101] <;>
    simp only [hStatus, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      ite_true, ite_false, Outcome.bind_ok, ownerApproved_eq]

private theorem mapTasks_get? (tasks : GoTT.Runtime.GoSlice GoTTGenerated.Types.DependenciesTask)
    (i : Int) :
    GoTT.Runtime.GoSlice.get? (GoTTAppSpec.mapTasks tasks) i =
      (GoTT.Runtime.GoSlice.get? tasks i).map GoTTAppSpec.toTask := by
  unfold GoTTAppSpec.mapTasks
  exact GoTT.Runtime.GoSlice.get?_map tasks GoTTAppSpec.toTask i

private theorem toTask_id (t : GoTTGenerated.Types.DependenciesTask) :
    (GoTTAppSpec.toTask t).id = t.ID := rfl

private theorem mapTasks_len (tasks : GoTT.Runtime.GoSlice GoTTGenerated.Types.DependenciesTask) :
    GoTT.Runtime.GoSlice.len (GoTTAppSpec.mapTasks tasks) =
      GoTT.Runtime.GoSlice.len tasks := by
  unfold GoTTAppSpec.mapTasks
  exact GoTT.Runtime.GoSlice.len_map tasks GoTTAppSpec.toTask

private theorem toTask_dependsOn (t : GoTTGenerated.Types.DependenciesTask) :
    (GoTTAppSpec.toTask t).dependsOn = t.DependsOn := rfl

private theorem dependencyLoop_eq
    (block_b5 : Bool → Outcome Bool) (block_b7 : Outcome Bool)
    (h5 : ∀ b, block_b5 b = Outcome.ok b)
    (h7 : block_b7 = Outcome.ok false)
    (fuel : Nat) (found : Bool) (idx : GoTT.Runtime.GoInt64)
    (tasks : GoTT.Runtime.GoSlice GoTTGenerated.Types.DependenciesTask)
    (dep : GoTT.Runtime.GoString) (bound : GoTT.Runtime.GoInt64)
    (hsafe : DependenciesModel.dependencyLoopSafe fuel found idx
      (GoTTAppSpec.mapTasks tasks) dep bound) :
    GoTTGenerated.Implementation.DependenciesDependencyReady.loop_b3
        block_b5 block_b7 fuel found idx tasks dep bound =
      Outcome.ok (DependenciesModel.dependencyLoop fuel found idx
        (GoTTAppSpec.mapTasks tasks) dep bound) := by
  induction fuel generalizing found idx with
  | zero =>
      unfold DependenciesModel.dependencyLoop
      unfold DependenciesModel.dependencyLoopSafe at hsafe
      dsimp only at hsafe
      simp only [GoTTGenerated.Implementation.DependenciesDependencyReady.loop_b3]
      cases hcond : GoTT.Runtime.GoInt64.lt
          (GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1)) bound <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, h5]
      simp [hcond] at hsafe
  | succ fuel ih =>
      unfold DependenciesModel.dependencyLoop
      unfold DependenciesModel.dependencyLoopSafe at hsafe
      dsimp only at hsafe
      simp only [GoTTGenerated.Implementation.DependenciesDependencyReady.loop_b3]
      cases hcond : GoTT.Runtime.GoInt64.lt
          (GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1)) bound <;>
        simp only [Bool.false_eq_true, ite_false, ite_true]
      · simp [hcond] at hsafe
        simp [h5]
      · simp only [mapTasks_get?, hcond, ite_true] at hsafe
        cases hget : GoTT.Runtime.GoSlice.get?
            tasks (GoTT.Runtime.GoInt64.toInt
              (GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1))) with
        | none =>
            simp [hget] at hsafe
        | some candidate =>
            simp only [hget, Option.map_some, toTask_id,
              DependenciesModel.normalizedID] at hsafe
            simp only [mapTasks_get?, hget, Option.map_some, normalizedID_eq,
              taskReady_eq, Outcome.bind_ok, DependenciesModel.normalizedID, toTask_id]
            by_cases heq : GoTT.Runtime.GoString.equalFold
                (GoTT.Runtime.GoString.trimSpace candidate.ID) dep = true
            · simp only [heq, ite_true] at hsafe ⊢
              by_cases hready : DependenciesModel.taskReady
                  (GoTTAppSpec.toTask candidate) = true
              · simp only [hready, ite_true] at hsafe ⊢
                exact ih true
                  (GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1)) hsafe
              · have hreadyFalse : DependenciesModel.taskReady
                    (GoTTAppSpec.toTask candidate) = false := by
                  cases hb : DependenciesModel.taskReady (GoTTAppSpec.toTask candidate) <;>
                    simp_all
                simp only [hreadyFalse, Bool.false_eq_true, ite_false] at hsafe ⊢
                exact h7
            · have heqFalse : GoTT.Runtime.GoString.equalFold
                  (GoTT.Runtime.GoString.trimSpace candidate.ID) dep = false := by
                cases hb : GoTT.Runtime.GoString.equalFold
                    (GoTT.Runtime.GoString.trimSpace candidate.ID) dep <;>
                  simp_all
              simp only [heqFalse, Bool.false_eq_true, ite_false] at hsafe ⊢
              exact ih found
                (GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1)) hsafe

private theorem dependencyReady_eq
    (tasks : GoTT.Runtime.GoSlice GoTTGenerated.Types.DependenciesTask)
    (rawDep : GoTT.Runtime.GoString)
    (hsafe : DependenciesModel.dependencyReadySafe (GoTTAppSpec.mapTasks tasks) rawDep) :
    GoTTGenerated.Implementation.DependenciesDependencyReady tasks rawDep =
      Outcome.ok (DependenciesModel.dependencyReady (GoTTAppSpec.mapTasks tasks) rawDep) := by
  unfold GoTTGenerated.Implementation.DependenciesDependencyReady
  unfold DependenciesModel.dependencyReady
  unfold DependenciesModel.dependencyReadySafe at hsafe
  dsimp only at hsafe
  dsimp only
  simp only [normalizedID_eq, Outcome.bind_ok, DependenciesModel.normalizedID]
  simp only [DependenciesModel.normalizedID, mapTasks_len] at hsafe
  by_cases hempty : GoTT.Runtime.GoString.eq
      (GoTT.Runtime.GoString.trimSpace rawDep) [] = true
  · simp only [hempty, ite_true] at hsafe ⊢
  · have hemptyFalse : GoTT.Runtime.GoString.eq
        (GoTT.Runtime.GoString.trimSpace rawDep) [] = false := by
      cases hb : GoTT.Runtime.GoString.eq (GoTT.Runtime.GoString.trimSpace rawDep) [] <;>
        simp_all
    simp only [hemptyFalse, Bool.false_eq_true, ite_false, mapTasks_len] at hsafe ⊢
    have hloop := dependencyLoop_eq
      (fun _x2 => Outcome.ok _x2) (Outcome.ok false) (fun _ => rfl) rfl
      (Nat.succ (Int.toNat
        ((GoTT.Runtime.GoInt64.toInt
            (GoTT.Runtime.GoInt64.ofInt (GoTT.Runtime.GoSlice.len tasks))) -
          (GoTT.Runtime.GoInt64.toInt (GoTT.Runtime.GoInt64.ofInt (-1))))))
      false (GoTT.Runtime.GoInt64.ofInt (-1)) tasks
      (GoTT.Runtime.GoString.trimSpace rawDep)
      (GoTT.Runtime.GoInt64.ofInt (GoTT.Runtime.GoSlice.len tasks))
      hsafe
    rw [hloop]

private theorem dependenciesLoop_eq
    (block_b5 block_b6 : Outcome Bool)
    (h5 : block_b5 = Outcome.ok true)
    (h6 : block_b6 = Outcome.ok false)
    (fuel : Nat) (idx : GoTT.Runtime.GoInt64)
    (tasks : GoTT.Runtime.GoSlice GoTTGenerated.Types.DependenciesTask)
    (deps : GoTT.Runtime.GoSlice GoTT.Runtime.GoString)
    (bound : GoTT.Runtime.GoInt64)
    (hsafe : DependenciesModel.dependenciesLoopSafe fuel idx
      (GoTTAppSpec.mapTasks tasks) deps bound) :
    GoTTGenerated.Implementation.DependenciesDependenciesSatisfied.loop_b3
        block_b5 block_b6 fuel idx tasks deps bound =
      Outcome.ok (DependenciesModel.dependenciesLoop fuel idx
        (GoTTAppSpec.mapTasks tasks) deps bound) := by
  induction fuel generalizing idx with
  | zero =>
      unfold DependenciesModel.dependenciesLoop
      unfold DependenciesModel.dependenciesLoopSafe at hsafe
      dsimp only at hsafe
      simp only [GoTTGenerated.Implementation.DependenciesDependenciesSatisfied.loop_b3]
      cases hcond : GoTT.Runtime.GoInt64.lt
          (GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1)) bound <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, h5]
      simp [hcond] at hsafe
  | succ fuel ih =>
      unfold DependenciesModel.dependenciesLoop
      unfold DependenciesModel.dependenciesLoopSafe at hsafe
      dsimp only at hsafe
      simp only [GoTTGenerated.Implementation.DependenciesDependenciesSatisfied.loop_b3]
      cases hcond : GoTT.Runtime.GoInt64.lt
          (GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1)) bound <;>
        simp only [Bool.false_eq_true, ite_false, ite_true]
      · simp [hcond] at hsafe
        exact h5
      · simp only [hcond, ite_true] at hsafe
        cases hget : GoTT.Runtime.GoSlice.get?
            deps (GoTT.Runtime.GoInt64.toInt
              (GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1))) with
        | none =>
            simp [hget] at hsafe
        | some rawDep =>
            simp only [hget] at hsafe ⊢
            by_cases hready : DependenciesModel.dependencyReady
                (GoTTAppSpec.mapTasks tasks) rawDep = true
            · simp only [hready, ite_true] at hsafe ⊢
              have hinner : DependenciesModel.dependencyReadySafe
                  (GoTTAppSpec.mapTasks tasks) rawDep := hsafe.1
              have hrec : DependenciesModel.dependenciesLoopSafe fuel
                  (GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1))
                  (GoTTAppSpec.mapTasks tasks) deps bound := hsafe.2
              simp only [dependencyReady_eq tasks rawDep hinner, hready, ite_true,
                Outcome.bind_ok]
              exact ih (GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1)) hrec
            · have hreadyFalse : DependenciesModel.dependencyReady
                  (GoTTAppSpec.mapTasks tasks) rawDep = false := by
                cases hb : DependenciesModel.dependencyReady
                    (GoTTAppSpec.mapTasks tasks) rawDep <;>
                  simp_all
              simp only [hreadyFalse, Bool.false_eq_true, ite_false] at hsafe ⊢
              have hinner : DependenciesModel.dependencyReadySafe
                  (GoTTAppSpec.mapTasks tasks) rawDep := hsafe.1
              simp only [dependencyReady_eq tasks rawDep hinner, hreadyFalse,
                Bool.false_eq_true, ite_false, Outcome.bind_ok]
              exact h6

theorem proof :
    ∀ inputs, GoTTAppSpec.domain inputs →
      GoTTGenerated.Implementation.DependenciesDependenciesSatisfied inputs =
        Outcome.ok (GoTTAppSpec.specification inputs) := by
  intro inputs hdomain
  rcases hdomain with ⟨_, _, hsafe⟩
  unfold GoTTGenerated.Implementation.DependenciesDependenciesSatisfied
  unfold GoTTAppSpec.specification
  unfold DependenciesModel.dependenciesSatisfied
  unfold DependenciesModel.dependenciesSatisfiedSafe at hsafe
  dsimp only at hsafe
  dsimp only
  simp only [toTask_dependsOn] at hsafe ⊢
  by_cases hempty : GoTT.Runtime.GoInt64.eq
      (GoTT.Runtime.GoInt64.ofInt
        (GoTT.Runtime.GoSlice.len inputs.task.DependsOn))
      (GoTT.Runtime.GoInt64.ofInt 0) = true
  · simp only [hempty, ite_true] at hsafe ⊢
  · have hemptyFalse : GoTT.Runtime.GoInt64.eq
        (GoTT.Runtime.GoInt64.ofInt
          (GoTT.Runtime.GoSlice.len inputs.task.DependsOn))
        (GoTT.Runtime.GoInt64.ofInt 0) = false := by
      cases hb : GoTT.Runtime.GoInt64.eq
          (GoTT.Runtime.GoInt64.ofInt
            (GoTT.Runtime.GoSlice.len inputs.task.DependsOn))
          (GoTT.Runtime.GoInt64.ofInt 0) <;>
        simp_all
    simp only [hemptyFalse, Bool.false_eq_true, ite_false] at hsafe ⊢
    exact dependenciesLoop_eq (Outcome.ok true) (Outcome.ok false) rfl rfl
      (Nat.succ (Int.toNat
        ((GoTT.Runtime.GoInt64.toInt
            (GoTT.Runtime.GoInt64.ofInt
              (GoTT.Runtime.GoSlice.len inputs.task.DependsOn))) -
          (GoTT.Runtime.GoInt64.toInt (GoTT.Runtime.GoInt64.ofInt (-1))))))
      (GoTT.Runtime.GoInt64.ofInt (-1)) inputs.tasks
      inputs.task.DependsOn
      (GoTT.Runtime.GoInt64.ofInt
        (GoTT.Runtime.GoSlice.len inputs.task.DependsOn)) hsafe

end GoTTAppSpecProof
