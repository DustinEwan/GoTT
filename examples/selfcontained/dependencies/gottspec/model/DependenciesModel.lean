import GoTTRuntime

namespace DependenciesModel

abbrev Status := GoTT.Runtime.GoString

structure Owner where
  name : GoTT.Runtime.GoString
  active : Bool
  level : Option GoTT.Runtime.GoInt64

structure Task where
  id : GoTT.Runtime.GoString
  status : Status
  dependsOn : GoTT.Runtime.GoSlice GoTT.Runtime.GoString
  owner : Option Owner

/-- Explicit ASCII domain assumption for the ASCII-only string helpers. -/
def asciiString (s : GoTT.Runtime.GoString) : Prop :=
  ∀ b, b ∈ s → b.toNat < 128

def ownerASCII : Option Owner → Prop
  | none => True
  | some o => asciiString o.name

def taskASCII (t : Task) : Prop :=
  asciiString t.id ∧ asciiString t.status ∧
    (∀ dep, dep ∈ t.dependsOn.elems → asciiString dep) ∧
    ownerASCII t.owner

def tasksASCII (tasks : GoTT.Runtime.GoSlice Task) : Prop :=
  ∀ t, t ∈ tasks.elems → taskASCII t

def doneStatus : GoTT.Runtime.GoString := [100, 111, 110, 101]

def normalizedID (id : GoTT.Runtime.GoString) : GoTT.Runtime.GoString :=
  GoTT.Runtime.GoString.trimSpace id

def ownerApproved : Option Owner → Bool
  | none => false
  | some o =>
      if o.active then
        match o.level with
        | none => true
        | some level => GoTT.Runtime.GoInt64.ge level (GoTT.Runtime.GoInt64.ofInt 1)
      else
        false

def taskReady (t : Task) : Bool :=
  if GoTT.Runtime.GoString.eq t.status doneStatus then
    ownerApproved t.owner
  else
    false

def dependencyLoop (fuel : Nat) (found : Bool) (idx : GoTT.Runtime.GoInt64)
    (tasks : GoTT.Runtime.GoSlice Task) (dep : GoTT.Runtime.GoString)
    (bound : GoTT.Runtime.GoInt64) : Bool :=
  let next := GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1)
  if GoTT.Runtime.GoInt64.lt next bound then
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        match GoTT.Runtime.GoSlice.get? tasks (GoTT.Runtime.GoInt64.toInt next) with
        | none => false
        | some candidate =>
            if GoTT.Runtime.GoString.equalFold (normalizedID candidate.id) dep then
              if taskReady candidate then
                dependencyLoop fuel' true next tasks dep bound
              else
                false
            else
              dependencyLoop fuel' found next tasks dep bound
  else
    found

def dependencyLoopSafe : Nat → Bool → GoTT.Runtime.GoInt64 →
    GoTT.Runtime.GoSlice Task → GoTT.Runtime.GoString →
    GoTT.Runtime.GoInt64 → Prop
  | 0, _, idx, _, _, bound =>
      let next := GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1)
      if GoTT.Runtime.GoInt64.lt next bound then False else True
  | fuel' + 1, found, idx, tasks, dep, bound =>
      let next := GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1)
      if GoTT.Runtime.GoInt64.lt next bound then
        match GoTT.Runtime.GoSlice.get? tasks (GoTT.Runtime.GoInt64.toInt next) with
        | none => False
        | some candidate =>
            if GoTT.Runtime.GoString.equalFold (normalizedID candidate.id) dep then
              if taskReady candidate then
                dependencyLoopSafe fuel' true next tasks dep bound
              else
                True
            else
              dependencyLoopSafe fuel' found next tasks dep bound
      else
        True

def dependencyReady (tasks : GoTT.Runtime.GoSlice Task)
    (rawDep : GoTT.Runtime.GoString) : Bool :=
  let dep := normalizedID rawDep
  if GoTT.Runtime.GoString.eq dep [] then
    false
  else
    let bound := GoTT.Runtime.GoInt64.ofInt (GoTT.Runtime.GoSlice.len tasks)
    let start := GoTT.Runtime.GoInt64.ofInt (-1)
    let fuel := Nat.succ (Int.toNat
      ((GoTT.Runtime.GoInt64.toInt bound) - (GoTT.Runtime.GoInt64.toInt start)))
    dependencyLoop fuel false start tasks dep bound

def dependencyReadySafe (tasks : GoTT.Runtime.GoSlice Task)
    (rawDep : GoTT.Runtime.GoString) : Prop :=
  let dep := normalizedID rawDep
  if GoTT.Runtime.GoString.eq dep [] then
    True
  else
    let bound := GoTT.Runtime.GoInt64.ofInt (GoTT.Runtime.GoSlice.len tasks)
    let start := GoTT.Runtime.GoInt64.ofInt (-1)
    let fuel := Nat.succ (Int.toNat
      ((GoTT.Runtime.GoInt64.toInt bound) - (GoTT.Runtime.GoInt64.toInt start)))
    dependencyLoopSafe fuel false start tasks dep bound

def dependenciesLoop (fuel : Nat) (idx : GoTT.Runtime.GoInt64)
    (tasks : GoTT.Runtime.GoSlice Task)
    (deps : GoTT.Runtime.GoSlice GoTT.Runtime.GoString)
    (bound : GoTT.Runtime.GoInt64) : Bool :=
  let next := GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1)
  if GoTT.Runtime.GoInt64.lt next bound then
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        match GoTT.Runtime.GoSlice.get? deps (GoTT.Runtime.GoInt64.toInt next) with
        | none => false
        | some rawDep =>
            if dependencyReady tasks rawDep then
              dependenciesLoop fuel' next tasks deps bound
            else
              false
  else
    true

def dependenciesLoopSafe : Nat → GoTT.Runtime.GoInt64 →
    GoTT.Runtime.GoSlice Task → GoTT.Runtime.GoSlice GoTT.Runtime.GoString →
    GoTT.Runtime.GoInt64 → Prop
  | 0, idx, _, _, bound =>
      let next := GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1)
      if GoTT.Runtime.GoInt64.lt next bound then False else True
  | fuel' + 1, idx, tasks, deps, bound =>
      let next := GoTT.Runtime.GoInt64.add idx (GoTT.Runtime.GoInt64.ofInt 1)
      if GoTT.Runtime.GoInt64.lt next bound then
        match GoTT.Runtime.GoSlice.get? deps (GoTT.Runtime.GoInt64.toInt next) with
        | none => False
        | some rawDep =>
            dependencyReadySafe tasks rawDep ∧
              (if dependencyReady tasks rawDep then
                dependenciesLoopSafe fuel' next tasks deps bound
              else
                True)
      else
        True

def dependenciesSatisfied (tasks : GoTT.Runtime.GoSlice Task) (task : Task) : Bool :=
  let deps := task.dependsOn
  if GoTT.Runtime.GoInt64.eq (GoTT.Runtime.GoInt64.ofInt (GoTT.Runtime.GoSlice.len deps))
      (GoTT.Runtime.GoInt64.ofInt 0) then
    true
  else
    let bound := GoTT.Runtime.GoInt64.ofInt (GoTT.Runtime.GoSlice.len deps)
    let start := GoTT.Runtime.GoInt64.ofInt (-1)
    let fuel := Nat.succ (Int.toNat
      ((GoTT.Runtime.GoInt64.toInt bound) - (GoTT.Runtime.GoInt64.toInt start)))
    dependenciesLoop fuel start tasks deps bound

def dependenciesSatisfiedSafe (tasks : GoTT.Runtime.GoSlice Task) (task : Task) : Prop :=
  let deps := task.dependsOn
  if GoTT.Runtime.GoInt64.eq (GoTT.Runtime.GoInt64.ofInt (GoTT.Runtime.GoSlice.len deps))
      (GoTT.Runtime.GoInt64.ofInt 0) then
    True
  else
    let bound := GoTT.Runtime.GoInt64.ofInt (GoTT.Runtime.GoSlice.len deps)
    let start := GoTT.Runtime.GoInt64.ofInt (-1)
    let fuel := Nat.succ (Int.toNat
      ((GoTT.Runtime.GoInt64.toInt bound) - (GoTT.Runtime.GoInt64.toInt start)))
    dependenciesLoopSafe fuel start tasks deps bound

end DependenciesModel
