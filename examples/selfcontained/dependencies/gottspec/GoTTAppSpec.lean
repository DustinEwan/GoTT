import GoTTGenerated.Types
import model.DependenciesModel

namespace GoTTAppSpec

abbrev Input := GoTTGenerated.Types.DependenciesDependenciesSatisfiedInput

def toOwner (o : GoTTGenerated.Types.DependenciesOwner) : DependenciesModel.Owner :=
  { name := o.Name, active := o.Active, level := o.Level }

def toTask (t : GoTTGenerated.Types.DependenciesTask) : DependenciesModel.Task :=
  { id := t.ID, status := t.Status, dependsOn := t.DependsOn, owner := t.Owner.map toOwner }

def mapTasks (tasks : GoTT.Runtime.GoSlice GoTTGenerated.Types.DependenciesTask) :
    GoTT.Runtime.GoSlice DependenciesModel.Task :=
  { isNil := tasks.isNil, elems := tasks.elems.map toTask }

def domain (inputs : Input) : Prop :=
  DependenciesModel.tasksASCII (mapTasks inputs.tasks) ∧
  DependenciesModel.taskASCII (toTask inputs.task) ∧
  DependenciesModel.dependenciesSatisfiedSafe (mapTasks inputs.tasks) (toTask inputs.task)

private def emptyTask : GoTTGenerated.Types.DependenciesTask :=
  { ID := [], Status := [], DependsOn := GoTT.Runtime.GoSlice.nil, Owner := none }

def domainWitness : { x // domain x } :=
  ⟨{ tasks := GoTT.Runtime.GoSlice.nil, task := emptyTask },
    by
      unfold domain
      simp [mapTasks, toTask, emptyTask, DependenciesModel.tasksASCII,
        DependenciesModel.taskASCII, DependenciesModel.asciiString,
        DependenciesModel.ownerASCII, DependenciesModel.dependenciesSatisfiedSafe,
        GoTT.Runtime.GoSlice.nil, GoTT.Runtime.GoInt64.eq,
        GoTT.Runtime.GoSlice.len_mk, GoTT.Runtime.GoInt64.ofInt]⟩

def specification (inputs : Input) : Bool :=
  DependenciesModel.dependenciesSatisfied (mapTasks inputs.tasks) (toTask inputs.task)

end GoTTAppSpec
