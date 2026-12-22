// Package dependencies provides a rich pure predicate over structs, a named
// string enum, pointer options, and slices.
package dependencies

import "strings"

// Status is a named string enum with a small set of valid states.
type Status string

const (
	StatusPending Status = "pending"
	StatusActive  Status = "active"
	StatusBlocked Status = "blocked"
	StatusDone    Status = "done"
)

// Owner describes an optional task owner. Level is an optional approval level.
type Owner struct {
	Name   string
	Active bool
	Level  *int
}

// Task describes a task and the IDs of tasks it depends on.
type Task struct {
	ID        string
	Status    Status
	DependsOn []string
	Owner     *Owner
}

func normalizedID(id string) string {
	return strings.TrimSpace(id)
}

func ownerApproved(owner *Owner) bool {
	if owner == nil {
		return false
	}
	if !owner.Active {
		return false
	}
	if owner.Level == nil {
		return true
	}
	return *owner.Level >= 1
}

func taskReady(candidate Task) bool {
	if candidate.Status != StatusDone {
		return false
	}
	return ownerApproved(candidate.Owner)
}

// dependencyReady reports whether rawDep resolves to at least one matching
// task and every matching task is ready. It is a single-loop helper so the
// entrypoint contains no nested loops.
func dependencyReady(tasks []Task, rawDep string) bool {
	dep := normalizedID(rawDep)
	if dep == "" {
		return false
	}
	found := false
	for _, candidate := range tasks {
		if !strings.EqualFold(normalizedID(candidate.ID), dep) {
			continue
		}
		if !taskReady(candidate) {
			return false
		}
		found = true
	}
	return found
}

// DependenciesSatisfied reports whether every dependency of task resolves to
// at least one matching task in tasks and every matching task is ready.
func DependenciesSatisfied(tasks []Task, task Task) bool {
	if len(task.DependsOn) == 0 {
		return true
	}
	for _, rawDep := range task.DependsOn {
		if !dependencyReady(tasks, rawDep) {
			return false
		}
	}
	return true
}
