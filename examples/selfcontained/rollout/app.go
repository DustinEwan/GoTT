// Package rollout provides a self-contained pure state transition over units,
// cloned slices, a local non-iterated map, a range loop, and a structurally
// recursive countdown helper.
package rollout

import "slices"

// Unit is one rollout unit and its current readiness/revision.
type Unit struct {
	ID       string
	Ready    bool
	Revision int
}

// State is the rollout state returned by ApplyRollout.
type State struct {
	Epoch   int
	Units   []Unit
	Failed  []string
	Blocked bool
}

func containsFrom(ids []string, remaining int, target string) bool {
	if remaining <= 0 {
		return false
	}
	idx := len(ids) - remaining
	if idx < 0 || idx >= len(ids) {
		return false
	}
	if ids[idx] == target {
		return true
	}
	return containsFrom(ids, remaining-1, target)
}

func containsID(ids []string, target string) bool {
	return containsFrom(ids, len(ids), target)
}

func upsertFrom(units []Unit, update Unit, remaining int, acc []Unit, found bool) []Unit {
	if remaining <= 0 {
		if found {
			return acc
		}
		return append(acc, update)
	}
	idx := len(units) - remaining
	if idx < 0 || idx >= len(units) {
		return acc
	}
	unit := units[idx]
	if !found && unit.ID == update.ID {
		updated := Unit{ID: unit.ID, Ready: update.Ready, Revision: update.Revision}
		next := append(acc, updated)
		return upsertFrom(units, update, remaining-1, next, true)
	}
	next := append(acc, unit)
	return upsertFrom(units, update, remaining-1, next, found)
}

func upsertUnit(units []Unit, update Unit) []Unit {
	return upsertFrom(units, update, len(units), []Unit{}, false)
}

// ApplyRollout returns a new State after applying deduplicated updates.
//
// The input state and its slices are never mutated. Existing units are copied
// with slices.Clone, new units and failures are appended to fresh slices, and
// the local seen map is used only for lookup, insertion, and len.
func ApplyRollout(state State, updates []Unit, blockedID string) State {
	next := State{
		Epoch:   state.Epoch + 1,
		Units:   slices.Clone(state.Units),
		Failed:  []string{},
		Blocked: state.Blocked,
	}
	seen := map[string]bool{}
	for _, update := range updates {
		id := update.ID
		if id == "" || seen[id] {
			continue
		}
		seen[id] = true
		if containsID(state.Failed, id) {
			next.Blocked = true
			continue
		}
		if id == blockedID {
			continue
		}
		next.Units = upsertUnit(next.Units, update)
		if !update.Ready {
			next.Failed = append(next.Failed, id)
		}
	}
	if len(seen) > 0 && seen[blockedID] {
		next.Blocked = true
	}
	return next
}
