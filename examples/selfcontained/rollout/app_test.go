package rollout

import (
	"reflect"
	"testing"
)

func TestApplyRollout(t *testing.T) {
	initial := State{
		Epoch: 4,
		Units: []Unit{
			{ID: "api", Ready: true, Revision: 2},
			{ID: "worker", Ready: false, Revision: 1},
		},
		Failed:  []string{"stuck"},
		Blocked: false,
	}
	initialUnits := append([]Unit(nil), initial.Units...)

	updates := []Unit{
		{ID: "api", Ready: false, Revision: 3},
		{ID: "", Ready: true, Revision: 1},
		{ID: "api", Ready: true, Revision: 9},
		{ID: "worker", Ready: true, Revision: 2},
		{ID: "web", Ready: true, Revision: 1},
		{ID: "batch", Ready: false, Revision: 5},
	}

	got := ApplyRollout(initial, updates, "hold")

	if got.Epoch != 5 {
		t.Fatalf("Epoch = %d, want 5", got.Epoch)
	}
	if got.Blocked {
		t.Fatal("Blocked = true, want false")
	}
	wantUnits := []Unit{
		{ID: "api", Ready: false, Revision: 3},
		{ID: "worker", Ready: true, Revision: 2},
		{ID: "web", Ready: true, Revision: 1},
		{ID: "batch", Ready: false, Revision: 5},
	}
	if !reflect.DeepEqual(got.Units, wantUnits) {
		t.Fatalf("Units = %+v, want %+v", got.Units, wantUnits)
	}
	wantFailed := []string{"api", "batch"}
	if !reflect.DeepEqual(got.Failed, wantFailed) {
		t.Fatalf("Failed = %v, want %v", got.Failed, wantFailed)
	}
	if !reflect.DeepEqual(initial.Units, initialUnits) {
		t.Fatalf("ApplyRollout mutated the input state units: got %+v, want %+v", initial.Units, initialUnits)
	}
	if !reflect.DeepEqual(initial.Failed, []string{"stuck"}) {
		t.Fatalf("ApplyRollout mutated the input failed list: %v", initial.Failed)
	}
}

func TestApplyRolloutBlockedByFailedID(t *testing.T) {
	got := ApplyRollout(State{
		Epoch:  1,
		Units:  []Unit{{ID: "api", Ready: true, Revision: 1}},
		Failed: []string{"stuck"},
	}, []Unit{{ID: "stuck", Ready: true, Revision: 2}}, "hold")
	if !got.Blocked {
		t.Fatal("Blocked = false, want true for an ID already in Failed")
	}
	if len(got.Units) != 1 || got.Units[0].ID != "api" {
		t.Fatalf("Units = %+v, want only the cloned api unit", got.Units)
	}
	if len(got.Failed) != 0 {
		t.Fatalf("Failed = %v, want fresh empty list", got.Failed)
	}
}

func TestApplyRolloutBlockedByBlockedID(t *testing.T) {
	got := ApplyRollout(State{
		Epoch: 2,
		Units: []Unit{{ID: "api", Ready: true, Revision: 1}},
	}, []Unit{
		{ID: "hold", Ready: true, Revision: 7},
		{ID: "web", Ready: true, Revision: 1},
	}, "hold")
	if !got.Blocked {
		t.Fatal("Blocked = false, want true when an update matches blockedID")
	}
	if len(got.Units) != 2 || got.Units[1].ID != "web" {
		t.Fatalf("Units = %+v, want cloned api plus web (hold skipped)", got.Units)
	}
}

func TestApplyRolloutEmptyUpdates(t *testing.T) {
	initialUnits := []Unit{{ID: "api", Ready: true, Revision: 1}}
	got := ApplyRollout(State{Epoch: 9, Units: initialUnits, Failed: []string{"old"}, Blocked: true}, nil, "hold")
	if got.Epoch != 10 || !got.Blocked {
		t.Fatalf("State = %+v, want Epoch 10 and Blocked true", got)
	}
	if !reflect.DeepEqual(got.Units, initialUnits) {
		t.Fatalf("Units = %+v, want %+v", got.Units, initialUnits)
	}
	if got.Failed == nil || len(got.Failed) != 0 {
		t.Fatalf("Failed = %#v, want fresh non-nil empty slice", got.Failed)
	}
}
