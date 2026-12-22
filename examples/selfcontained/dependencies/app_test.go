package dependencies

import "testing"

func intPtr(v int) *int {
	return &v
}

func TestDependenciesSatisfied(t *testing.T) {
	readyOwner := &Owner{Name: "ops", Active: true, Level: intPtr(1)}
	unrestrictedOwner := &Owner{Name: "release", Active: true}
	blockedOwner := &Owner{Name: "intern", Active: false}

	done := Task{ID: " build ", Status: StatusDone, Owner: readyOwner}
	pending := Task{ID: "deploy", Status: StatusPending, Owner: readyOwner}
	unrestricted := Task{ID: "Test", Status: StatusDone, Owner: unrestrictedOwner}
	inactive := Task{ID: "docs", Status: StatusDone, Owner: blockedOwner}
	noOwner := Task{ID: "release", Status: StatusDone}
	zeroLevel := Task{ID: "scan", Status: StatusDone, Owner: &Owner{Name: "bot", Active: true, Level: intPtr(0)}}

	tasks := []Task{done, pending, unrestricted, inactive, noOwner, zeroLevel}

	cases := []struct {
		name string
		task Task
		want bool
	}{
		{name: "no dependencies", task: Task{ID: "root", Status: StatusActive}, want: true},
		{name: "matching trimmed case-insensitive id", task: Task{DependsOn: []string{" build "}}, want: true},
		{name: "owner without level pointer", task: Task{DependsOn: []string{"test"}}, want: true},
		{name: "empty dependency", task: Task{DependsOn: []string{"  "}}, want: false},
		{name: "missing dependency", task: Task{DependsOn: []string{"missing"}}, want: false},
		{name: "pending dependency", task: Task{DependsOn: []string{"deploy"}}, want: false},
		{name: "inactive owner", task: Task{DependsOn: []string{"docs"}}, want: false},
		{name: "nil owner pointer", task: Task{DependsOn: []string{"release"}}, want: false},
		{name: "zero approval level", task: Task{DependsOn: []string{"scan"}}, want: false},
		{name: "all dependencies ready", task: Task{DependsOn: []string{"build", "test"}}, want: true},
		{name: "one dependency not ready", task: Task{DependsOn: []string{"build", "deploy"}}, want: false},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := DependenciesSatisfied(tasks, tc.task); got != tc.want {
				t.Fatalf("DependenciesSatisfied(%+v, %+v) = %v, want %v", tasks, tc.task, got, tc.want)
			}
		})
	}

	// A ready duplicate does not mask an unready duplicate with the same ID.
	duplicateTasks := []Task{
		{ID: "build", Status: StatusDone, Owner: readyOwner},
		{ID: " BUILD ", Status: StatusActive, Owner: readyOwner},
	}
	if DependenciesSatisfied(duplicateTasks, Task{DependsOn: []string{"build"}}) {
		t.Fatal("DependenciesSatisfied accepted a dependency with an unready duplicate match")
	}
}
