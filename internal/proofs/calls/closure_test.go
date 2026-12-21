package calls

import (
	"errors"
	"testing"
)

func TestReachableClosureAcceptsPinnedAndParallelEdges(t *testing.T) {
	declared := []string{"Outer", "Inner"}
	if err := CheckReachableClosure([]CallEdge{{Caller: "Outer", Callee: "Inner", Site: "calls.go:7:20"}}, "Outer", declared); err != nil {
		t.Fatalf("pinned closure error = %v", err)
	}
	parallel := []CallEdge{
		{Caller: "Outer", Callee: "Inner", Site: "calls.go:7:20"},
		{Caller: "Outer", Callee: "Inner", Site: "calls.go:8:20"},
	}
	if err := CheckReachableClosure(parallel, "Outer", declared); err != nil {
		t.Fatalf("parallel callsite edges were not preserved/accepted: %v", err)
	}
}

func TestReachableClosureAcceptsAcyclicConvergenceAndValidUnreachableEdges(t *testing.T) {
	declared := []string{"Root", "Left", "Right", "Leaf"}
	edges := []CallEdge{
		{Caller: "Root", Callee: "Left", Site: "root-left"},
		{Caller: "Root", Callee: "Right", Site: "root-right"},
		{Caller: "Left", Callee: "Leaf", Site: "left-leaf"},
		{Caller: "Right", Callee: "Leaf", Site: "right-leaf"},
		{Caller: "Unreachable", Callee: "AlsoUnreachable", Site: "outside"},
	}
	if err := CheckReachableClosure(edges, "Root", declared); err != nil {
		t.Fatalf("acyclic/unreachable closure error = %v", err)
	}
}

func TestReachableClosureRejectsSetAndEdgeFailures(t *testing.T) {
	tests := []struct {
		name     string
		root     string
		declared []string
		edges    []CallEdge
	}{
		{name: "missing reachable function", root: "Outer", declared: []string{"Outer", "Inner"}},
		{name: "extra unreachable declared function", root: "Outer", declared: []string{"Outer", "Inner", "Extra"}, edges: []CallEdge{{Caller: "Outer", Callee: "Inner", Site: "site"}}},
		{name: "undeclared reachable callee", root: "Outer", declared: []string{"Outer"}, edges: []CallEdge{{Caller: "Outer", Callee: "Inner", Site: "site"}}},
		{name: "root not declared", root: "Missing", declared: []string{"Outer"}},
		{name: "duplicate declaration", root: "Outer", declared: []string{"Outer", "Outer"}},
		{name: "malformed reachable edge", root: "Outer", declared: []string{"Outer"}, edges: []CallEdge{{Caller: "Outer", Callee: "Outer"}}},
		{name: "malformed unreachable edge", root: "Outer", declared: []string{"Outer"}, edges: []CallEdge{{Caller: "Ghost", Callee: "Other", Site: ""}}},
		{name: "duplicate reachable edge", root: "Outer", declared: []string{"Outer", "Inner"}, edges: []CallEdge{{Caller: "Outer", Callee: "Inner", Site: "site"}, {Caller: "Outer", Callee: "Inner", Site: "site"}}},
		{name: "duplicate unreachable edge", root: "Outer", declared: []string{"Outer"}, edges: []CallEdge{{Caller: "Ghost", Callee: "Other", Site: "site"}, {Caller: "Ghost", Callee: "Other", Site: "site"}}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			if err := CheckReachableClosure(test.edges, test.root, test.declared); !errors.Is(err, ErrClosure) {
				t.Fatalf("error = %v, want ErrClosure", err)
			}
		})
	}
}

func TestReachableClosureUnusedDiagnosticsFollowDeclarationOrder(t *testing.T) {
	declared := []string{"Root", "UnusedC", "UnusedA", "UnusedB"}
	const want = `reachable call closure failure: extra unreachable declared function "UnusedC"`

	for i := 0; i < 200; i++ {
		err := CheckReachableClosure(nil, "Root", declared)
		if !errors.Is(err, ErrClosure) {
			t.Fatalf("iteration %d error = %v, want ErrClosure", i, err)
		}
		if err.Error() != want {
			t.Fatalf("iteration %d error = %q, want %q", i, err, want)
		}
	}
}

func TestReachableClosureRejectsReachableRecursion(t *testing.T) {
	tests := []struct {
		name  string
		edges []CallEdge
	}{
		{name: "self", edges: []CallEdge{{Caller: "Outer", Callee: "Outer", Site: "self"}}},
		{name: "mutual", edges: []CallEdge{{Caller: "Outer", Callee: "Inner", Site: "outer-inner"}, {Caller: "Inner", Callee: "Outer", Site: "inner-outer"}}},
		{name: "longer cycle", edges: []CallEdge{{Caller: "Outer", Callee: "Inner", Site: "outer-inner"}, {Caller: "Inner", Callee: "Third", Site: "inner-third"}, {Caller: "Third", Callee: "Outer", Site: "third-outer"}}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			declared := []string{"Outer", "Inner", "Third"}
			if test.name == "self" {
				declared = []string{"Outer"}
			} else if test.name == "mutual" {
				declared = []string{"Outer", "Inner"}
			}
			if err := CheckReachableClosure(test.edges, "Outer", declared); !errors.Is(err, ErrClosure) {
				t.Fatalf("error = %v, want ErrClosure", err)
			}
		})
	}
}

func TestReachableClosureIgnoresOnlyUnreachableReachability(t *testing.T) {
	// An edge from an unreachable caller does not make its callee reachable;
	// declaring that callee therefore still fails the exact-set requirement.
	err := CheckReachableClosure([]CallEdge{{Caller: "Ghost", Callee: "Inner", Site: "outside"}}, "Outer", []string{"Outer", "Inner"})
	if !errors.Is(err, ErrClosure) {
		t.Fatalf("unreachable caller incorrectly reached declared callee: %v", err)
	}
}
