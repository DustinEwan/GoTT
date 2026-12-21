package calls

import (
	"errors"
	"fmt"
)

// CallEdge is one static call site. Site is an opaque, canonical callsite
// identity (the integration checks use file:line:column). Parallel edges with
// different sites remain distinct; an exact duplicate triple is malformed.
type CallEdge struct {
	Caller string
	Callee string
	Site   string
}

// ErrClosure identifies all reachable-call closure failures.
var ErrClosure = errors.New("reachable call closure failure")

// CheckReachableClosure checks the declared pure, acyclic call closure rooted
// at root. Reachability is computed iteratively from the root. Every declared
// function must be reachable, and every function reached from the root must be
// declared. Edges whose caller is unreachable do not contribute to reachability
// and are otherwise ignored, but all supplied edges must be structurally valid
// and exact duplicates are rejected.
//
// The check deliberately retains every non-duplicate callsite edge while doing
// its work. Parallel edges and converging acyclic graphs are allowed; self
// recursion and every reachable cycle (including mutual recursion) are not.
func CheckReachableClosure(edges []CallEdge, root string, declared []string) error {
	if root == "" {
		return fmt.Errorf("%w: empty root", ErrClosure)
	}

	declaredSet := make(map[string]struct{}, len(declared))
	for _, name := range declared {
		if name == "" {
			return fmt.Errorf("%w: empty declared function", ErrClosure)
		}
		if _, exists := declaredSet[name]; exists {
			return fmt.Errorf("%w: duplicate declared function %q", ErrClosure, name)
		}
		declaredSet[name] = struct{}{}
	}
	if _, ok := declaredSet[root]; !ok {
		return fmt.Errorf("%w: root %q is not declared", ErrClosure, root)
	}

	// Validate the input once, without discarding callsite or parallel-edge
	// information. Reachability below decides which edges are in scope.
	seenEdges := make(map[CallEdge]struct{}, len(edges))
	outgoing := make(map[string][]CallEdge, len(edges))
	for _, edge := range edges {
		if edge.Caller == "" || edge.Callee == "" || edge.Site == "" {
			return fmt.Errorf("%w: malformed edge %+v", ErrClosure, edge)
		}
		if _, exists := seenEdges[edge]; exists {
			return fmt.Errorf("%w: duplicate edge %+v", ErrClosure, edge)
		}
		seenEdges[edge] = struct{}{}
		outgoing[edge.Caller] = append(outgoing[edge.Caller], edge)
	}

	reachable := map[string]struct{}{root: {}}
	worklist := []string{root}
	adjacency := make(map[string][]CallEdge, len(declaredSet))
	for len(worklist) != 0 {
		caller := worklist[0]
		worklist = worklist[1:]
		for _, edge := range outgoing[caller] {
			if _, ok := declaredSet[edge.Callee]; !ok {
				return fmt.Errorf("%w: reachable edge %+v calls undeclared function %q", ErrClosure, edge, edge.Callee)
			}
			if edge.Caller == edge.Callee {
				return fmt.Errorf("%w: reachable self-recursion at %+v", ErrClosure, edge)
			}
			adjacency[caller] = append(adjacency[caller], edge)
			if _, seen := reachable[edge.Callee]; !seen {
				reachable[edge.Callee] = struct{}{}
				worklist = append(worklist, edge.Callee)
			}
		}
	}

	for _, name := range declared {
		if _, ok := reachable[name]; !ok {
			return fmt.Errorf("%w: extra unreachable declared function %q", ErrClosure, name)
		}
	}
	for name := range reachable {
		if _, ok := declaredSet[name]; !ok {
			return fmt.Errorf("%w: reachable function %q is undeclared", ErrClosure, name)
		}
	}
	if len(reachable) != len(declaredSet) {
		return fmt.Errorf("%w: reachable set %d differs from declared set %d", ErrClosure, len(reachable), len(declaredSet))
	}

	// Kahn's algorithm is iterative and counts parallel edges individually.
	// Thus callsite/parallel edges are preserved rather than collapsed into a
	// single caller/callee pair. A remaining nonzero indegree denotes a cycle.
	indegree := make(map[string]int, len(reachable))
	for name := range reachable {
		indegree[name] = 0
	}
	for _, callerEdges := range adjacency {
		for _, edge := range callerEdges {
			indegree[edge.Callee]++
		}
	}
	ready := make([]string, 0, len(reachable))
	for name, degree := range indegree {
		if degree == 0 {
			ready = append(ready, name)
		}
	}
	processed := 0
	for len(ready) != 0 {
		name := ready[0]
		ready = ready[1:]
		processed++
		for _, edge := range adjacency[name] {
			indegree[edge.Callee]--
			if indegree[edge.Callee] == 0 {
				ready = append(ready, edge.Callee)
			}
		}
	}
	if processed != len(reachable) {
		return fmt.Errorf("%w: reachable recursion/cycle involving %d function(s)", ErrClosure, len(reachable)-processed)
	}
	return nil
}
