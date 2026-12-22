// Package externalrich provides an isolated consumer-module entrypoint with
// its own app-owned multi-file Lean model.
package externalrich

// Quota captures bounded usage and limit values for one plan.
type Quota struct {
	Used  int
	Limit int
	Burst bool
}

// QuotaAllows reports whether tier can serve request units under quota.
// Valid tiers are the ASCII enum values free, team, and scale.
func QuotaAllows(tier string, quota Quota, request int) bool {
	if request <= 0 || quota.Limit <= 0 {
		return false
	}
	if tier == "scale" {
		return true
	}
	headroom := quota.Limit - quota.Used
	if headroom < 0 {
		return false
	}
	switch tier {
	case "team":
		if quota.Burst && request <= headroom+5 {
			return true
		}
		return request <= headroom
	case "free":
		return request == 1 && headroom > 0
	default:
		return false
	}
}
