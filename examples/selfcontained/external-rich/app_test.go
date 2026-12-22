package externalrich

import "testing"

func TestQuotaAllows(t *testing.T) {
	cases := []struct {
		name    string
		tier    string
		quota   Quota
		request int
		want    bool
	}{
		{name: "non-positive request", tier: "scale", quota: Quota{Limit: 10}, request: 0, want: false},
		{name: "non-positive limit", tier: "scale", quota: Quota{Limit: 0}, request: 1, want: false},
		{name: "scale ignores headroom", tier: "scale", quota: Quota{Used: 50, Limit: 10}, request: 7, want: true},
		{name: "overused quota", tier: "team", quota: Quota{Used: 11, Limit: 10}, request: 1, want: false},
		{name: "team within headroom", tier: "team", quota: Quota{Used: 7, Limit: 10}, request: 3, want: true},
		{name: "team over headroom", tier: "team", quota: Quota{Used: 7, Limit: 10}, request: 4, want: false},
		{name: "team burst within allowance", tier: "team", quota: Quota{Used: 7, Limit: 10, Burst: true}, request: 8, want: true},
		{name: "team burst beyond allowance", tier: "team", quota: Quota{Used: 7, Limit: 10, Burst: true}, request: 9, want: false},
		{name: "free single request", tier: "free", quota: Quota{Used: 0, Limit: 1}, request: 1, want: true},
		{name: "free multi request", tier: "free", quota: Quota{Used: 0, Limit: 1}, request: 2, want: false},
		{name: "free exhausted", tier: "free", quota: Quota{Used: 1, Limit: 1}, request: 1, want: false},
		{name: "unknown tier", tier: "legacy", quota: Quota{Limit: 10}, request: 1, want: false},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := QuotaAllows(tc.tier, tc.quota, tc.request); got != tc.want {
				t.Fatalf("QuotaAllows(%q, %+v, %d) = %v, want %v", tc.tier, tc.quota, tc.request, got, tc.want)
			}
		})
	}
}
