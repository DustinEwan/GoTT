package strategy

import "testing"

func TestConfigDecide(t *testing.T) {
	decide := Config.Decide

	cases := []struct {
		name     string
		config   Config
		attempts int
		tag      string
		want     bool
	}{
		{name: "negative attempts", config: Config{Limit: 3}, attempts: -1, tag: "build", want: false},
		{name: "non-positive limit", config: Config{Limit: 0}, attempts: 0, tag: "build", want: false},
		{name: "strict below limit", config: Config{Limit: 3, Strict: true}, attempts: 2, tag: "build", want: true},
		{name: "strict at limit", config: Config{Limit: 3, Strict: true}, attempts: 3, tag: "build", want: false},
		{name: "relaxed one over", config: Config{Limit: 3}, attempts: 4, tag: "build", want: true},
		{name: "relaxed two over", config: Config{Limit: 3}, attempts: 5, tag: "build", want: false},
		{name: "matching label in budget", config: Config{Limit: 3, Label: "deploy"}, attempts: 2, tag: "deploy", want: true},
		{name: "mismatched label in budget", config: Config{Limit: 3, Label: "deploy"}, attempts: 2, tag: "build", want: false},
		{name: "mismatched label over budget", config: Config{Limit: 3, Label: "deploy"}, attempts: 4, tag: "build", want: true},
		{name: "stop tag", config: Config{Limit: 3}, attempts: 1, tag: "stop", want: false},
		{name: "blocked label", config: Config{Limit: 3, Label: "blocked"}, attempts: 1, tag: "blocked", want: false},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if got := decide(tc.config, tc.attempts, tc.tag); got != tc.want {
				t.Fatalf("Config.Decide(%+v, %d, %q) = %v, want %v", tc.config, tc.attempts, tc.tag, got, tc.want)
			}
			if got := tc.config.Decide(tc.attempts, tc.tag); got != tc.want {
				t.Fatalf("Config{%+v}.Decide(%d, %q) = %v, want %v", tc.config, tc.attempts, tc.tag, got, tc.want)
			}
		})
	}
}
