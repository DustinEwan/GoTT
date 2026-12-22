package backoff

import _ "embed"

const (
	// BackoffReadySpecID identifies the sole GoTT-owned specification for
	// BackoffReady. It is distinct from the RestartCapReached specification.
	BackoffReadySpecID = "GOTT-BACKOFF-READY-001"

	// backoffReadySpecSHA256 pins the exact embedded specification bytes.
	backoffReadySpecSHA256 = "32549012955663702da8302068df1cc40e025d80f461d1e79c4b7a5fcc946907"
)

// backoffReadySpec is the authoritative app-owned Lean specification and
// proof. The implementation definition is supplied by the verified ephemeral
// manifest, not by this file.
//
//go:embed gottspec/backoff.lean
var backoffReadySpec []byte
