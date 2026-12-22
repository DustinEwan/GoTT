package rollout

import _ "embed"

const (
	// rolloutModelSpecSHA256 pins the exact embedded bytes of gottspec/model/RolloutModel.lean.
	rolloutModelSpecSHA256 = "58e9bbc3c120dc961783f4c98b8b17b322e7fc7714d8612a5c3443b797cc9172"
	// rolloutAppSpecSHA256 pins the exact embedded bytes of gottspec/GoTTAppSpec.lean.
	rolloutAppSpecSHA256 = "2c776579e71fdd79aaa46407da0c999920ed6c028d32ffef65713e3a00b54860"
	// rolloutAppSpecProofSHA256 pins the exact embedded bytes of gottspec/GoTTAppSpecProof.lean.
	rolloutAppSpecProofSHA256 = "d1afb05bb7cd3df8c67f0adeaad3247772b494aa78fd1a9cf8cea9419a084f63"
)

// rolloutModelSpec is the authoritative embedded Lean source for module model.RolloutModel.
//
//go:embed gottspec/model/RolloutModel.lean
var rolloutModelSpec []byte

// rolloutAppSpec is the authoritative embedded Lean source for module GoTTAppSpec.
//
//go:embed gottspec/GoTTAppSpec.lean
var rolloutAppSpec []byte

// rolloutAppSpecProof is the authoritative embedded Lean source for module GoTTAppSpecProof.
//
//go:embed gottspec/GoTTAppSpecProof.lean
var rolloutAppSpecProof []byte
