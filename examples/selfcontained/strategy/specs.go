package strategy

import _ "embed"

const (
	// strategyModelSpecSHA256 pins the exact embedded bytes of gottspec/model/StrategyModel.lean.
	strategyModelSpecSHA256 = "495f9bffa6051e31c8144a1f6894f78f4be2c5860c3bc987708292b2e2f69d62"
	// strategyAppSpecSHA256 pins the exact embedded bytes of gottspec/GoTTAppSpec.lean.
	strategyAppSpecSHA256 = "70125c0ffb3c29283f9062fdb1cb5193270d5dc2d9ece084faa166047087c4fb"
	// strategyAppSpecProofSHA256 pins the exact embedded bytes of gottspec/GoTTAppSpecProof.lean.
	strategyAppSpecProofSHA256 = "d307bc8775f09061e856d51a21928450425240c80360b1d339f798e47af310e1"
)

// strategyModelSpec is the authoritative embedded Lean source for module StrategyModel.
//
//go:embed gottspec/model/StrategyModel.lean
var strategyModelSpec []byte

// strategyAppSpec is the authoritative embedded Lean source for module GoTTAppSpec.
//
//go:embed gottspec/GoTTAppSpec.lean
var strategyAppSpec []byte

// strategyAppSpecProof is the authoritative embedded Lean source for module GoTTAppSpecProof.
//
//go:embed gottspec/GoTTAppSpecProof.lean
var strategyAppSpecProof []byte
