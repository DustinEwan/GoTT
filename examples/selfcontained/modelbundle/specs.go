package modelbundle

import _ "embed"

const (
	// modelbundleBaseSpecSHA256 pins the exact embedded bytes of gottspec/model/Base.lean.
	modelbundleBaseSpecSHA256 = "d74f0939ef5594aa619c3f1b5591c393b4e15b7f27111db1940b8b3a38993205"
	// modelbundlePolicySpecSHA256 pins the exact embedded bytes of gottspec/model/Policy.lean.
	modelbundlePolicySpecSHA256 = "0f1e7584a448c1f4e8a167ccf42a04b6627c6f5a3b0b0f64f0413e870c200829"
	// modelbundlePropertiesSpecSHA256 pins the exact embedded bytes of gottspec/model/Properties.lean.
	modelbundlePropertiesSpecSHA256 = "96fefcbe4bc6f171d989e71c18f6bd207c63e58a7ab064b55252b45a2b985118"
	// modelbundleAppSpecSHA256 pins the exact embedded bytes of gottspec/GoTTAppSpec.lean.
	modelbundleAppSpecSHA256 = "cb46b59895256ea4b88c4d0f83eba02dd3931e39e586c1395c8e8b9b5f08cbdc"
	// modelbundleAppSpecProofSHA256 pins the exact embedded bytes of gottspec/GoTTAppSpecProof.lean.
	modelbundleAppSpecProofSHA256 = "6d977058e26afb1424e7d5bb81702cf9b3adb8aa914ba6a32c5a5279be968423"
)

// modelbundleBaseSpec is the authoritative embedded Lean source for module model.Base.
//
//go:embed gottspec/model/Base.lean
var modelbundleBaseSpec []byte

// modelbundlePolicySpec is the authoritative embedded Lean source for module model.Policy.
//
//go:embed gottspec/model/Policy.lean
var modelbundlePolicySpec []byte

// modelbundlePropertiesSpec is the authoritative embedded Lean source for module model.Properties.
//
//go:embed gottspec/model/Properties.lean
var modelbundlePropertiesSpec []byte

// modelbundleAppSpec is the authoritative embedded Lean source for module GoTTAppSpec.
//
//go:embed gottspec/GoTTAppSpec.lean
var modelbundleAppSpec []byte

// modelbundleAppSpecProof is the authoritative embedded Lean source for module GoTTAppSpecProof.
//
//go:embed gottspec/GoTTAppSpecProof.lean
var modelbundleAppSpecProof []byte
