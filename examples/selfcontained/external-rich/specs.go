package externalrich

import _ "embed"

const (
	// externalRichBaseSpecSHA256 pins the exact embedded bytes of gottspec/model/Base.lean.
	externalRichBaseSpecSHA256 = "095bbea586f9952ea7a47ddd175624494533d4c328938f808f5173af5ce3f29e"
	// externalRichQuotaSpecSHA256 pins the exact embedded bytes of gottspec/model/Quota.lean.
	externalRichQuotaSpecSHA256 = "98729c0d8406da85ab7f7764ed8006ae5321f13de46413310c90ef3bcbffe43c"
	// externalRichPropertiesSpecSHA256 pins the exact embedded bytes of gottspec/model/Properties.lean.
	externalRichPropertiesSpecSHA256 = "11da03414a81df66c0a4e05f96584c8a04da0266c040f6e95e3f5f2067c31575"
	// externalRichAppSpecSHA256 pins the exact embedded bytes of gottspec/GoTTAppSpec.lean.
	externalRichAppSpecSHA256 = "a325b287a5326aed5cabde359efa05ec729730956ae490a58862373d6bbf7405"
	// externalRichAppSpecProofSHA256 pins the exact embedded bytes of gottspec/GoTTAppSpecProof.lean.
	externalRichAppSpecProofSHA256 = "3d84f8dbaede3178c68846446f10ecf1d77a51e28b36bf383fea033652002c72"
)

// externalRichBaseSpec is the authoritative embedded Lean source for module model.Base.
//
//go:embed gottspec/model/Base.lean
var externalRichBaseSpec []byte

// externalRichQuotaSpec is the authoritative embedded Lean source for module model.Quota.
//
//go:embed gottspec/model/Quota.lean
var externalRichQuotaSpec []byte

// externalRichPropertiesSpec is the authoritative embedded Lean source for module model.Properties.
//
//go:embed gottspec/model/Properties.lean
var externalRichPropertiesSpec []byte

// externalRichAppSpec is the authoritative embedded Lean source for module GoTTAppSpec.
//
//go:embed gottspec/GoTTAppSpec.lean
var externalRichAppSpec []byte

// externalRichAppSpecProof is the authoritative embedded Lean source for module GoTTAppSpecProof.
//
//go:embed gottspec/GoTTAppSpecProof.lean
var externalRichAppSpecProof []byte
