package dependencies

import _ "embed"

const (
	// dependenciesModelSpecSHA256 pins the exact embedded bytes of gottspec/model/DependenciesModel.lean.
	dependenciesModelSpecSHA256 = "8075b4c2fe6fe8257b6c117f49efd2e035fd6c00d14b16f7f8c5df6251ab6781"
	// dependenciesAppSpecSHA256 pins the exact embedded bytes of gottspec/GoTTAppSpec.lean.
	dependenciesAppSpecSHA256 = "e09cfd877209c6c06a6fa5d8d724a06d72a6e048f2361a73c3ab79cf0a2fe74d"
	// dependenciesAppSpecProofSHA256 pins the exact embedded bytes of gottspec/GoTTAppSpecProof.lean.
	dependenciesAppSpecProofSHA256 = "e70bd057a270d2d915afaf190153ea3c55652c059705e511974cca8e65299e8e"
)

// dependenciesModelSpec is the authoritative embedded Lean source for module model.DependenciesModel.
//
//go:embed gottspec/model/DependenciesModel.lean
var dependenciesModelSpec []byte

// dependenciesAppSpec is the authoritative embedded Lean source for module GoTTAppSpec.
//
//go:embed gottspec/GoTTAppSpec.lean
var dependenciesAppSpec []byte

// dependenciesAppSpecProof is the authoritative embedded Lean source for module GoTTAppSpecProof.
//
//go:embed gottspec/GoTTAppSpecProof.lean
var dependenciesAppSpecProof []byte
