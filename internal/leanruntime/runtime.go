// Package leanruntime owns GoTT's pinned, pure Lean runtime module.
//
// The Lean source is embedded as exact bytes so every workspace and audit uses
// the same deterministic runtime. Callers retrieve a fresh copy with Source
// and pin it by SourceSHA256. The module defines namespace GoTT.Runtime and
// imports no modules.
package leanruntime

import (
	"crypto/sha256"
	_ "embed"
	"encoding/hex"
)

const (
	// ModuleName is the Lean module name of the embedded runtime library.
	ModuleName = "GoTTRuntime"
	// FileName is the source file name of the embedded runtime module.
	FileName = "GoTTRuntime.lean"
	// Namespace is the root Lean namespace of the runtime declarations.
	Namespace = "GoTT.Runtime"
	// PinnedLeanToolchain is the Lean toolchain required to compile and audit
	// the runtime module.
	PinnedLeanToolchain = "leanprover/lean4:v4.37.0"
)

//go:embed GoTTRuntime.lean
var embeddedSource []byte

var (
	sourceDigest = sha256.Sum256(embeddedSource)
	sourceSHA256 = hex.EncodeToString(sourceDigest[:])
)

// Source returns a fresh copy of the exact embedded GoTTRuntime.lean bytes.
func Source() []byte {
	return append([]byte(nil), embeddedSource...)
}

// SourceString returns the exact embedded GoTTRuntime.lean source text.
func SourceString() string {
	return string(embeddedSource)
}

// SourceSHA256 returns the lowercase hexadecimal SHA-256 digest of Source.
func SourceSHA256() string {
	return sourceSHA256
}

// SourceSHA256Bytes returns the raw SHA-256 digest of Source.
func SourceSHA256Bytes() [sha256.Size]byte {
	return sourceDigest
}

// SourceAndSHA256 returns a fresh source copy together with its hexadecimal
// SHA-256 digest.
func SourceAndSHA256() ([]byte, string) {
	return Source(), sourceSHA256
}
