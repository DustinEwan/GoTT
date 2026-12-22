package leanbridge

import (
	"bytes"
	"crypto/sha256"
	"errors"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/DustinEwan/GoTT/examples/selfcontained/backoff"
)

func u3BackoffSpecBinding(t *testing.T) SpecBinding {
	t.Helper()
	spec, err := os.ReadFile(filepath.Join("..", "..", "examples", "selfcontained", "backoff", "gottspec", "backoff.lean"))
	if err != nil {
		t.Fatalf("read Backoff spec: %v", err)
	}
	return SpecBinding{
		ID: backoff.BackoffReadySpecID, SpecFile: string(spec), SpecSHA256: restartCapHashHex(sha256.Sum256(spec)),
	}
}

func u3BindBackoff(t *testing.T) *appEntrypointBinding {
	t.Helper()
	bound, err := bindAppEntrypoint(backoff.BackoffReady, u3BackoffSpecBinding(t))
	if err != nil {
		t.Fatalf("bindAppEntrypoint: %v", err)
	}
	return bound
}

func u3NewAppManifestSession(t *testing.T, bound *appEntrypointBinding, operations appEntrypointManifestOperations) *appEntrypointManifestSession {
	t.Helper()
	parent := t.TempDir()
	if err := os.Chmod(parent, 0o700); err != nil {
		t.Fatal(err)
	}
	session, err := newAppEntrypointManifestSessionWithOperations(bound, parent, operations)
	if err != nil {
		t.Fatalf("newAppEntrypointManifestSession: %v", err)
	}
	t.Cleanup(func() { _ = session.Close() })
	return session
}

func TestAppEntrypointManifestDeterministicAndCleanup(t *testing.T) {
	operations := appEntrypointManifestOperationsForProduction()
	first := u3NewAppManifestSession(t, u3BindBackoff(t), operations)
	second := u3NewAppManifestSession(t, u3BindBackoff(t), operations)
	firstBytes, err := first.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	secondBytes, err := second.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(firstBytes, secondBytes) {
		t.Fatal("identical authenticated bindings produced different manifest bytes")
	}
	if bytes.Contains(firstBytes, []byte(first.dir)) || bytes.Contains(firstBytes, []byte(second.dir)) {
		t.Fatal("manifest contains an ephemeral absolute directory")
	}
	firstManifest, err := first.Manifest()
	if err != nil {
		t.Fatal(err)
	}
	secondManifest, err := second.Manifest()
	if err != nil {
		t.Fatal(err)
	}
	if !reflect.DeepEqual(firstManifest, secondManifest) {
		t.Fatal("identical authenticated bindings produced different manifests")
	}
	firstEvidence, err := first.Authenticate(u3BindBackoff(t))
	if err != nil {
		t.Fatalf("Authenticate(first): %v", err)
	}
	secondEvidence, err := second.Authenticate(u3BindBackoff(t))
	if err != nil {
		t.Fatalf("Authenticate(second): %v", err)
	}
	if !reflect.DeepEqual(firstEvidence, secondEvidence) {
		t.Fatal("authenticated evidence is not deterministic")
	}
	firstEvidence.Spec[0] ^= 0xff
	if bytes.Equal(firstEvidence.Spec, secondEvidence.Spec) {
		t.Fatal("Authenticate returned aliased evidence bytes")
	}
	firstDir, secondDir := first.dir, second.dir
	if err := first.Close(); err != nil {
		t.Fatal(err)
	}
	if err := second.Close(); err != nil {
		t.Fatal(err)
	}
	for _, dir := range []string{firstDir, secondDir} {
		if _, err := os.Stat(dir); !os.IsNotExist(err) {
			t.Fatalf("private directory %q still exists after Close: %v", dir, err)
		}
	}
	if _, err := first.Bytes(); err == nil {
		t.Fatal("closed session returned manifest bytes")
	}
	if err := first.Close(); err != nil {
		t.Fatalf("idempotent Close returned %v", err)
	}
}

func TestAppEntrypointManifestRejectsStaleBindingEvidence(t *testing.T) {
	tests := []struct {
		name   string
		mutate func(*appEntrypointBinding)
	}{
		{name: "spec hash", mutate: func(binding *appEntrypointBinding) {
			binding.Spec.SpecSHA256 = strings.Repeat("0", 64)
		}},
		{name: "cached spec bytes", mutate: func(binding *appEntrypointBinding) {
			binding.SpecBytes[0] ^= 0xff
		}},
		{name: "domain hash", mutate: func(binding *appEntrypointBinding) {
			binding.DomainSHA256[0] ^= 0xff
		}},
		{name: "source hash", mutate: func(binding *appEntrypointBinding) {
			binding.Resolved.IR.Source.SHA256[0] ^= 0xff
		}},
		{name: "declaration", mutate: func(binding *appEntrypointBinding) {
			binding.ImplementationDeclaration = "GoTT.Backoff.Wrong"
		}},
	}
	for _, test := range tests {
		t.Run(test.name, func(t *testing.T) {
			bound := u3BindBackoff(t)
			test.mutate(bound)
			parent := t.TempDir()
			session, err := newAppEntrypointManifestSessionWithOperations(bound, parent, appEntrypointManifestOperationsForProduction())
			if err == nil || session != nil {
				t.Fatalf("stale binding accepted: session=%v err=%v", session, err)
			}
		})
	}
}

func TestAppEntrypointManifestRejectsMalformedArtifacts(t *testing.T) {
	valid := u3NewAppManifestSession(t, u3BindBackoff(t), appEntrypointManifestOperationsForProduction())
	validBytes, err := valid.Bytes()
	if err != nil {
		t.Fatal(err)
	}
	withoutNewline := bytes.TrimSuffix(validBytes, []byte("\n"))
	unknownField := append(append([]byte(nil), withoutNewline[:len(withoutNewline)-1]...), []byte(`,"unknown":true}`)...)
	trailing := append(append([]byte(nil), validBytes...), []byte("{}")...)
	for _, test := range []struct {
		name string
		data []byte
	}{
		{name: "empty", data: nil},
		{name: "invalid UTF-8", data: []byte{0xff}},
		{name: "unknown field", data: unknownField},
		{name: "trailing JSON", data: trailing},
	} {
		t.Run(test.name, func(t *testing.T) {
			if _, err := decodeAppEntrypointManifestStrict(test.data); err == nil {
				t.Fatal("malformed manifest was accepted")
			}
		})
	}

	for _, test := range []struct {
		name string
		file string
		data []byte
	}{
		{name: "implementation", file: appEntrypointImplementationFilename, data: []byte("def broken\n")},
		{name: "manifest", file: appEntrypointManifestFilename, data: []byte("not JSON\n")},
	} {
		t.Run(test.name, func(t *testing.T) {
			bound := u3BindBackoff(t)
			session := u3NewAppManifestSession(t, bound, appEntrypointManifestOperationsForProduction())
			if err := os.WriteFile(filepath.Join(session.dir, test.file), test.data, 0o600); err != nil {
				t.Fatal(err)
			}
			if _, err := session.Authenticate(bound); err == nil {
				t.Fatal("Authenticate accepted a tampered artifact")
			}
		})
	}
}

func TestAppEntrypointManifestGenerationFailureCleansPrivateDirectory(t *testing.T) {
	operations := appEntrypointManifestOperationsForProduction()
	writes := 0
	operations.writeFile = func(path string, data []byte, mode os.FileMode) error {
		writes++
		if writes == 2 {
			return errors.New("injected artifact write failure")
		}
		return writeAppEntrypointArtifact(path, data, mode)
	}
	var removed string
	operations.removeAll = func(path string) error {
		removed = path
		return os.RemoveAll(path)
	}
	parent := t.TempDir()
	session, err := newAppEntrypointManifestSessionWithOperations(u3BindBackoff(t), parent, operations)
	if err == nil || session != nil {
		t.Fatalf("injected write failure succeeded: session=%v err=%v", session, err)
	}
	if removed == "" {
		t.Fatal("generation failure did not attempt private-directory cleanup")
	}
	if _, err := os.Stat(removed); !os.IsNotExist(err) {
		t.Fatalf("private directory remains after cleanup: %v", err)
	}
}

func TestAppEntrypointManifestSessionCloseFailureIsReported(t *testing.T) {
	operations := appEntrypointManifestOperationsForProduction()
	operations.removeAll = func(string) error { return errors.New("injected cleanup failure") }
	session := u3NewAppManifestSession(t, u3BindBackoff(t), operations)
	dir := session.dir
	if err := session.Close(); err == nil {
		t.Fatal("Close discarded injected cleanup failure")
	}
	if err := session.Close(); err == nil {
		t.Fatal("idempotent Close discarded cleanup failure")
	}
	if err := os.RemoveAll(dir); err != nil {
		t.Fatal(err)
	}
}
