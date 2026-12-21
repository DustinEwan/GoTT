package leanbridge

import (
	"context"
	"fmt"
	"os"
	"path"
	"path/filepath"
	"strings"
)

// manifestPinnedSourceIdentity reads repository metadata without asking Git to
// parse the resolver's .git/config. The fresh authentication gitdir supplies
// HEAD and an object alternate, so root, worktree, revision, and tree queries
// cannot be influenced by resolver-local configuration.
func manifestPinnedSourceIdentity(ctx context.Context, git, root, tempParent string) (revision, tree string, retErr error) {
	canonicalTempParent, err := manifestCanonicalTempParent(tempParent)
	if err != nil {
		return "", "", err
	}
	canonicalRoot, err := canonicalManifestRepoRoot(root)
	if err != nil {
		return "", "", err
	}
	if err := manifestRequireTempParentOutsideSource(canonicalTempParent, canonicalRoot); err != nil {
		return "", "", err
	}
	repo, err := manifestGitRepositoryForRoot(canonicalRoot)
	if err != nil {
		return "", "", err
	}
	revision, err = manifestReadPinnedGitRevision(repo)
	if err != nil {
		return "", "", err
	}
	authDir, err := os.MkdirTemp(canonicalTempParent, "gott-manifest-git-auth-")
	if err != nil {
		return "", "", fmt.Errorf("create isolated Git identity directory: %w", err)
	}
	defer func() {
		if err := os.RemoveAll(authDir); err != nil && retErr == nil {
			retErr = fmt.Errorf("clean up isolated Git identity directory: %w", err)
		}
	}()
	if err := manifestInitializeGitAuthDir(authDir, repo.objectDir, revision); err != nil {
		return "", "", err
	}
	index := filepath.Join(authDir, "index")
	env := manifestGitAuthEnv(ctx, canonicalRoot, authDir, index, revision)
	topOut, topErrOut, err := runManifestGitWithEnv(ctx, git, canonicalRoot, env, "rev-parse", "--show-toplevel")
	if err != nil {
		return "", "", fmt.Errorf("read isolated microPi repository root: %w (stderr %s)", err, strings.TrimSpace(string(topErrOut)))
	}
	reportedRoot, err := canonicalManifestReportedRoot(canonicalRoot, topOut)
	if err != nil {
		return "", "", fmt.Errorf("validate isolated microPi repository root: %w", err)
	}
	if reportedRoot != canonicalRoot {
		return "", "", fmt.Errorf("microPi repository root %q does not match canonical checkout root %q", reportedRoot, canonicalRoot)
	}
	insideOut, insideErrOut, err := runManifestGitWithEnv(ctx, git, canonicalRoot, env, "rev-parse", "--is-inside-work-tree")
	if err != nil {
		return "", "", fmt.Errorf("check isolated microPi worktree: %w (stderr %s)", err, strings.TrimSpace(string(insideErrOut)))
	}
	if strings.TrimSpace(string(insideOut)) != "true" {
		return "", "", fmt.Errorf("microPi checkout is not a non-bare worktree (stderr %s)", strings.TrimSpace(string(insideErrOut)))
	}
	headOut, headErrOut, err := runManifestGitWithEnv(ctx, git, canonicalRoot, env, "rev-parse", "HEAD")
	if err != nil {
		return "", "", fmt.Errorf("read isolated microPi HEAD: %w (stderr %s)", err, strings.TrimSpace(string(headErrOut)))
	}
	revision = strings.TrimSpace(string(headOut))
	if revision != PinnedMicroPiRevision {
		return "", "", fmt.Errorf("microPi HEAD %q is not the pinned full revision %q (stderr %s)", revision, PinnedMicroPiRevision, strings.TrimSpace(string(headErrOut)))
	}
	treeOut, treeErrOut, err := runManifestGitWithEnv(ctx, git, canonicalRoot, env, "rev-parse", "HEAD^{tree}")
	if err != nil {
		return "", "", fmt.Errorf("read isolated microPi tree identity: %w (stderr %s)", err, strings.TrimSpace(string(treeErrOut)))
	}
	tree = strings.TrimSpace(string(treeOut))
	if !validGitObjectID(tree) {
		return "", "", fmt.Errorf("Git returned invalid tree identity %q (stderr %s)", tree, strings.TrimSpace(string(treeErrOut)))
	}
	return revision, tree, nil
}

func manifestReadPinnedGitRevision(repo manifestGitRepository) (string, error) {
	data, err := readManifestRegularFile(filepath.Join(repo.gitDir, "HEAD"))
	if err != nil {
		return "", fmt.Errorf("read repository HEAD: %w", err)
	}
	text := strings.TrimSpace(string(data))
	if text == "" || strings.ContainsAny(text, "\r\n") {
		return "", fmt.Errorf("repository HEAD is empty or multiline")
	}
	if validGitObjectID(text) {
		return text, nil
	}
	if !strings.HasPrefix(text, "ref: ") {
		return "", fmt.Errorf("repository HEAD has invalid contents")
	}
	return manifestResolveGitRef(repo, strings.TrimPrefix(text, "ref: "), make(map[string]bool), 0)
}

func manifestResolveGitRef(repo manifestGitRepository, ref string, seen map[string]bool, depth int) (string, error) {
	if depth > 16 || seen[ref] {
		return "", fmt.Errorf("repository HEAD symbolic-ref cycle or excessive depth")
	}
	if err := manifestValidateGitRef(ref); err != nil {
		return "", err
	}
	seen[ref] = true
	for _, base := range []string{repo.gitDir, repo.commonDir} {
		filename, err := manifestGitRefFilename(base, ref)
		if err != nil {
			return "", err
		}
		data, err := readManifestRegularFile(filename)
		if err == nil {
			text := strings.TrimSpace(string(data))
			if strings.HasPrefix(text, "ref: ") {
				return manifestResolveGitRef(repo, strings.TrimPrefix(text, "ref: "), seen, depth+1)
			}
			if !validGitObjectID(text) || strings.ContainsAny(text, "\r\n") {
				return "", fmt.Errorf("repository ref %s has invalid contents", ref)
			}
			return text, nil
		}
		if !os.IsNotExist(err) {
			return "", fmt.Errorf("read repository ref %s: %w", ref, err)
		}
	}
	for _, base := range []string{repo.gitDir, repo.commonDir} {
		data, err := readManifestRegularFile(filepath.Join(base, "packed-refs"))
		if os.IsNotExist(err) {
			continue
		}
		if err != nil {
			return "", fmt.Errorf("read packed refs: %w", err)
		}
		for _, line := range strings.Split(string(data), "\n") {
			if line == "" || strings.HasPrefix(line, "#") || strings.HasPrefix(line, "^") {
				continue
			}
			fields := strings.Fields(line)
			if len(fields) != 2 || !validGitObjectID(fields[0]) {
				return "", fmt.Errorf("packed refs contain an invalid entry")
			}
			if fields[1] == ref {
				return fields[0], nil
			}
		}
	}
	return "", fmt.Errorf("repository HEAD ref %s cannot be resolved", ref)
}

func manifestValidateGitRef(ref string) error {
	if !strings.HasPrefix(ref, "refs/") || strings.HasPrefix(ref, "/") || strings.Contains(ref, "\\") || strings.ContainsAny(ref, "\r\n\x00") || path.Clean(ref) != ref {
		return fmt.Errorf("repository HEAD contains an unsafe symbolic ref %q", ref)
	}
	for _, component := range strings.Split(ref, "/") {
		if component == "" || component == "." || component == ".." {
			return fmt.Errorf("repository HEAD contains an unsafe symbolic ref %q", ref)
		}
	}
	return nil
}

func manifestGitRefFilename(base, ref string) (string, error) {
	if err := manifestValidateGitRef(ref); err != nil {
		return "", err
	}
	filename := filepath.Join(base, filepath.FromSlash(ref))
	rel, err := filepath.Rel(base, filename)
	if err != nil || rel == ".." || strings.HasPrefix(rel, ".."+string(os.PathSeparator)) {
		return "", fmt.Errorf("repository ref %s escapes Git metadata", ref)
	}
	return filename, nil
}
