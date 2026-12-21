package leanbridge

import (
	"bytes"
	"context"
	"fmt"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"strings"
	"unicode"
	"unicode/utf8"
)

// manifestGitRepository describes the object database needed for an
// authentication-only gitdir. The worktree's config, index, hooks, attributes,
// and excludes are deliberately not used by the fresh authentication gitdir.
type manifestGitRepository struct {
	gitDir    string
	commonDir string
	objectDir string
}

func manifestGitRepositoryForRoot(root string) (manifestGitRepository, error) {
	dotGit := filepath.Join(root, ".git")
	info, err := os.Lstat(dotGit)
	if err != nil {
		return manifestGitRepository{}, fmt.Errorf("inspect repository metadata: %w", err)
	}

	var gitDir string
	switch {
	case info.IsDir():
		gitDir = dotGit
	case info.Mode().IsRegular():
		data, err := readManifestRegularFile(dotGit)
		if err != nil {
			return manifestGitRepository{}, fmt.Errorf("read repository gitdir file: %w", err)
		}
		line := strings.TrimSpace(string(data))
		if !strings.HasPrefix(line, "gitdir:") {
			return manifestGitRepository{}, fmt.Errorf("repository gitdir file has invalid contents")
		}
		gitDir = strings.TrimSpace(strings.TrimPrefix(line, "gitdir:"))
		if gitDir == "" || strings.ContainsAny(gitDir, "\r\n") {
			return manifestGitRepository{}, fmt.Errorf("repository gitdir path is empty or multiline")
		}
		if !filepath.IsAbs(gitDir) {
			gitDir = filepath.Join(root, gitDir)
		}
	default:
		return manifestGitRepository{}, fmt.Errorf("repository .git entry is neither a directory nor a regular gitdir file")
	}

	gitDir, err = filepath.Abs(gitDir)
	if err != nil {
		return manifestGitRepository{}, err
	}
	if err := manifestRequireGitDirectory(gitDir); err != nil {
		return manifestGitRepository{}, err
	}

	commonDir := gitDir
	commonData, err := readManifestRegularFile(filepath.Join(gitDir, "commondir"))
	if err != nil && !os.IsNotExist(err) {
		return manifestGitRepository{}, fmt.Errorf("read repository commondir: %w", err)
	}
	if err == nil {
		common := strings.TrimSpace(string(commonData))
		if common == "" || strings.ContainsAny(common, "\r\n") {
			return manifestGitRepository{}, fmt.Errorf("repository commondir path is empty or multiline")
		}
		if !filepath.IsAbs(common) {
			common = filepath.Join(gitDir, common)
		}
		commonDir, err = filepath.Abs(common)
		if err != nil {
			return manifestGitRepository{}, err
		}
		if err := manifestRequireGitDirectory(commonDir); err != nil {
			return manifestGitRepository{}, err
		}
	}

	objectDir := filepath.Join(commonDir, "objects")
	if err := manifestValidateGitAlternatesPath(objectDir); err != nil {
		return manifestGitRepository{}, err
	}
	if err := manifestRequireGitDirectory(objectDir); err != nil {
		return manifestGitRepository{}, err
	}
	return manifestGitRepository{gitDir: gitDir, commonDir: commonDir, objectDir: objectDir}, nil
}

func manifestRequireGitDirectory(path string) error {
	info, err := os.Lstat(path)
	if err != nil {
		return fmt.Errorf("inspect Git directory %s: %w", path, err)
	}
	// Do not let a metadata symlink redirect object or configuration reads.
	if !info.IsDir() {
		return fmt.Errorf("Git metadata path %s is not a real directory", path)
	}
	return nil
}

// manifestVerifyIsolatedGitSource authenticates a worktree without reading its
// repository-local configuration or metadata. A fresh gitdir has a pinned HEAD
// and a fresh index, while its object database is an alternate to the pinned
// repository's objects. Thus fsmonitor, excludes, hooks, filters, autocrlf, and
// local includes cannot hide a source change or redirect the operation.
func manifestVerifyIsolatedGitSource(ctx context.Context, git, root, revision, expectedTree, tempParent string) (retErr error) {
	if !manifestProcessSupported || !manifestHandleExecutionSupported {
		return fmt.Errorf("isolated Git authentication requires Linux identity-bound handles")
	}
	canonicalTempParent, err := manifestCanonicalTempParent(tempParent)
	if err != nil {
		return err
	}
	canonicalRoot, err := canonicalManifestRepoRoot(root)
	if err != nil {
		return fmt.Errorf("resolve canonical microPi repository root: %w", err)
	}
	if err := manifestRequireTempParentOutsideSource(canonicalTempParent, canonicalRoot); err != nil {
		return err
	}
	root = canonicalRoot
	repo, err := manifestGitRepositoryForRoot(root)
	if err != nil {
		return err
	}
	if err := manifestValidateGitAlternatesPath(repo.objectDir); err != nil {
		return err
	}

	authDir, err := os.MkdirTemp(canonicalTempParent, "gott-manifest-git-auth-")
	if err != nil {
		return fmt.Errorf("create isolated Git authentication directory: %w", err)
	}
	defer func() {
		if err := os.RemoveAll(authDir); err != nil && retErr == nil {
			retErr = fmt.Errorf("clean up isolated Git authentication directory: %w", err)
		}
	}()
	if err := manifestInitializeGitAuthDir(authDir, repo.objectDir, revision); err != nil {
		return err
	}

	index := filepath.Join(authDir, "index")
	env := manifestGitAuthEnv(ctx, root, authDir, index, revision)
	if _, stderr, err := runManifestGitWithEnv(ctx, git, root, env, "read-tree", revision); err != nil {
		return fmt.Errorf("populate fresh pinned index: %w (stderr %s)", err, strings.TrimSpace(string(stderr)))
	}
	treeOut, treeErrOut, err := runManifestGitWithEnv(ctx, git, root, env, "rev-parse", "HEAD^{tree}")
	if err != nil {
		return fmt.Errorf("read fresh pinned tree: %w (stderr %s)", err, strings.TrimSpace(string(treeErrOut)))
	}
	if tree := strings.TrimSpace(string(treeOut)); tree != expectedTree || !validGitObjectID(tree) {
		return fmt.Errorf("fresh pinned tree %q does not match authenticated tree %q", tree, expectedTree)
	}

	statusOut, statusErrOut, err := runManifestGitWithEnv(ctx, git, root, env,
		"status", "--porcelain=v1", "--untracked-files=all", "--ignore-submodules=none")
	if err != nil {
		return fmt.Errorf("check isolated source/tree cleanliness: %w (stderr %s)", err, strings.TrimSpace(string(statusErrOut)))
	}
	if len(bytes.TrimSpace(statusOut)) != 0 {
		return fmt.Errorf("microPi checkout is not clean at pinned revision %s: %s (stderr %s)", revision, strings.TrimSpace(string(statusOut)), strings.TrimSpace(string(statusErrOut)))
	}

	// The pinned-attribute status above preserves Git's legitimate text/eol
	// normalization. A second, attribute-free diff finds any raw byte changes
	// that normalization could hide. Ignore/attribute metadata itself must be
	// byte-identical, and untracked metadata must not be able to introduce new
	// ignore rules.
	rawEnv := manifestGitAuthEnv(ctx, root, authDir, index, manifestEmptyTreeID)
	rawOut, rawErrOut, err := runManifestGitWithEnv(ctx, git, root, rawEnv,
		"diff", "--name-only", "-z", "--no-ext-diff", "--no-textconv", "--")
	if err != nil {
		return fmt.Errorf("check raw source bytes: %w (stderr %s)", err, strings.TrimSpace(string(rawErrOut)))
	}
	rawPaths, err := manifestGitNulPaths(rawOut)
	if err != nil {
		return fmt.Errorf("parse raw source diff: %w", err)
	}
	for _, name := range rawPaths {
		if manifestGitMetadataPath(name) {
			return fmt.Errorf("source Git metadata %s differs from the pinned tree", name)
		}
	}

	trackedOut, trackedErrOut, err := runManifestGitWithEnv(ctx, git, root, env, "ls-files", "-z")
	if err != nil {
		return fmt.Errorf("list pinned source paths: %w (stderr %s)", err, strings.TrimSpace(string(trackedErrOut)))
	}
	trackedPaths, err := manifestGitNulPaths(trackedOut)
	if err != nil {
		return fmt.Errorf("parse pinned source paths: %w", err)
	}
	tracked := make(map[string]struct{}, len(trackedPaths))
	for _, name := range trackedPaths {
		tracked[name] = struct{}{}
	}
	if err := manifestCheckUnexpectedGitMetadata(root, tracked); err != nil {
		return err
	}

	if len(rawPaths) != 0 {
		if err := manifestVerifyRawSourceAgainstPinnedCheckout(ctx, git, root, authDir, revision, rawPaths); err != nil {
			return err
		}
	}
	return nil
}

func manifestValidateGitAlternatesPath(value string) error {
	if value == "" {
		return fmt.Errorf("repository object path is empty")
	}
	if !utf8.ValidString(value) {
		return fmt.Errorf("repository object path is not valid UTF-8")
	}
	for _, r := range value {
		if unicode.IsControl(r) || r == '\u2028' || r == '\u2029' {
			return fmt.Errorf("repository object path contains a control character %U", r)
		}
	}
	return nil
}

func manifestInitializeGitAuthDir(authDir, objectDir, revision string) error {
	// Validate before MkdirAll or WriteFile: an alternates file is a single-line
	// Git input format, so no control character may reach its contents.
	if err := manifestValidateGitAlternatesPath(objectDir); err != nil {
		return err
	}
	for _, dir := range []string{
		filepath.Join(authDir, "objects", "info"),
		filepath.Join(authDir, "refs", "heads"),
		filepath.Join(authDir, "refs", "tags"),
	} {
		if err := os.MkdirAll(dir, 0o700); err != nil {
			return fmt.Errorf("create isolated Git authentication metadata: %w", err)
		}
	}
	files := map[string]string{
		"HEAD":   revision + "\n",
		"config": "[core]\n\trepositoryformatversion = 0\n\tbare = false\n\tfilemode = true\n",
		filepath.Join("objects", "info", "alternates"): objectDir + "\n",
	}
	for name, contents := range files {
		filename := filepath.Join(authDir, name)
		if err := os.WriteFile(filename, []byte(contents), 0o600); err != nil {
			return fmt.Errorf("initialize isolated Git authentication metadata: %w", err)
		}
	}
	return nil
}

func manifestGitAuthEnv(ctx context.Context, root, authDir, index, attrSource string) []string {
	return manifestGitEnvWithOverridesForContext(ctx,
		"GIT_DIR="+authDir,
		"GIT_WORK_TREE="+root,
		"GIT_INDEX_FILE="+index,
		"GIT_ATTR_SOURCE="+attrSource,
	)
}

func manifestGitNulPaths(data []byte) ([]string, error) {
	if len(data) == 0 {
		return nil, nil
	}
	if data[len(data)-1] != 0 {
		return nil, fmt.Errorf("Git path output is not NUL terminated")
	}
	parts := bytes.Split(data[:len(data)-1], []byte{0})
	paths := make([]string, 0, len(parts))
	for _, part := range parts {
		if len(part) == 0 {
			return nil, fmt.Errorf("Git returned an empty path")
		}
		name := string(part)
		if path.IsAbs(name) || name == ".." || strings.HasPrefix(name, "../") || strings.Contains(name, "/../") || strings.HasSuffix(name, "/..") {
			return nil, fmt.Errorf("Git returned unsafe path %q", name)
		}
		paths = append(paths, name)
	}
	return paths, nil
}

func manifestGitMetadataPath(name string) bool {
	switch path.Base(name) {
	case ".gitignore", ".gitattributes", ".gitmodules":
		return true
	default:
		return false
	}
}

func manifestCheckUnexpectedGitMetadata(root string, tracked map[string]struct{}) error {
	return filepath.WalkDir(root, func(filename string, entry fs.DirEntry, walkErr error) error {
		if walkErr != nil {
			return walkErr
		}
		rel, err := filepath.Rel(root, filename)
		if err != nil {
			return err
		}
		rel = filepath.ToSlash(rel)
		if rel == ".git" {
			if entry.IsDir() {
				return filepath.SkipDir
			}
			return nil
		}
		if entry.IsDir() || !manifestGitMetadataPath(rel) {
			return nil
		}
		if _, ok := tracked[rel]; !ok {
			return fmt.Errorf("untracked Git metadata %s could introduce ignore or attribute rules", rel)
		}
		return nil
	})
}

// manifestVerifyRawSourceAgainstPinnedCheckout materializes only the files
// reported by the attribute-free diff into a disposable worktree. Checkout uses
// the pinned attributes but the fresh, config-isolated gitdir, so legitimate
// text/eol normalization is accepted while any other raw difference fails.
func manifestVerifyRawSourceAgainstPinnedCheckout(ctx context.Context, git, root, authDir, revision string, paths []string) error {
	refDir := filepath.Join(authDir, "reference-worktree")
	refIndex := filepath.Join(authDir, "reference-index")
	if err := os.MkdirAll(refDir, 0o700); err != nil {
		return fmt.Errorf("create pinned reference worktree: %w", err)
	}
	refEnv := manifestGitEnvWithOverridesForContext(ctx,
		"GIT_DIR="+authDir,
		"GIT_WORK_TREE="+refDir,
		"GIT_INDEX_FILE="+refIndex,
		"GIT_ATTR_SOURCE="+revision,
	)
	if _, stderr, err := runManifestGitWithEnv(ctx, git, refDir, refEnv, "read-tree", revision); err != nil {
		return fmt.Errorf("populate pinned reference index: %w (stderr %s)", err, strings.TrimSpace(string(stderr)))
	}
	args := append([]string{"checkout-index", "--force", "--"}, paths...)
	if _, stderr, err := runManifestGitWithEnv(ctx, git, refDir, refEnv, args...); err != nil {
		return fmt.Errorf("materialize pinned reference files: %w (stderr %s)", err, strings.TrimSpace(string(stderr)))
	}
	for _, name := range paths {
		original := filepath.Join(root, filepath.FromSlash(name))
		reference := filepath.Join(refDir, filepath.FromSlash(name))
		if err := manifestCompareSourceReference(original, reference); err != nil {
			return fmt.Errorf("source file %s differs from its pinned checkout: %w", name, err)
		}
	}
	return nil
}

func manifestCompareSourceReference(original, reference string) error {
	originalInfo, err := os.Lstat(original)
	if err != nil {
		return err
	}
	referenceInfo, err := os.Lstat(reference)
	if err != nil {
		return err
	}
	if originalInfo.Mode()&os.ModeType != referenceInfo.Mode()&os.ModeType {
		return fmt.Errorf("file type differs")
	}
	if originalInfo.Mode()&os.ModeSymlink != 0 {
		originalTarget, err := os.Readlink(original)
		if err != nil {
			return err
		}
		referenceTarget, err := os.Readlink(reference)
		if err != nil {
			return err
		}
		if originalTarget != referenceTarget {
			return fmt.Errorf("symlink target differs")
		}
		return nil
	}
	if !originalInfo.Mode().IsRegular() || !referenceInfo.Mode().IsRegular() {
		return fmt.Errorf("non-regular source entry is unsupported")
	}
	originalData, err := readManifestRegularFile(original)
	if err != nil {
		return err
	}
	referenceData, err := readManifestRegularFile(reference)
	if err != nil {
		return err
	}
	if !bytes.Equal(originalData, referenceData) {
		return fmt.Errorf("file bytes differ")
	}
	if originalInfo.Mode()&0o111 != referenceInfo.Mode()&0o111 {
		return fmt.Errorf("executable mode differs")
	}
	return nil
}
