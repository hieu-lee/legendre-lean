#!/usr/bin/env bash
# Load the Legendre build outputs that the CI proof gate published for master
# into the machine-wide Lake artifact cache of scripts/lake.sh. Local builds
# then restore every module CI already built and checked, including the RH
# layer, instead of compiling it again. RH-layer hits also need the pinned
# RH dependencies built as in CI: worktrees share the main checkout's, and a
# fresh clone takes CI's rh-deps artifact (see README.md).
# scripts/worktree-init.sh runs this;
# run it again after a merge to master. It downloads nothing when the build
# of the newest published commit is already loaded.
#
# Lake trusts the .olean files it restores without rechecking their proofs,
# so only builds of master in this repository (never a fork) at a commit in
# origin/master's history, with this checkout's toolchain and manifest, are
# accepted. The trust boundary stays write access to this repository.
#
# Usage: scripts/fetch-ci-cache.sh
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
cache="${LAKE_CACHE_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/legendre-lean/lake-cache}"
repo="$(gh repo view --json nameWithOwner --jq .nameWithOwner)"
git fetch -q origin master
toolchain="$(git hash-object lean-toolchain)"
manifest="$(git hash-object lake-manifest.json)"
# One load at a time, so concurrent runs never see each other's half-copied
# artifacts.
mkdir -p "$cache"
exec 5>"$cache.fetch.lock"
flock 5
# Newest first.
candidates="$(gh api "repos/$repo/actions/artifacts?name=legendre-cache&per_page=30" --jq '
  .artifacts[]
  | select((.expired | not) and .workflow_run.head_branch == "master"
      and .workflow_run.head_repository_id == .workflow_run.repository_id)
  | "\(.workflow_run.id) \(.workflow_run.head_sha)"')"
while read -r run sha; do
  [ -n "$sha" ] && git merge-base --is-ancestor "$sha" origin/master 2>/dev/null || continue
  [ "$(git rev-parse "$sha:lean-toolchain")" = "$toolchain" ] || continue
  [ "$(git rev-parse "$sha:lake-manifest.json")" = "$manifest" ] || continue
  # Keyed by commit: a scheduled run republishes the same build.
  if [ "$(cat "$cache/ci-loaded" 2>/dev/null || true)" = "$sha" ]; then
    printf '%s\n' "fetch-ci-cache.sh: the CI build of master at ${sha:0:7} is already loaded."
    exit 0
  fi
  dir="$(mktemp -d "$cache/../ci-download.XXXXXX")"
  trap 'rm -rf "$dir"' EXIT
  printf '%s\n' "fetch-ci-cache.sh: loading the CI build of master at ${sha:0:7} (run $run)"
  gh run download "$run" --repo "$repo" --name legendre-cache --dir "$dir"
  # Link the archives in first: a link appears whole or not at all, while
  # unstage copies in place and later skips any file, even a truncated one
  # left by an interrupted run. Unstaging then only adds the mappings. It
  # never overwrites a file, so it needs no build lock.
  mkdir -p "$cache/artifacts"
  for f in "$dir"/*.ltar; do
    # Read-only like Lake's own cache entries, which builds hard link to.
    [ -e "$f" ] && chmod a-w "$f" && { ln "$f" "$cache/artifacts/" 2>/dev/null || true; }
  done
  LEGENDRE_LAKE_LOCKED=1 scripts/lake.sh cache unstage "$dir"
  printf '%s\n' "$sha" > "$cache/ci-loaded"
  exit 0
done <<< "$candidates"
printf '%s\n' "fetch-ci-cache.sh: no published CI build of master matches this toolchain and manifest." >&2
