#!/usr/bin/env bash
# Prepare a new linked worktree for building without rebuilding the tree.
#
# Links .lake/packages to the main checkout's dependencies (builds link
# their files into the artifact cache but never rewrite them). Then loads
# CI's latest master build into that machine-wide cache
# (scripts/fetch-ci-cache.sh), so Lake restores, by hard link, every module
# whose inputs CI or any checkout on this machine already built. Run it once in the new worktree, before the
# first build. scripts/lake.sh refuses to build while the link is in place
# and this worktree's lean-toolchain or lake-manifest.json differs from the
# main checkout's; remove the link first, so the shared dependencies are
# never rewritten.
#
# Usage: scripts/worktree-init.sh
set -euo pipefail
here="$(git rev-parse --show-toplevel)"
main="$(git worktree list --porcelain | sed -n '1s/^worktree //p')"
if [ "$here" != "$main" ]; then
  for f in lean-toolchain lake-manifest.json; do
    if ! cmp -s "$main/$f" "$here/$f"; then
      printf '%s\n' "worktree-init.sh: $f differs from the main checkout ($main);" \
        "not sharing its dependencies. Build here from scratch instead." >&2
      exit 1
    fi
  done
  mkdir -p "$here/.lake"
  if [ -d "$main/.lake/packages" ] && [ ! -e "$here/.lake/packages" ] && [ ! -L "$here/.lake/packages" ]; then
    ln -s "$main/.lake/packages" "$here/.lake/packages"
  fi
fi
# The cache only saves time, so a failed download is not an error.
cd "$here"
scripts/fetch-ci-cache.sh || printf '%s\n' "worktree-init.sh: could not load CI's build; continuing." >&2
printf '%s\n' "worktree-init.sh: .lake is ready; build with scripts/lake.sh."
