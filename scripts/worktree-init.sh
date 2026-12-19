#!/usr/bin/env bash
# Prepare a new linked worktree for building without rebuilding the tree.
#
# Links .lake/packages to the main checkout's dependencies, which are only
# read during a build, and copies the main checkout's .lake/build (under a
# gigabyte), so Lake replays every module whose sources are unchanged.
# Run it once in the new worktree, before the first build. scripts/lake.sh
# refuses to build while the link is in place and this worktree's
# lean-toolchain or lake-manifest.json differs from the main checkout's;
# remove the link first, so the shared dependencies are never rewritten.
#
# Usage: scripts/worktree-init.sh
set -euo pipefail
here="$(git rev-parse --show-toplevel)"
main="$(git worktree list --porcelain | sed -n '1s/^worktree //p')"
if [ "$here" = "$main" ]; then
  printf '%s\n' "worktree-init.sh: this is the main checkout; nothing to do." >&2
  exit 0
fi
for f in lean-toolchain lake-manifest.json; do
  if ! cmp -s "$main/$f" "$here/$f"; then
    printf '%s\n' "worktree-init.sh: $f differs from the main checkout ($main);" \
      "not sharing its dependencies. Build here from scratch instead." >&2
    exit 1
  fi
done
# Hold the build lock of scripts/lake.sh, so no build writes the files we copy.
lock="${LEGENDRE_LAKE_LOCK:-${XDG_CACHE_HOME:-$HOME/.cache}/legendre-lean/lake.lock}"
mkdir -p "$(dirname "$lock")" "$here/.lake"
# Queue through the gate like a heavy build, so light builds cannot starve this.
exec 9>"$lock" 8>"$lock.gate"
if ! flock -n 8 || ! flock -n 9; then
  printf '%s\n' "worktree-init.sh: waiting for other Lean builds on this machine (lock $lock)" >&2
  flock 8
  flock 9
fi
if [ -d "$main/.lake/packages" ] && [ ! -e "$here/.lake/packages" ] && [ ! -L "$here/.lake/packages" ]; then
  ln -s "$main/.lake/packages" "$here/.lake/packages"
fi
# Copy to a temporary name first, so an interrupted copy is never taken for
# a finished one.
rm -rf "$here/.lake/build.partial"
if [ -d "$main/.lake/build" ] && [ ! -e "$here/.lake/build" ]; then
  cp -a --reflink=auto "$main/.lake/build" "$here/.lake/build.partial"
  mv "$here/.lake/build.partial" "$here/.lake/build"
fi
printf '%s\n' "worktree-init.sh: .lake is ready; build with scripts/lake.sh."
