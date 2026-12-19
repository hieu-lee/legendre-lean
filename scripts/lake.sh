#!/usr/bin/env bash
# Run lake with at most one Lean build at a time on this machine.
#
# Every module that imports the pinned RH dependencies loads all of Mathlib
# (about 2 GB of .olean files per Lean process). Two builds at once on a small
# machine page those files in and out of memory and slow each other down many
# times over.
# The lock is shared by every checkout and worktree of this repository on the
# machine, so builds from parallel agents queue instead of competing.
#
# Usage: scripts/lake.sh <lake arguments>, e.g. scripts/lake.sh build Legendre.P2.Ledger.Wheel
# Outside CI the default is LEAN_NUM_THREADS=2; set it explicitly to override.
set -euo pipefail
# The body is one function, so bash parses the whole file before it runs.
# Editing this file (for example by a checkout) while a build waits for the
# lock then cannot change what that build executes.
main() {
  # Lake runs git inside each dependency. Variables such as GIT_DIR, which
  # git exports to hooks (the pre-push hook builds through this script),
  # would point those commands at this repository instead.
  unset $(git rev-parse --local-env-vars)
  # A worktree prepared by scripts/worktree-init.sh links .lake/packages to
  # the main checkout. Building with different dependency pins would rewrite
  # those shared files, so refuse.
  root="$(git rev-parse --show-toplevel 2>/dev/null || pwd)"
  if [ -L "$root/.lake/packages" ]; then
    src="$(dirname "$(dirname "$(readlink -f "$root/.lake/packages")")")"
    for f in lean-toolchain lake-manifest.json; do
      if ! cmp -s "$src/$f" "$root/$f"; then
        printf '%s\n' "lake.sh: $f differs from $src, whose dependencies .lake/packages links to." \
          "Remove the link (rm $root/.lake/packages) and build this checkout's own dependencies." >&2
        exit 1
      fi
    done
  fi
  if [ -z "${LEGENDRE_LAKE_LOCKED:-}" ]; then
    lock="${LEGENDRE_LAKE_LOCK:-${XDG_CACHE_HOME:-$HOME/.cache}/legendre-lean/lake.lock}"
    mkdir -p "$(dirname "$lock")"
    exec 9>"$lock"
    if ! flock -n 9; then
      printf '%s\n' "lake.sh: waiting for another Lean build on this machine (lock $lock)" >&2
      flock 9
    fi
    export LEGENDRE_LAKE_LOCKED=1
  fi
  if [ -z "${CI:-}" ]; then
    export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
  fi
  exec lake "$@"
}
main "$@"
