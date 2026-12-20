#!/usr/bin/env bash
# Build every proof module, run the in-build axiom audit, and fail on any
# warning or error. The pinned Riemann hypothesis dependencies (grh-lean and
# schoenfeld-rh-lean, see lakefile.lean) print linter, deprecation and
# module-system warnings that Lake replays on every build; those are the only
# warnings allowed. Legendre modules also compile with warnings as errors.
#
# Usage: proof-gate.sh [--fast]
#   (default)  both gate targets: proofGate and rhGate. CI and verify.sh run this.
#   --fast     the pre-push hook. Always runs proofGate. Runs rhGate only if
#              it is built locally or in the Lake artifact cache (see
#              scripts/fetch-ci-cache.sh), because every module
#              that imports the RH dependencies loads all of Mathlib and takes
#              tens of minutes on a small machine. The required CI check runs
#              the full gate on every pull request, so nothing is skipped
#              before merge.
# The build runs through scripts/lake.sh, so the gate waits for any other Lean
# build on this machine to finish first and says so.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
fast=0
if [ "${1:-}" = "--fast" ]; then
  fast=1
elif [ $# -gt 0 ]; then
  printf '%s\n' "usage: $0 [--fast]" >&2
  exit 2
fi
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
targets="proofGate rhGate"
if [ "$fast" = 1 ]; then
  # Compiles nothing: it succeeds when the RH layer is up to date here or can
  # be restored from the Lake artifact cache (see scripts/lake.sh), which
  # writes this checkout's .lake/build. So it skips the machine-wide build
  # pool (LEGENDRE_LAKE_LOCKED) but holds this checkout's build lock, which
  # every scripts/lake.sh build here takes.
  mkdir -p .lake
  if (
    if ! flock -n 6; then
      printf '%s\n' "Proof gate: waiting for another build in this checkout" >&2
      flock 6
    fi
    LEGENDRE_LAKE_LOCKED=1 scripts/lake.sh build --no-build rhGate >/dev/null 2>&1
  ) 6>.lake/lake.sh.lock; then
    printf '%s\n' "Proof gate: the RH layer is built or cached locally and is checked too."
  else
    targets="proofGate"
    printf '%s\n' "Proof gate: the RH layer (AuditRH and its imports) is not built or cached locally;" \
      "skipping it here. The Kernel proof gate in CI builds and audits it." \
      "Run scripts/fetch-ci-cache.sh to load CI's build of master, or" \
      "scripts/proof-gate.sh without --fast to build it locally."
  fi
fi
# The content being checked, taken before the build so that later edits are
# not counted as checked.
tree="$(scripts/content-tree.sh)"
# LEGENDRE_LAKE_OUTPUTS names a file for Lake's input-to-output mappings of
# every module the gate covers; CI stages them to publish its build.
# shellcheck disable=SC2086
scripts/lake.sh build $targets ${LEGENDRE_LAKE_OUTPUTS:+-o "$LEGENDRE_LAKE_OUTPUTS"} 2>&1 | tee "$log"
# Keep in sync with the module roots in `rhNames` (lakefile.lean).
deps='(Lib|New|SchoenfeldRH|PrimeNumberTheoremAnd)\.[^ ]+|SchoenfeldRH|Main|Statements|Challenge|Solution'
# Alternation, not a bracket expression, so the multibyte icons match in any locale.
if grep -aE '^(⚠|✖) \[[0-9]+/[0-9]+\]' "$log" | grep -avE "^⚠ \[[0-9]+/[0-9]+\] [A-Za-z]+ ($deps)( |$)"; then
  printf '%s\n' "Proof gate: warnings or errors outside the pinned RH dependencies (listed above)." >&2
  exit 1
fi
# Record the content that passed, so the pre-push hook can skip rebuilding it.
mkdir -p .lake
printf '%s\n' "$tree" > .lake/proof-gate-passed
