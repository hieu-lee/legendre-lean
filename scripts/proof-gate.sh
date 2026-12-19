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
#              its build is already up to date locally, because every module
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
  # A read-only check of Lake's cache, so it does not wait for the build lock
  # (LEGENDRE_LAKE_LOCKED skips it) but still gets the dependency guard.
  if LEGENDRE_LAKE_LOCKED=1 scripts/lake.sh build --no-build rhGate >/dev/null 2>&1; then
    printf '%s\n' "Proof gate: the RH layer is up to date locally and is checked too."
  else
    targets="proofGate"
    printf '%s\n' "Proof gate: the RH layer (AuditRH and its imports) is not built locally;" \
      "skipping it here. The Kernel proof gate in CI builds and audits it." \
      "Run scripts/proof-gate.sh without --fast to build it locally."
  fi
fi
# The content being checked, taken before the build so that later edits are
# not counted as checked.
tree="$(scripts/content-tree.sh)"
# shellcheck disable=SC2086
scripts/lake.sh build $targets 2>&1 | tee "$log"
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
