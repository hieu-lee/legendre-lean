#!/usr/bin/env bash
# Build every proof module, run the in-build axiom audit, and fail on any
# warning or error. The pinned Riemann hypothesis dependencies (grh-lean and
# schoenfeld-rh-lean, see lakefile.lean) print linter, deprecation and
# module-system warnings that Lake replays on every build; those are the only
# warnings allowed. Legendre modules also compile with warnings as errors.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
log="$(mktemp)"
trap 'rm -f "$log"' EXIT
lake build "$@" 2>&1 | tee "$log"
deps='(Lib|New|SchoenfeldRH|PrimeNumberTheoremAnd)\.[^ ]+|SchoenfeldRH|Main|Statements'
# Alternation, not a bracket expression, so the multibyte icons match in any locale.
if grep -aE '^(⚠|✖) \[[0-9]+/[0-9]+\]' "$log" | grep -avE "^⚠ \[[0-9]+/[0-9]+\] [A-Za-z]+ ($deps)( |$)"; then
  printf '%s\n' "Proof gate: warnings or errors outside the pinned RH dependencies (listed above)." >&2
  exit 1
fi
