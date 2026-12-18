#!/usr/bin/env bash
# Fetch the dependency sources and the Mathlib build cache, retrying on
# failure. Lake clones the pinned dependencies from GitHub here, and a single
# connection timeout would otherwise fail the whole job.
set -uo pipefail
for attempt in 1 2 3; do
  if lake exe cache get; then
    exit 0
  fi
  if [ "$attempt" -lt 3 ]; then
    printf '%s\n' "lake exe cache get failed (attempt $attempt of 3); retrying in 60 s" >&2
    sleep 60
  fi
done
exit 1
