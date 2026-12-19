#!/bin/sh
# Print the git tree hash of the working tree as it would be committed now:
# tracked and untracked files, minus ignored ones. Uses a scratch copy of the
# index, so the real index is untouched.
set -eu
cd "$(git rev-parse --show-toplevel)"
idx="$(mktemp)"
trap 'rm -f "$idx"' EXIT
cp "$(git rev-parse --git-path index)" "$idx"
GIT_INDEX_FILE="$idx" git add -A
GIT_INDEX_FILE="$idx" git write-tree
