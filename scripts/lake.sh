#!/usr/bin/env bash
# Run lake under a machine-wide build pool shared by every checkout and
# worktree of this repository, so parallel agents build at the same time
# instead of queueing behind one another.
#
# Light builds (`build` of named modules, `env`) in different checkouts run
# side by side; Lake does not lock its outputs, so each checkout still builds
# one at a time. Each takes one of LEGENDRE_LAKE_SLOTS slots (default: one
# per 2.5 GB of memory beyond the first 2 GB, at least one), runs with one
# Lean thread, and starts only while LEGENDRE_LAKE_MIN_FREE_MB of memory
# (default 4000) is available or no other build runs. The check happens only
# at start and a build that grows later is not stopped, so the threshold
# leaves room for both builds to grow: with 2500, two 2 GB builds on an 8 GB
# machine swapped and each ran at a fifth of its speed. A start keeps the
# queue closed for up to LEGENDRE_LAKE_SETTLE seconds (default 20) while its
# build loads its imports, so the next memory check sees that footprint.
# Heavy builds run alone with two Lean threads: the default targets and the
# gates (proofGate, rhGate, Audit, AuditRH, Legendre, a whole package), the
# RH layer (modules whose imports reach the pinned RH dependencies, each
# loading all of Mathlib, about 2 GB per Lean process), lake commands other
# than `build` and `env`, and any command run with LEGENDRE_LAKE_EXCLUSIVE=1.
# A waiting heavy build holds back new light builds, so it starts as soon as
# the running ones finish.
#
# Usage: scripts/lake.sh <lake arguments>, e.g. scripts/lake.sh build Legendre.P2.Ledger.Wheel
# Outside CI, set LEAN_NUM_THREADS explicitly to override the thread default.
set -euo pipefail
# The body is one function, so bash parses the whole file before it runs.
# Editing this file (for example by a checkout) while a build waits for the
# pool then cannot change what that build executes.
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
  threads=2
  if [ -z "${LEGENDRE_LAKE_LOCKED:-}" ]; then
    # lake.lock is held shared by light builds and exclusively by heavy
    # ones. lake.lock.gate queues builds, so a waiting heavy build is not
    # overtaken by a stream of light ones.
    lock="${LEGENDRE_LAKE_LOCK:-${XDG_CACHE_HOME:-$HOME/.cache}/legendre-lean/lake.lock}"
    mkdir -p "$(dirname "$lock")"
    exec 9>"$lock" 8>"$lock.gate"
    # Lake does not lock build outputs, so builds in one checkout must not
    # overlap. Take this before the queue, so the wait blocks nobody else.
    mkdir -p "$root/.lake"
    exec 6>"$root/.lake/lake.sh.lock"
    acquire 6 -x "for another build in this checkout"
    if heavy "$@"; then
      acquire 8 -x "for the build queue"
      acquire 9 -x "for the running Lean builds to finish"
    else
      acquire 8 -x "for the build queue"
      acquire 9 -s "for a heavy Lean build to finish"
      take_slot
      wait_for_memory
      # Keep the queue closed while this build loads its imports. A detached
      # subshell holds the gate and stops early when lake, which keeps this
      # shell's pid, exits; lake itself must not hold the gate, or the queue
      # would stay closed for the whole build.
      ( (
        for ((i = 0; i < ${LEGENDRE_LAKE_SETTLE:-20}; i++)); do
          kill -0 $$ 2>/dev/null || exit 0
          sleep 1
        done
      ) </dev/null >/dev/null 2>&1 6>&- 7>&- 9>&- &)
      exec 8>&-
      threads=1
    fi
    export LEGENDRE_LAKE_LOCKED=1
  fi
  if [ -z "${CI:-}" ]; then
    export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-$threads}"
  fi
  # One content-addressed Lake artifact cache for every checkout, worktree
  # and CI download (scripts/fetch-ci-cache.sh) on this machine. Lake looks a
  # module's inputs up there before compiling it and hard links the stored
  # outputs into the build directory, so each module version is built once
  # per machine. LAKE_RESTORE_ARTIFACTS keeps every output in the build
  # directory too, where the proofGate wrapper's LEAN_PATH expects it. The
  # variable covers the dependencies too, whose build files become read-only
  # hard links: delete a dependency's .lake/build before replacing it (a
  # Mathlib bump, a new rh-deps artifact).
  export LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
  export LAKE_CACHE_DIR="${LAKE_CACHE_DIR:-${XDG_CACHE_HOME:-$HOME/.cache}/legendre-lean/lake-cache}"
  exec lake "$@"
}
# heavy <lake arguments>: whether this command must run alone.
heavy() {
  [ -n "${LEGENDRE_LAKE_EXCLUSIVE:-}" ] && return 0
  local cmd="${1:-}" skip=0 a t
  local -a modules=() files=()
  case "$cmd" in
    build | env) shift ;;
    *) return 0 ;;
  esac
  for a in "$@"; do
    if [ "$skip" = 1 ]; then
      skip=0
      continue
    fi
    case "$a" in
      -K | -d | -f | -o | --dir | --file) skip=1; continue ;;
      -*) continue ;;
    esac
    t="${a#@*/}"
    # A bare package builds its default targets.
    case "$t" in @*) return 0 ;; esac
    t="${t#+}"
    t="${t%%:*}"
    case "$t" in
      proofGate | rhGate | Audit | AuditRH | Legendre | Audit.lean | AuditRH.lean | */Audit.lean | */AuditRH.lean) return 0 ;;
      *.lean) files+=("$t") ;;
      # `env` runs a program; only its .lean file arguments are Lean.
      *) [ "$cmd" = build ] && modules+=("$t") ;;
    esac
  done
  # A bare `lake build` builds the default targets.
  if [ "$cmd" = build ] && [ "${#modules[@]}" = 0 ] && [ "${#files[@]}" = 0 ]; then
    return 0
  fi
  rh_layer "${modules[*]-}" "${files[@]}"
}
# rh_layer <modules> <files...>: whether any of the space-separated modules or
# the .lean files imports the pinned RH dependencies, directly or through
# project modules, or is one of those dependencies or Mathlib. Mirrors
# `headerImports` and `rhNames` in lakefile.lean; keep the dependency roots
# in sync with them.
rh_layer() {
  local targets="$1"
  shift
  { find "$root/Legendre" -name '*.lean'; ls "$root"/*.lean; } 2>/dev/null |
    LAKE_SH_FILES="$(printf '%s\n' "$@")" awk -v root="$root/" -v targets="$targets" '
      function header(file, mod,    line, w) {
        while ((getline line < file) > 0) {
          if (line ~ /^[ \t]*(--.*)?$/) continue
          if (split(line, w, " ") == 2 && w[1] == "import") imps[mod] = imps[mod] " " w[2]
          else break
        }
        close(file)
      }
      function dep(m,    r) {
        r = m
        sub(/\..*/, "", r)
        return r ~ /^(Main|Statements|Lib|New|Challenge|Solution|SchoenfeldRH|PrimeNumberTheoremAnd)$/
      }
      {
        mod = substr($0, length(root) + 1)
        sub(/\.lean$/, "", mod)
        gsub("/", ".", mod)
        header($0, mod)
      }
      END {
        do {
          changed = 0
          for (m in imps) {
            if (m in rh) continue
            n = split(imps[m], a, " ")
            for (i = 1; i <= n; i++) {
              if (dep(a[i]) || (a[i] in rh)) {
                rh[m] = 1
                changed = 1
                break
              }
            }
          }
        } while (changed)
        n = split(targets, t, " ")
        for (i = 1; i <= n; i++) if (t[i] in rh || dep(t[i]) || t[i] ~ /^Mathlib(\.|$)/) exit 0
        nf = split(ENVIRON["LAKE_SH_FILES"], files, "\n")
        for (f = 1; f <= nf; f++) {
          header(files[f], " file")
          n = split(imps[" file"], a, " ")
          for (i = 1; i <= n; i++) if (dep(a[i]) || (a[i] in rh)) exit 0
          delete imps[" file"]
        }
        exit 1
      }'
}
# acquire <fd> <-s|-x> <reason>: take the lock, saying why if it waits.
acquire() {
  if ! flock -n "$2" "$1"; then
    printf '%s\n' "lake.sh: waiting $3" >&2
    flock "$2" "$1"
  fi
}
# Take a free slot on fd 7, polling while every slot is busy.
take_slot() {
  local total said=0
  total="$(awk '/^MemTotal:/ { print int($2 / 1024) }' /proc/meminfo)"
  slots="${LEGENDRE_LAKE_SLOTS:-$(((total - 2000) / 2500 > 1 ? (total - 2000) / 2500 : 1))}"
  while :; do
    for ((slot = 0; slot < slots; slot++)); do
      exec 7>"$lock.slot$slot"
      if flock -n 7; then
        return 0
      fi
    done
    exec 7>&-
    if [ "$said" = 0 ]; then
      printf '%s\n' "lake.sh: waiting for one of $slots build slots (lock $lock.slot*)" >&2
      said=1
    fi
    sleep 2
  done
}
# Wait until enough memory is free, unless no other build is running.
wait_for_memory() {
  local mb="${LEGENDRE_LAKE_MIN_FREE_MB:-4000}" said=0
  while [ "$(awk '/^MemAvailable:/ { print int($2 / 1024) }' /proc/meminfo)" -lt "$mb" ] && others_running; do
    if [ "$said" = 0 ]; then
      printf '%s\n' "lake.sh: waiting for $mb MB of free memory" >&2
      said=1
    fi
    sleep 5
  done
}
others_running() {
  local j
  for ((j = 0; j < slots; j++)); do
    [ "$j" = "$slot" ] && continue
    flock -n "$lock.slot$j" true || return 0
  done
  return 1
}
main "$@"
