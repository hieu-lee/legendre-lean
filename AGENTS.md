# Legendre research protocol

- Aim for positive mathematical progress on primes in the strict intervals
  `(n², (n + 1)²)`: stronger bounds, verified certificates, new sufficient
  lemmas, and complete proofs. Do not spend a research track on obstruction
  results. Keep only the qualifications needed to state theorems honestly.
- Verify every claimed advance against primary literature. For Lean results,
  check the exact theorem, run the build, and inspect its axiom dependencies.
  Do not hide an unproved step with `sorry`, a new axiom, a change to the
  conjecture, or an external computation treated as a proof.
- On reaching a rigorously verified result plausibly of Q1 journal caliber,
  commit the relevant files immediately with a clear statement of the
  result and its checks, then continue research. Do not label ordinary
  scaffolding, known results, or modest finite checks as breakthroughs.
  Stage only files you own. Never push or publish without authorization.

## Mandatory proof acceptance

Every claimed result must be formalized and checked by the Lean kernel.
The exported theorem must express the exact claim without an unproved
mathematical hypothesis. Range restrictions intrinsic to the advertised
statement, such as `1 ≤ n` or a stated finite cutoff, are allowed.
The only permitted transitive axioms are `propext`, `Classical.choice`, and
`Quot.sound`. No `sorry`, `admit`, custom axiom, `native_decide`, or
compiler-trust axiom. An imported result, including RH, is usable only if the
exact statement has a reproducible Lean proof passing the same axiom audit;
a preprint, external program, or verification announcement is not sufficient.
Conditional reductions can guide research, but are never proofs of their
conclusions or progress milestones for the conjecture. Before committing
a claimed result, run `scripts/lake.sh build` and `sh verify.sh`, including
an axiom audit for the new theorem.

## Current research priority: arithmetic tensor geometry

Start from the exact theorems and Lean proof sources in the pinned
[OpenAI Math source review](docs/openai-math.md). Study simultaneous
adelic comparison, the spectral-to-height bridge, and the quantitative
Jacobsthal sieve. Cross-check candidate transfers against primary arXiv
and published short-interval literature. Prefer a positive result that
applies jointly to the same square window across primes, with an explicit
target estimate and a reproducible Lean proof. Keep draft arguments and
unproved inputs out of reported milestones.

## Build and publish

- Put all mathematical Lean declarations under `Legendre/`. The default
  build targets build and audit that entire tree, including
  modules not imported by the public entry point: `proofGate` for modules
  that do not import the pinned RH dependencies, `rhGate` (via
  `AuditRH.lean`, which must import every module that does) for the rest.
  `scripts/proof-gate.sh` runs both and fails on any warning outside the
  pinned RH dependencies. The pre-push hook runs it with `--fast`, which
  skips `rhGate` when it is neither built locally nor in the Lake artifact
  cache. It skips the build entirely when the push changes only Markdown
  files or when the commit's content already passed
  `scripts/proof-gate.sh` in this checkout. The CI gate and `sh verify.sh` always run both.
- Agents run every local Lake command that elaborates Lean through
  `scripts/lake.sh` (for example `scripts/lake.sh build
  Legendre.P2.Ledger.Wheel` or `scripts/lake.sh env lean <file>`), never
  `lake` directly. It runs a machine-wide build pool shared by every
  checkout and agent: builds of named modules in different checkouts run
  side by side with one Lean thread each, as many as the machine's memory
  allows. The default
  targets, the audits, the RH layer, and commands run with
  `LEGENDRE_LAKE_EXCLUSIVE=1` run alone with two threads.
- `scripts/lake.sh` enables one Lake artifact cache for every checkout on
  the machine, so a module version built in one checkout is restored by
  hard link, not compiled, in every other. CI publishes master's build, the
  RH layer included, and `scripts/fetch-ci-cache.sh` loads it into that
  cache. In a new linked worktree, run `scripts/worktree-init.sh` before
  the first build. It shares the main checkout's dependencies and runs
  `scripts/fetch-ci-cache.sh`. Run `scripts/fetch-ci-cache.sh` again after
  a merge to master instead of building what CI already built. Lake trusts
  restored modules as compiled where they were built; the scheduled CI run
  rebuilds every Legendre module without it. To reclaim
  disk, delete `~/.cache/legendre-lean/lake-cache`; builds refill it.
- Keep the RH layer thin. Every module importing the pinned RH
  dependencies loads all of Mathlib (about 2 GB of `.olean` files per
  Lean process), and a local build of one takes tens of minutes. State
  each RH-derived estimate as a `Prop` in a module outside the RH layer,
  as `SchoenfeldPsi` and `IntegratedPsiBound` are, and prove it in one
  small RH module that reaches those dependencies only by importing
  `Legendre.Schoenfeld`, the one module that imports them directly.
  Downstream proofs take the `Prop` as a hypothesis. Routine iteration
  and the pre-push hook may leave RH-layer builds to CI; `sh verify.sh`
  still builds them, or restores them from the cache, before a claimed
  result is committed.
- Install the pre-push hook with `git config core.hooksPath .githooks`.
  Publish via a pull request and wait for the **Kernel proof gate** pass.
  Never bypass the hook, workflow or branch protection.

Search both primary publications and public Lean repositories for relevant
prior work. When reusing code, pin the source commit, preserve license and
attribution, and validate the statement and transitive axiom dependencies.
If a paper result has no suitable formalization, formalize it before using it
as a proof dependency.

## Theory before enumeration

Do not extend standalone computational verification ranges for Legendre's
conjecture. A large finite check is permitted only after an unconditional,
kernel-checked Lean theorem establishes the entire remaining tail and the
finite check would close the proof. Until then, focus on unconditional
theoretical advances toward the full conjecture. Small tests for debugging
a proof are not results or a justification for running a large search.

## Work at the speed the task needs

These rules never override the sections above. The required
`scripts/lake.sh build` and `sh verify.sh` before committing a claimed
result, a read of each exported statement, and the provenance checks for
reused code always happen. Beyond them, do not spend time making a
passing check more certain, faster, or better measured unless the task
asks for it.

- Wait for a build once. Run RH-layer builds, `sh verify.sh`, `git push`
  (its hook builds), `scripts/worktree-init.sh` (it downloads CI's
  build), and any other command
  that takes the build lock and may outlast the command time limit in the
  background with the longest timeout the harness allows, at least two
  hours, and wait for the completion notice; time spent waiting for the
  lock counts too. If such a command was stopped by a timeout, rerun it
  once in the background with that longest timeout. If it is stopped
  again, stop and report the command, the timeout and the lock wait. Do
  not poll logs, `ps`, `free`, `/proc`, or pressure files while a
  build runs. If no notice arrives well after the expected time, check
  once and report what you see.
- Do not investigate or tune the machine, the operating system, or the
  Lean runtime to explain or speed up a healthy build. Do not inspect
  cgroups, memory maps, the page cache, or threads, do not attach a
  debugger, do not preload shims, and do not read toolchain sources. A
  slow build is waiting for the build lock or for memory. If a build
  crashes, is killed, or reports an error, read its output and fix the
  cause.
- Run one build at a time per agent, through `scripts/lake.sh`. Do not wrap
  `lake env lean` in custom runners, timing harnesses, or per-module
  resource logs. Measure time and memory only when the task sets a
  budget, once per module in question, for example with
  `/usr/bin/time -v scripts/lake.sh build <module>`. Its wall time
  includes any wait for the pool, so compare CPU time and peak memory.
- Let a started build finish unless the source it checks has changed, it
  is the wrong target, or it has exceeded the task's time budget. Killing
  it to try a variant usually throws away more work than it saves.
- Check each fact once. Add the `#print axioms` line for each new exported
  theorem, and the import of its module, to `Audit.lean`, or to
  `AuditRH.lean` for the RH layer, and nowhere else. Those lines are the
  axiom audit. Do not add other files that recheck the same statements
  or axioms. Do not rerun a passing command when nothing has changed. Do
  not regenerate files only to show that generation is deterministic.
- Iterate on the smallest module that can fail. Build the default targets
  only for the final `scripts/lake.sh build` and `sh verify.sh`. Run that
  final gate after the last edit, then commit and push: the push reuses
  the passing run instead of rebuilding, and CI checks the rest.
- Do not search the literature to rederive or rejustify mathematics that
  the task already specifies. If the specification looks wrong, say so to
  whoever gave you the task, or in your final report if you cannot ask.
