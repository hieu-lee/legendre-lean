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
a claimed result, run `lake build` and `sh verify.sh`, including an axiom
audit for the new theorem.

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
  `lake build` targets build and audit that entire tree, including
  modules not imported by the public entry point: `proofGate` for modules
  that do not import the pinned RH dependencies, `rhGate` (via
  `AuditRH.lean`, which must import every module that does) for the rest.
  `scripts/proof-gate.sh` runs both and fails on any warning outside the
  pinned RH dependencies. The pre-push hook runs it with `--fast`, which
  skips `rhGate` when it is not already built locally; the CI gate and
  `sh verify.sh` always run both.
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
