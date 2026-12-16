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
