# Legendre's conjecture in Lean

Legendre's conjecture asks for a prime strictly between `n²` and `(n + 1)²`
for every positive integer `n`. The general conjecture is open. This
repository is a research starting point, not a proof of the conjecture.

## Build

Install [Elan](https://lean-lang.org/install/) and run these commands from
the repository root. Lean 4 and Mathlib are pinned by the project files.

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The cache command is optional and saves recompiling dependencies. The first
build may require network access to fetch Lean and Mathlib.

## What to read first

- `Legendre/Basic.lean` states the problem with strict inequalities.
- `Legendre/Finite.lean` checks each index from 1 through 10,000 in Lean's
  kernel. On that range the largest distance from a lower square to its
  first prime is 147. This is a local formal verification bound, not a
  record for computer verification.
- `Legendre/Reduction.lean` proves exact and sufficient conditions on
  consecutive prime gaps, including the implication from Andrica's bound.
- `Legendre/Research.lean` proves that arbitrarily late square intervals
  contain arbitrarily many primes. It does not say every interval does.
- `Audit.lean` reports the axiom dependencies of the headline theorems.

For the context on weaker exponents, see [Chamberland and Straub, *Weakening the
Legendre Conjecture*](https://arxiv.org/abs/2602.22502).
