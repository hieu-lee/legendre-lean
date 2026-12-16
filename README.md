# Legendre's conjecture in Lean

Legendre's conjecture asks for a prime strictly between `n²` and `(n + 1)²`
for every positive integer `n`. The general conjecture is open. This
repository is a research starting point, not a proof of the conjecture.

## Build

Install [Elan](https://lean-lang.org/install/) and run these commands from
the repository root. Lean 4 and Mathlib are pinned by the project files.

```sh
lake exe cache get
sh verify.sh
```

The cache command is optional and saves recompiling dependencies. The first
build may require network access to fetch Lean and Mathlib.

## What to read first

- `Legendre/Basic.lean` states the problem with strict inequalities.
- `Legendre/Finite.lean` checks each index from 1 through 65,536 in Lean's
  kernel. On that range the largest distance from a lower square to its
  first prime is 202 (at n = 49,495). This is a local formal verification bound, not a
  record for computer verification.
- `Legendre/Reduction.lean` proves exact and sufficient conditions on
  consecutive prime gaps, including the implication from Andrica's bound.
- `Legendre/Research.lean` proves that arbitrarily late square intervals
  contain arbitrarily many primes. It gives an explicit lower bound in at
  least one window in each block of indices `[x, 4x/3)` for `x ≥ 4096`.
- `Legendre/Density.lean` proves that at least one in 64 indices in every
  block `[x, 2x)` with `x ≥ 1` has a prime in its window, and gives a lower
  bound on the number of primes in those windows.
- `Legendre/Cofactor.lean` gives an exact prime-count identity from
  Möbius inversion, without assuming a prime-distribution estimate.
- `Legendre/Progressions.lean` proves that one fixed positive step works
  for arbitrarily late triples of square windows containing as many primes
  as requested in each window. The progression is in the indices.
- [State of the art](docs/state-of-the-art.md) reports external work separately
  from what this repository verifies.
- [OpenAI math source review](docs/openai-math.md) identifies the exact
  official Lean files inspected and the connection to the square-window sieve.
- `sh verify.sh` builds the project and enforces the three-axiom allowlist
  for the theorems listed in `Audit.lean`.

For the context on weaker exponents, see [Chamberland and Straub, *Weakening the
Legendre Conjecture*](https://arxiv.org/abs/2602.22502).

## Proof quality gate

`lake build` compiles every module under `Legendre/` with Lean warnings
treated as errors. Its default target inspects all declarations in those
modules, including private and unused ones, and rejects transitive axioms
other than `propext`, `Classical.choice`, and `Quot.sound`.

For local Git pushes, install the repository's pre-push hook once per clone:

```sh
git config core.hooksPath .githooks
```

The hook tests the exact clean checked-out commit. The GitHub **Kernel proof
gate** workflow runs the same check for pull requests to `master`. A feature
branch must exist remotely for GitHub to run CI; the local hook checks before
upload, while protected-`master` status checks control what can land.

## Additional verified results

- The finite certificate reaches `n = 1,048,576`; the largest first-prime
  distance on that range is 328. The public theorem is
  `Legendre.holdsAt_up_to_1048576` in `Legendre/Million.lean`.
- Every open square interval for `n ≥ 1` contains a squarefree number
  with at most 33 prime factors and least prime factor exceeding
  `n^(1/17)` (`Legendre.Repeated.squarefree_almost_prime`). This is
  a formally checked almost-prime result, not a prime in every window
  or a claim to the best literature bound.
- `Height`, `WheelCount`, and `Shared` verify positive finite-place,
  sieve-cutoff, and common-offset results inspired by arithmetic tensor
  geometry. They do not import external ATG assumptions.

## Theoretical square-window bounds

- `BandDensity` improves the bound from one in 64 to at least one in 18
  prime-rich windows in every index block `[x, 2x)`. A prime-rich window
  contains at least `x / (4(⌊log₂ x⌋ + 2))` primes (rounded up).
- `Profiles` gives a prime-count lower bound for blocks starting at
  `x ≥ 65,536` and places prime-rich windows in the shorter index interval
  `[x, 15x/14)`. This compares nine factorial valuation profiles.
- `Grids` groups all but a shrinking fraction of primes in `(x², 4x²)`,
  for `x ≥ 2^128`, into disjoint growing square grids. A grid uses the
  same offsets across its selected windows. This constrains the positions
  of primes, not the occupancy of every window.

These are uniform theorems, not extensions to the finite search.

`SharpWindow` strengthens the unconditional squarefree bound to **17**
prime factors in every open square interval, with least prime factor
exceeding `n^(1/9)`. It uses a uniform variable-width sieve estimate.
This is an improvement within this Lean project, not a prime-existence
theorem or a claim to the best literature bound.

`Seven` proves that every sufficiently large square window has many
squarefree integers with at most seven prime factors and least prime
factor greater than `n^(1/4)`. It does not claim that threshold has
been covered by a finite check.

`Richert` strengthens the eventual bound to **three** prime factors.
For sufficiently large `n`, it gives at least
`x / (10000 ⌊log₂ x⌋)` squarefree witnesses in every integer
subinterval `(a, a+x]` in the open square window, as long as
`n^1000 ≤ x^1001`. Each witness has at most three prime factors,
and its least prime factor exceeds `n^(1/11)`.
The full open square window is a special case. This is a theoretical
Lean result, not a prime guarantee or a novelty claim.
