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
- [PrimeRuns](Legendre/PrimeRuns.lean) proves that, however far out you
  start, there are arbitrarily long runs of **consecutive** square windows
  with arbitrarily many primes in every window.
- `Legendre/Density.lean` controls the prime count in each window using
  `Legendre/Selberg.lean`. `Legendre/BandDensity.lean` combines this with a
  lower bound on the total number of primes in a block.
- `Legendre/Cofactor.lean` gives an exact prime-count identity from
  Möbius inversion, without assuming a prime-distribution estimate.
- [Progressions](Legendre/Progressions.lean) proves a different guarantee:
  many triples at a bounded common spacing in **every** sufficiently
  large band. The spacing is between window indices, not prime witnesses.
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
- `Height`, `WheelCount`, and `Shared` verify positive finite-place,
  sieve-cutoff, and common-offset results inspired by arithmetic tensor
  geometry. They do not import external ATG assumptions.

## Theoretical square-window bounds

- **Consecutive runs in selected bands.** For any integers `d ≥ 1` and
  `N ≥ 0`, there are `j, K > N` with `(j+2)^d ≤ K^(4d+1)`. Put `x = 2^j`.
  More than `x/4` indices in `[x,2x)` start a run of `K` consecutive
  windows in the band, each with at least `x / (3(j+2))` primes. Runs may
  overlap. This does **not** assert the same for every band or window.
  See [the proof](docs/prime-rich-windows.md#consecutive-runs-in-selected-bands).
- `BandDensity` proves that at least one in 18 windows in every index
  block `[x, 2x)` contains at least `x / (4(⌊log₂ x⌋ + 2))` primes.
  The fraction exceeds 1/11 for `x ≥ 4096`. For `L = ⌊log₂ x⌋ + 2 ≥ 4096`
  it exceeds **26%**. At the lower threshold of `x/(25L)` primes, more than
  **29%** qualify in that same range.
- For `L ≥ 4096` and `1 ≤ s ≤ x/100`, more than `x/100` pairs meeting
  the lower threshold occur in `[x,2x)` at a common spacing chosen from
  `s, 2s, 3s`. For `1 ≤ s ≤ x/200`, the wider block `[x,32x)` has more
  than `x/200` such pairs with a common spacing of **`s` or `2s`**.
  See the [joint sieve proof](docs/prime-rich-windows.md) for how the
  moving average controls all exceptional windows at once.
- `HeightSieve` proves that for `n ≥ 2^1024`, more than `1.01n` integers
  in every open square interval have a prime factor exceeding
  `n⌊log₂ n⌋/52`. The integers themselves need not be prime.
- `Chebyshev` locates a prime-rich window in `[x, 9x/8)` for `x ≥ 4096`.
  For all positive `x`, at least `x/6800` indices in `[x, 11x/10)`
  have a prime in their window.
- `Profiles` gives a prime-count lower bound for blocks starting at
  `x ≥ 65,536` and places prime-rich windows in the shorter index interval
  `[x, 15x/14)`. This compares nine factorial valuation profiles.
- `Grids` groups all but a shrinking fraction of primes in `(x², 4x²)`,
  for `x ≥ 2^128`, into disjoint growing square grids. A grid uses the
  same offsets across its selected windows. This constrains the positions
  of primes, not the occupancy of every window.

These are uniform theorems, not extensions to the finite search.

### Every positive index

[UniformThree](Legendre/UniformThree.lean) proves that **every** open
square window with `n ≥ 1` contains a squarefree integer with at most
**three** prime factors, all greater than `n^(1/8)`
(`Legendre.Triple.squarefree_P3`). For **every `n ≥ 65,536`** there are
at least **`n / (8 ⌊log₂ n⌋)`** such integers
(`Legendre.Triple.many_squarefree_P3`). This uses only the existing
small prime certificates, with no extension of the finite search.

[SharpWindow](Legendre/SharpWindow.lean) also gives squarefree counts
at a variable dyadic cutoff, starting at `n = 32,768`.

### Counts with an explicit cutoff

Put `t = ⌊log₂ n⌋`. Unless a higher threshold is specified, the results in
this section hold for **every `t ≥ 10¹⁰`**, equivalently `n ≥ 2^(10¹⁰)`.
This is a theoretical bound, far beyond the finite certificates. Write
`Pⱼ` for an integer with **at most** `j` prime factors, counted with
multiplicity.

- [Two](Legendre/Two.lean) (`Legendre.Two.many_squarefree_P2`):
  every open square window contains at least
  **`n / (4t)` squarefree P₂s**. Every prime factor is greater than
  `n^(1/3)`. None has a divisor in `(n/C, Cn]`, where
  `C = 2^⌊t / 10000⌋` and `C^10001 > n`. A qualifying integer can be a
  prime or a product of two distinct primes. The direct witness is
  `eventual_squarefree_P2`.
- [Two](Legendre/Two.lean) also counts candidates avoiding two chosen
  prime families `P` up to `n^(3/4)` and `Q` up to `n^(5/13)`. At least
  `n(t−48L(P)−21L(Q))/(4t²)` remain, where `L(S) = ∑_{p∈S} ⌊log₂ p⌋/p`
  (`avoiding_squarefree_P2`). In particular, at least `n/(8t)` remain
  after excluding all primes in `(2^l, 2^u]` with `0 ≤ l ≤ u` and either
  `4u ≤ 3t, 97(u−l) ≤ t` or `13u ≤ 5t, 43(u−l) ≤ t` (`avoiding_band_P2`).
  [AnyMask](Legendre/AnyMask.lean) extends the bound to primes up to
  `Cn`, with a separate price for factors above `n^(3/4)`.
- [Coprime](Legendre/Coprime.lean) (`coprime_squarefree_P2`):
  at least **`n / (33t)`** of the same P₂s have every prime factor
  greater than **`n^(3/8)`**. Among them one can choose more than
  `n^(3/8) / 363` pairwise coprime integers. The theorem permits
  any rational exponent in `[1/3, 8/21)` with adjusted constants and
  an explicit parameter-dependent threshold.
- [Balanced](Legendre/Balanced.lean) (`avoiding_shells_P2`):
  choose **any** set of at most `t / 744` indices `0 ≤ j ≤ t`.
  At least `n / (8t)` of the same P₂s avoid every prime in all the
  chosen bins `(2^j, 2^(j+1)]`.
- [PowerSplit](Legendre/PowerSplit.lean) (`power_split`):
  for positive integers `a,b` with
  `1/b + 93·max(1/a − 1/10000, 0) < 1/4`, at least `n / (bt)` of
  the same P₂s are **prime or split as** `pq` with `p < n^(1−1/a)`
  and `q > n^(1+1/a)` beyond an explicit parameter-dependent cutoff.
  The examples `(a,b) = (359,5000)` and `(400,40)` both work for
  `t ≥ 10¹⁰`.

The other bounds also control subintervals and residue classes.
For a reduced class `r mod q` with `q > 0`, consider an
interval `(a, a + xq]` inside the open square window. It contains exactly
`x` positions in that class. The bounds below are uniform in the starting
point, modulus and residue for `t ≥ 10¹⁰`.

- [Richert](Legendre/Richert.lean) (`short_squarefree_P3_mod`):
  if `n^13 ≤ x^18`, at least `x / (20 ⌊log₂ x⌋)` positions are squarefree
  P₃s whose prime divisors all exceed `n^(1/7)`. In particular, for every
  `q^18 ≤ n^5`, each reduced class in the **full** square window contains
  at least `n / (20 q ⌊log₂(2n)⌋)` such numbers (`residue_squarefree_P3`).
- [Unbalanced](Legendre/Unbalanced.lean) (`large_factor_P3_mod`):
  if `n^13 ≤ x^14`, at least `x / (8 ⌊log₂ x⌋)` positions are squarefree
  P₃s with all prime factors above `n^(1/11)` and **one above `x^(33/34)`**.
- The second [Unbalanced](Legendre/Unbalanced.lean) bound
  (`sparse_factor_P3_mod`) requires only `n^11 ≤ x^14`. At least
  `x / (16 ⌊log₂ x⌋)` positions are squarefree P₃s with all prime factors
  above `n^(1/8)` and **at most one at or below `x^(4/5)`**.
  Thus if there are three prime factors then two exceed `x^(4/5)`.
  Each bound applies with `x = n` to either half of a square window.
- [Four](Legendre/Four.lean) (`many_squarefree_four`):
  if `n^99 ≤ x^100`, at least `x / (7 ⌊log₂ n⌋)` positions are squarefree
  P₄s whose prime divisors all exceed `n^(31/65)`. This requires more
  positions but gives a substantially larger least prime factor.

These results neither produce a prime in every window nor extend the
finite verification range. See the [sieve proof guide](docs/short-interval-sieve.md)
for the shared estimates and the distinction from published work.
