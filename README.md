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
build may require network access to fetch Lean and Mathlib. `verify.sh` and
the proof gate run Lake through `scripts/lake.sh`, which limits concurrent
Lean builds by build slots and free memory (see the script); use it for
other builds as well, for
example `scripts/lake.sh build Legendre.P2.Ledger.Wheel`. In a new linked
worktree, run `scripts/worktree-init.sh` first to reuse the main checkout's
dependencies. `scripts/lake.sh` shares one Lake artifact cache across every
checkout on the machine, and `scripts/fetch-ci-cache.sh` (which
`worktree-init.sh` runs) loads the build that CI publishes for `master` as
the `legendre-cache` artifact, so modules already built anywhere are restored
instead of compiled. Lake does not recheck restored modules; the scheduled CI
run rebuilds every Legendre module from scratch.

## What to read first

- `Legendre/Basic.lean` states the problem with strict inequalities.
- [Million](Legendre/Million.lean) verifies all indices through **1,048,576**.
  The largest first-prime offset is 328. Import `Legendre.Million` for
  `Legendre.holdsAt_up_to_1048576` and `Legendre.conjecture_iff_tail_1048576`.
  [Finite](Legendre/Finite.lean) proves the sharper offset records of 147
  through 10,000 and 202 through 65,536.
- `Legendre/Reduction.lean` proves exact and sufficient conditions on
  consecutive prime gaps, including the implication from Andrica's bound.
- [Height](Legendre/Height.lean), [WheelCount](Legendre/WheelCount.lean)
  and [Shared](Legendre/Shared.lean) study prime factors, sieve cutoffs
  and common offsets without importing external ATG assumptions.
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
  for the theorems listed in `Audit.lean` and `AuditRH.lean`.

For the context on weaker exponents, see [Chamberland and Straub, *Weakening the
Legendre Conjecture*](https://arxiv.org/abs/2602.22502).

## Proof quality gate

A default build compiles every module under `Legendre/` with Lean warnings
treated as errors. Its two default targets inspect all declarations in those
modules, including private and unused ones, and reject transitive axioms
other than `propext`, `Classical.choice`, and `Quot.sound`: `proofGate`
covers every module that does not import the RH dependencies below, and
`rhGate` builds `AuditRH.lean`, which audits the ones that do.
`scripts/proof-gate.sh` runs that build and fails on any warning, except
those Lake replays from the two pinned Riemann hypothesis dependencies:
the compact edition of [grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact)
and [schoenfeld-rh-lean](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/0e52d7b1a83fb548f6395546828a923a2e3d9627)
(both Apache-2.0). Every file of grh-lean imports all of Mathlib, so its
build needs much more memory than this project, and so does every module
that imports it. Those modules stay out of `Legendre.lean` and `Audit.lean`
(so `import Legendre` does not provide the theorems that use RH; import
their modules directly). `AuditRH.lean` imports all of them, which
`proofGate` checks, and Lake rebuilds them only when they or their imports
change. `AuditRH.lean` may contain only its imports, one comment block,
`#audit_legendre` and `#print axioms` lines, since declarations in the
auditing file itself would escape the audit. The workflow builds both
dependencies once per manifest, caches them, and publishes the build as the
`rh-deps` artifact; a twice-weekly run keeps both from expiring. Caches are
scoped to their branch, so a run that misses the cache, such as the first
`master` run after a pull request changes the manifest, downloads the newest
artifact with the same toolchain and manifest instead of rebuilding. It only
accepts artifacts built in this repository, not in a fork, at a commit in
its own history. To reuse the build locally, unpack the artifact of the
latest successful `master` run into
`.lake/packages`:

```sh
run=$(gh run list --repo hieu-lee/legendre-lean --workflow proof-gate.yml \
  --branch master --status success --limit 1 --json databaseId --jq '.[0].databaseId')
# Builds through scripts/lake.sh leave read-only hard links here; replace them.
rm -rf .lake/packages/GRH/grh-compact/.lake/build .lake/packages/SchoenfeldRH/.lake/build
gh run download "$run" --repo hieu-lee/legendre-lean --name rh-deps --dir .lake/packages
```

For local Git pushes, install the repository's pre-push hook once per clone:

```sh
git config core.hooksPath .githooks
```

The hook tests the exact clean checked-out commit with
`scripts/proof-gate.sh --fast`. That builds and audits every module, except
that it skips the RH layer (`AuditRH` and its imports) when that layer is
neither built locally nor in the Lake artifact cache, so a push takes
minutes. A push that changes only Markdown files since it left
`origin/master`, or whose commit content already passed
`scripts/proof-gate.sh` in this checkout, skips the build.
The GitHub **Kernel proof gate** workflow runs the full check, RH layer
included, for pull requests to `master`. A feature branch must exist
remotely for GitHub to run CI; the local hook checks before upload, while
protected-`master` status checks control what can land.

## Theoretical square-window bounds

- **Every translated subinterval of a prime-rich run.** For every integer
  `t` with `L = ⌊log₂ t⌋ ≥ 4096`, a common budget `D ≥ L` satisfies
  `t ≤ 2^201 D L^12`. Choose positive integers `g,K` with `gK ≤ D`.
  Except for at most `t/L` exponents `j ∈ [t,2t)`, more than a quarter
  of the starts `n ∈ [x,2x)`, `x = 2^j`, have both guarantees:
  - All `K` consecutive square windows stay in the band and each has
    at least `x / (3(j+2))` primes.
  - **Every** open interval `(z,z+y)` with integer endpoints inside
    `[n²,(n+K)²]` and `gy ≥ 8x` contains at least `y / (36(j+2))`
    primes. The interval may cross square boundaries.

  Taking `g=1` maximizes the run length; `g=D, K=1` gives the finest
  guaranteed resolution inside a single square window. Runs can overlap,
  and the exceptional **exponents** may depend on the choice of `g,K`.
  See [the proof](docs/prime-rich-windows.md#consecutive-runs-on-almost-all-dyadic-scales).
- **Long disjoint tiles with very few exceptions.** For the same
  `t,L`, choose `u` with `L ≤ u ≤ t−12` and `t ≤ 2^200 u² L^14`.
  Except for at most `t/L` exponents `j ∈ [t,2t)`, split `[x,2x)`,
  `x=2^j`, into aligned tiles of `H=2^u` windows. More than one
  quarter of the tiles each have at most `H/L` windows below
  `x/(3(j+2))` primes. Unlike the preceding runs, these much
  longer tiles allow exceptions within each tile.
  See [the multiscale proof](docs/prime-rich-windows.md#near-complete-occupancy-of-much-longer-tiles).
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
- [Contact](Legendre/Contact.lean) proves that for `n ≥ 8192`, more than
  `n/2` integers per window have a prime factor exceeding `⌊(5⌊log₂ n⌋ − 21)n/8⌋`.
  For `n ≥ 2^1024`, [HeightSieve](Legendre/HeightSieve.lean) gives more
  than `1.01n` integers per window with a prime factor exceeding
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

### Squarefree P₂s from n = 2^1413

[EarlyTwoRH](Legendre/EarlyTwoRH.lean) proves that **every** open square
window with **`t = ⌊log₂ n⌋ ≥ 1413`** contains at least **`n/(1053t)`**
integers that are prime or products of two distinct primes, with every
prime factor above `n^(2/9)` (`Legendre.Two.early_squarefree_P2`).
Every segment `(a,a+x]` of length `x ≥ n` inside the window contains
at least **`x/(2106t)`** such integers (`Legendre.Two.early_segment_P2`).
The slices use the [Euler-scale linear sieve](docs/short-interval-sieve.md#the-euler-scale-linear-sieve),
which removes one prime at a time and needs no Rankin seed. Its Mertens
reserve comes from Schoenfeld's bound for ψ
([ExplicitMertens](Legendre/ExplicitMertens.lean)), which
[Schoenfeld](Legendre/Schoenfeld.lean) imports from the pinned Lean proofs
of RH and of Schoenfeld's theorem. The axiom audit covers both.

This cutoff remains far beyond an exhaustive check. The proof uses
[weighted sieve estimates](docs/short-interval-sieve.md) throughout.
The larger counts, higher factor thresholds and divisor exclusions
below retain their own hypotheses.

### Groundwork for P₂ in every window

These modules give a conditional P₂ theorem on a finite range and
provide estimates for extending the argument to larger windows.

- [MertensAnchor](Legendre/MertensAnchor.lean) certifies in the kernel that
  `0.05061325 ≤ ∏_{p ≤ 2^16}(1 − 1/p) ≤ 0.05061326`. Assuming Schoenfeld's
  bound for ψ (the hypothesis `SchoenfeldPsi`, which `ExplicitMertens.schoenfeld`
  proves from the pinned RH proof), it carries the anchor to
  `0.5578 ≤ log z · ∏_{p ≤ z}(1 − 1/p) ≤ 0.5747` for every integer `z ≥ 2^16`
  (`Legendre.ExplicitMertens.mertens_third`). The upper half comes from Abel
  summation against `θ` (`ExplicitMertens.density_upper`).
- [IntegratedPsi](Legendre/P2/Primes/IntegratedPsi.lean) bounds the
  integrated Chebyshev error: `|∫₀ˣ (ψ(t) − t) dt| ≤ 0.052·x^(3/2)` for every
  real `x ≥ 2^25`, from Sutherland's explicit formula with kernel μ = 1 and
  the pinned RH proof (`Legendre.P2.Primes.integratedPsiBound`). Later
  estimates take the statement `IntegratedPsiBound` as a hypothesis and stay
  outside the RH layer. A second partial summation against it gives the
  explicit prime reciprocal sums below; the product estimates for the middle
  range of P₂ windows remain to be done.
- [IntervalMertens](Legendre/P2/Primes/IntervalMertens.lean) is that second
  partial summation. For 2^25 ≤ y ≤ x, the sum of Λ(n)/(n log n) over
  y < n ≤ x is within B(y) + B(x) of log log x − log log y, where
  B(u) = (log² u/(8π) + 0.31)/(√u log u)
  (`Legendre.P2.Primes.IntervalMertens.mangoldt_interval`). The prime
  reciprocal sum over (y, x] is at most that main term plus B(y) + B(x),
  and at least the main term minus B(y) + B(x) + 3/(√y log y)
  (`IntervalMertens.recip_upper`, `recip_lower`). Both endpoints enter only
  through differences, so no Mertens constant is needed. Per endpoint, B(u)
  is about a third of the Schoenfeld-based error (3 log u + 6)/(8π√u) used
  by `Legendre.P2.Ledger.recip_upper` (ratio 3.26 at 2^25, tending to 3).
  The hypotheses are `SchoenfeldPsi` and `IntegratedPsiBound`.
- [Tree](Legendre/P2/Tree) is a deterministic descending-prime sieve. Its
  lower and upper polynomials bound the indicator of having no prime factor
  in a descending prime list, pointwise and with each squarefree label used
  once (`Legendre.P2.Tree.pointwise`, `labels_nodup`). Replacing divisor
  counts by densities costs a right-endpoint sum against two decreasing
  profiles E and O (`Tree.euler_errors`). Lean checks 385 lower and 449
  upper interpolation entries for them, generated by
  [scripts/tree-profiles.py](scripts/tree-profiles.py). The packaged prices
  for cap c, level σ and log level ℓ are `Tree.lower_ledger_price` (assuming
  1.12077 ≤ c·ℓ·V, s₀ = 1.12077σ/(1.1266c) ≥ 2 and E(s₀) ≤ 1),
  `upper_ledger_price` (assuming 1.12077 ≤ c·ℓ·V ≤ 1.1266 and s₀ ≥ 1) and
  `short_upper_ledger_price` (assuming (σℓ/1.1266)·V ≤ 3), where V is the
  product of 1 − 1/p over the sieving primes. The bounds on V are not yet
  proved here.
- [P2](Legendre/P2) holds the Greaves weights, the Selberg Λ² sieve, Vaaler's
  approximation and interval arithmetic, ported from
  [legendre-almost-primes](third_party/legendre-almost-primes/README.md)
  (Apache-2.0). `Legendre.P2.Greaves.exists_in_window` turns a positive
  weighted sum over a window into an integer with at most two prime factors.
  Original modules sum floor errors over translates of one interval
  (`Legendre.P2.Shifts.shift_error`, `shifts_euler`,
  `Legendre.P2.Selberg.shift_selberg`), write the summed Greaves weight as
  sifted counts (`Legendre.P2.Greaves.sum_hstar`), turn a positive sum over
  translates in a square window into a P₂ (`exists_of_shifts`), and bound the
  charges of an outer prime by one Selberg square plus the underpaid marked
  primes (`Legendre.P2.Selberg.outer_square`, `Legendre.P2.Greaves.outer_charge`).
  The remainder of that square is bounded by its first moment, with the
  Möbius signs cancelling at the primes shared by two support elements
  (`Legendre.P2.Selberg.moment`, `outer_square_moment`). Restricting that
  support to primes below z costs at most G(R/p)/(p − 1) of the Gram sum per
  prime p ≥ z (`Legendre.P2.Selberg.gram_restricted`), and the full sum
  satisfies log R + 1.332 − 12·R^(−1/3) ≤ G(R) ≤ log R + 1.48
  (`Legendre.P2.Selberg.gram_bounds`, ported). The weight at a marked prime
  p satisfies 1 + λ_p ≥ 1 − p/(p − 1) · G(R/p, z)/G(R, z)
  (`Legendre.P2.Selberg.one_add_weight_prime`). The pair mass that the moment
  bound produces is at most a quadratic form over the divisors s of a
  modulus P in the masses of the squarefree u < R/s coprime to P
  (`Legendre.P2.Selberg.pairMass_le_classes`). For the modulus 210 each such
  mass F_j(x) is at most (8/35)·x^{j+1}/(j+1) times a product over the primes
  p < x above 7, plus an error of order x^j times another such product
  (`Legendre.P2.Selberg.classMass_zero_le`, `classMass_one_le`). For all x ≥ 0,
  F₀(x) ≤ (8/35)·1.072·x + (53/35)·G(x)² and
  F₁(x) ≤ (4/35)·1.04·x² + (102/35)·x·G(x)²
  (`Legendre.P2.Selberg.classMass_zero_large`, `classMass_one_large`).
  For the root and marked counts, the capacity-indexed sieve of the source
  (ported) bounds the summed sifted count of the multiples of d over S
  translates of an interval of length H ≤ 4S from both sides, for every d
  with 2^k·d ≤ 32H (`Legendre.P2.Capacity.sieve_lower`, `sieve_upper`). It
  has kernel-checked checkpoints for the primes below 52998
  (`Legendre.P2.Capacity.valid52998`). Applied to the ledger identity over S
  translates, it bounds the root and marked counts from below
  (`Legendre.P2.Ledger.root_lower`, `marked_lower`). It bounds the charges of
  an outer prime q from above through one Selberg square whose remainder is
  bounded by its pair masses and whose underpaid marked primes are priced by
  capacity upper bounds (`outer_square_upper`). For any t between z and the cut
  m(q) the marks in [t, m(q)) fold into the unmarked count, since at most one of
  them has a q-rough cofactor and it costs less than C_q
  (`Legendre.P2.Greaves.charge_le_trunc`). Capacity prices then bound the
  truncated charges (`outer_trunc_upper`). At t = z a period check for a wheel
  modulus M with primes below z bounds them by C_q·S·(φ(M)·(H/q + 1) + osc)/M
  (`outer_wheel`, `wcount_interval_le`). The bad-square penalties on an interval inside a
  square window cost at most w(p)·(H/p² + 1) for each prime p < T, plus W·B/T²
  for all larger primes together, since each quotient m/p² then comes from one
  prime only (`Legendre.P2.Greaves.Params.penalty_sum_le_split`). For the
  sums over outer primes, Σ_{y < q ≤ x} 1/q lies within E₂(y) + 1/y below and
  −log(1 − E(y) − 1/y) above log log x − log log y for y ≥ 2^16, under the
  `SchoenfeldPsi` hypothesis that the pinned RH proof discharges
  (`Legendre.P2.Ledger.recip_lower`, `recip_upper`). Below 2^16 the sums are
  kernel-computable block by block (`recip_block`).
  Lower bounds for the root and marked counts that exceed upper bounds for the
  outer charges and the penalties, all summed over the translates, give a P₂
  in the window (`Legendre.P2.Ledger.p2_of_ledger`). A rational evaluator
  checks marked counts, capacity and wheel prices, and Selberg squares with
  support below z (`Legendre.P2.Ledger.slab_sound`). The consecutive slabs
  generated by [scripts/slabs.py](scripts/slabs.py) give a P₂ in every strict
  square window for **2^20 ≤ n ≤ 877199251318** under `SchoenfeldPsi` and
  `IntegratedPsiBound` (`Legendre.P2.Ledger.p2_slabs_extended`). Above 2^16 the
  extension prices changes in cell heights against shared suffix reciprocal sums.
  It uses the tighter interval reciprocal bounds above 2^25, Selberg radii through
  384, wheels through 510510, and a smaller bound for the large-prime tail of
  the square penalty. The first slab (`p2_slab28`) ends at
  1202605 and has margin above 0.212·H/log D per translate. For the
  Selberg squares, the full Gram sum G(R) over the squarefree d
  < R has kernel-checked enclosures of width at most 2.7·10⁻¹⁰ at 88 radii
  through 2^18 (`Legendre.P2.Selberg.gramScaled_bounds`, `gramScaled_lower`,
  `gramScaled_upper`).

### Stronger counts and exclusions at larger indices

Put `t = ⌊log₂ n⌋`. Unless a higher threshold is specified, the results in
this section hold for **every `t ≥ 10¹⁰`**, equivalently `n ≥ 2^(10¹⁰)`.
This is a theoretical bound, far beyond the finite certificates. Write
`Pⱼ` for an integer with **at most** `j` prime factors, counted with
multiplicity.

- [Two](Legendre/Two.lean) (`many_squarefree_P2`):
  every open square window contains at least
  **`4n / (7t)` squarefree P₂s**. These are primes or products of two
  distinct primes, with all factors above `n^(1/3)`. None has a divisor
  in `(n/C,Cn]`, where `C = 2^⌊t/10000⌋` and `C^10001 > n`.
- Every `(a,a+x]` in the open window with `x ≥ n` contains at least
  **`2x/(7t)`** such P₂s, with the exclusion radius adjusted to
  `2^⌊xt/(20000n)⌋` (`many_segment_P2`). In particular this applies
  separately to both halves.
  [ShortTwo](Legendre/ShortTwo.lean) raises the factor floor: at least
  **`x/(166t)`** squarefree P₂s have **every prime factor above
  `n^(444500/1000001)`**, with no divisor in `(n/D,Dn]` for
  `D = 2^⌊xt/(3052012n)⌋`. This gives **`n/(83t)`** in the full window.
  The wider original exclusion gives `x/(739t)` at the same floor
  or `x/(29t)` at `433400/1000001` (`high_separated_P2`).
- [Quarter](Legendre/Quarter.lean) (`quarter_segment_P2`) lowers the
  factor floor to **`n^(1/4)`** and gives at least **`x/(2t)`**
  separated squarefree P₂s for every `x ≥ n`, hence at least `n/t` in
  the full window. At the same threshold `t ≥ 10¹⁰`, at least
  `n/(440t)` of these full-window labels are prime or split as `pq`
  with `p < n^(22/23)` and `q > n^(24/23)`. With exponents `23/24` and
  `25/24` the count rises to `n/(23t)` (`quarter_power_split`).
- For **`t ≥ 11·10⁹`**, even a subinterval of length **`8x ≥ n^(24/25)`**
  contains at least `x/(111t)` squarefree P₂s, with all prime factors
  above `n^(5/16)` (`class_squarefree_P2` at `q = 1`). Lengths at least
  `n^(31/32)`, `n^(59/60)` and `n^(99/100)` improve the respective counts
  to `x/(12t)`, `x/(6t)` and `x/(5t)`.
- [Two](Legendre/Two.lean) also permits simultaneous avoidance of prime
  families `P,Q,R` up to `n^(3/4), n^(31/75), n/C`, respectively.
  The full-window count is at least `2n(2t−46L(P)−25L(Q)−80L(R))/(7t²)`,
  where `L(S) = ∑_{p∈S} ⌊log₂ p⌋/p` (`avoiding_squarefree_P2`).
  [AnyMask](Legendre/AnyMask.lean) skips primes already excluded for free.
- [Coprime](Legendre/Coprime.lean) (`high_coprime_P2`):
  more than **`n^(444500/1000001)/913` pairwise coprime** squarefree P₂s have
  every prime factor above `n^(444500/1000001)` and avoid the band with radius
  `D = 2^⌊t/1526006⌋`. At floor `n^(433400/1000001)` and the wider radius
  `C = 2^⌊t/10000⌋`, the count exceeds `2n^(433400/1000001)/319`.
- [PrimeClusters](Legendre/PrimeClusters.lean) (`prime_or_clusters`):
  either the window has at least `n/(166t)` primes, or more than
  `n^(444500/1000001)/3652` disjoint quotient intervals each contain
  many primes.
  These are intervals for the cofactor, not additional primes in the
  original window. The wider-radius alternative uses `n/(29t)` and
  `n^(433400/1000001)/638`, respectively.
- [MultiscaleCofactors](Legendre/PrimeWindows/MultiscaleCofactors.lean)
  (`primes_or_multiscale_cofactors`): for `t = ⌊log₂ n⌋ ≥ 11·10¹²`, every
  slice `(a,a+x]` inside the open square window with `x ≥ n` contains at
  least `x/(100t)` primes, **or** there are more than `t/4300` dyadic
  scales `(2^j,2^(j+1)]` with at least `2^j/(400t)` distinct primes `p`
  each. Each such `p` lies between `n^(9/50)` and `n^(9/10)` and has at least
  `x/(100pt)` primes `q > n^(11/10)` in `(a/p,(a+x)/p]`. These quotient
  intervals are pairwise disjoint; their primes are cofactors of semiprimes,
  not primes in the original slice. This refines the cofactor alternative
  across scales and is not a proof of Legendre or a shorter P₂ interval record.
- [Balanced](Legendre/Balanced.lean) (`avoiding_shells_P2`):
  choose **any** set of at most `t / 192` indices `0 ≤ j ≤ t`.
  At least `2n/(7t)` of the same P₂s avoid every prime in all the
  chosen bins `(2^j, 2^(j+1)]`.
- [PowerSplit](Legendre/PowerSplit.lean) (`power_split`) controls the
  least factor, largest factor, count and coprimality **simultaneously**.
  Take rational `α ≥ 1/3`, `δ ≥ 0`, `F > 0` with
  `7F + 50(α − 1/3) + 160·max(δ − 1/10000, 0) < 4`.
  Once `t` reaches the explicit `splitThreshold`, at least `Fn/t` of
  the same P₂s are prime or split as `pq` with
  `n^α < p < n^(1−δ)` and `q > n^(1+δ)`. More than `F n^α/11` of
  these labels can be chosen pairwise coprime. For example, at
  `t ≥ 10¹⁰` the choices `(α, δ, F) = (2/5, 1/300, 1/47)`,
  `(41/100, 1/1000, 1/309)` and `(1/3, 1/40, 1/500)` all work.

The other bounds also control subintervals and residue classes.
For a reduced class `r mod q` with `q > 0`, consider an
interval `(a, a + xq]` inside the open square window. It contains exactly
`x` positions in that class. The bounds below are uniform in the starting
point, modulus and residue for `t ≥ 10¹⁰` unless otherwise specified.

- [ClassTwo](Legendre/ClassTwo.lean) (`class_squarefree_P2`):
  for `t ≥ 11 · 10⁹` and **`n^24 ≤ (8x)^25`**, at least
  `xq / (111 t φ(q))` positions are squarefree P₂s with every prime
  divisor above `n^(5/16)`. There is no separate modulus cost in the
  length test. Lowering the floor to `n^(47/200)` multiplies this count
  guarantee by 14 (`dense_class_P2`).
  In particular, if **`q^25 ≤ n`**, each reduced class in the full
  square window contains at least `n / (56 t φ(q))` or `n / (4 t φ(q))`
  at the respective floors (`residue_squarefree_P2`, `dense_residue_P2`).
  Here `φ` is Euler’s totient function.
- [Richert](Legendre/Richert.lean) (`short_squarefree_P3_mod`):
  if `n^5 ≤ x^7`, at least `x / (16 ⌊log₂ x⌋)` positions are squarefree
  P₃s whose prime divisors all exceed `n^(10/69)`. In particular, for every
  `q^7 ≤ n^2`, each reduced class in the **full** square window contains
  at least `n / (16 q ⌊log₂(2n)⌋)` such numbers (`residue_squarefree_P3`).
- [Unbalanced](Legendre/Unbalanced.lean) (`large_factor_P3_mod`):
  if `n^13 ≤ x^14`, at least `x / (6 ⌊log₂ x⌋)` positions are squarefree
  P₃s with all prime factors above `n^(1/11)` and **one above `x^(33/34)`**.
- The second [Unbalanced](Legendre/Unbalanced.lean) bound
  (`sparse_factor_P3_mod`) requires only `n^11 ≤ x^14`. At least
  `x / (12 ⌊log₂ x⌋)` positions are squarefree P₃s with all prime factors
  above `n^(1/8)` and **at most one at or below `x^(4/5)`**.
  Thus if there are three prime factors then two exceed `x^(4/5)`.
  Each bound applies with `x = n` to either half of a square window.
- [Four](Legendre/Four.lean) (`many_squarefree_four`):
  if `n^99 ≤ x^100`, at least `x / (6 ⌊log₂ n⌋)` positions are squarefree
  P₄s whose prime divisors all exceed `n^(31/65)`. This requires more
  positions but gives a substantially larger least prime factor.

These results neither produce a prime in every window nor extend the
finite verification range. See the [sieve proof guide](docs/short-interval-sieve.md)
for the shared estimates and the distinction from published work.
