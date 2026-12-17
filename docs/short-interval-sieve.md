# Sieve proof guide

## All indices

[`Legendre.Triple.squarefree_P3`](../Legendre/UniformThree.lean) proves that
every open square window with `n ≥ 1` contains a squarefree integer with
at most **three** prime factors, all greater than `n^(1/8)`. A product of
two or three distinct primes is allowed. The small cases reuse the
existing prime certificates through `n = 65,536`.

The accompanying theorem `Legendre.Triple.many_squarefree_P3` bounds
the count from below by `n / (8 ⌊log₂ n⌋)` for every `n ≥ 65,536`.

To prove the count, discard multiples of primes up to `2^k` and remove
labels divisible by a repeated prime. [TripleSieve](../Legendre/TripleSieve.lean)
bounds the latter loss by counting odd bases and projecting large square
divisors onto their cofactors. A surviving prime divisor `p` incurs
the cost `max(0, b − ⌊log₂ p⌋)`. Four or more distinct factors would
force the charge to be at least `4b − 2(e + 1)` when `n < 2^(e+1)`.

[SignedSieve](../Legendre/SignedSieve.lean) controls both the original
interval and its cofactor intervals. At each prime the local scale
changes in proportion to the Euler product. The common starting scale
is `7(k−1)/5`; the finite Euler product estimates in
[SmallEuler](../Legendre/SmallEuler.lean) fix its normalization. The signed error estimates
in [SignedProfile](../Legendre/SignedProfile.lean) compare the upper
error of one interval with the lower error of its child and conversely.
There are two ways to aggregate these bounds:

- For `16 ≤ ⌊log₂ n⌋ < 320`, [TripleBlocks](../Legendre/TripleBlocks.lean)
  checks 64 inequalities on **ranges of binary lengths**, not individual
  windows. [TripleChild](../Legendre/TripleChild.lean) chooses the cheaper
  available upper bound from a small wheel and the signed estimate.
  [TripleAbel](../Legendre/TripleAbel.lean) charges each increase of the
  running maximum to all remaining prime shells together.
- For `t = ⌊log₂ n⌋ ≥ 320`, set `l = ⌊t/8⌋`, `k = l+1`, and `b = t`.
  [TripleCharge](../Legendre/TripleCharge.lean) uses a two-piece linear
  majorant. [TripleBudget](../Legendre/TripleBudget.lean) pays the two
  resulting shell sums using the logarithmic mass bound with endpoint
  error `7/5`; no finite upper limit on `t` is needed.

Both comparisons leave a positive margin below the four-factor threshold.
Dividing the total charge by that threshold bounds the number of labels
with four or more factors. Subtracting them gives the explicit count above.
[SharpWindow](../Legendre/SharpWindow.lean) separately counts squarefree
survivors at any admissible dyadic cutoff, starting at index 32,768.

## Counts with an explicit cutoff

### Whole-window P₂ count

[`Legendre.Two.many_squarefree_P2`](../Legendre/Two.lean) states that
for every `n` with `t = ⌊log₂ n⌋ ≥ 10¹⁰`, at least `n / (4t)` integers in
`(n², (n+1)²)` are squarefree, have at most two prime factors counted with
multiplicity, and have least prime factor `p` satisfying `p³ > n`. The two-factor
case is allowed. The cutoff is far beyond the finite certificates.

The extra input compared with the translated sieve is a bound for
**aggregated quotient errors**. For a finite set of labels `P`, coefficients
`|w(p)| ≤ 1`, and `t = ⌊log₂ n⌋`, the [divisor remainder](../Legendre/Distribution.lean)
bounds
```text
∑_{d ≤ 2^v} |∑_{p ∈ P} w(p) (⌊(n² + 2n)/(pd)⌋ − ⌊n²/(pd)⌋ − 2n/(pd))|
    ≤ n / t⁵.
```
Here `P ⊆ (1, 2^u]`, and the bound holds under the explicit dyadic
constraints in [Dyadic](../Legendre/Dyadic.lean). In particular the
absolute values are **outside** the sum over labels. This permits a
cofactor-divisor level exceeding the length of one quotient interval.

1. [AggregateError](../Legendre/AggregateError.lean) chooses a single
   sign per divisor, common to every label and both endpoints.
   [Fejer](../Legendre/Fejer.lean) and [Saw](../Legendre/Saw.lean) bound the
   resulting centered fractional parts by finite weighted Fourier sums.
2. On `U < p ≤ 2U`, `V < d ≤ 2V`, the [bilinear estimate](../Legendre/Bilinear.lean)
   groups the frequency and denominator **together** by their ratio `h/d`.
   Fine bins of width `1/(4V²)` detect exact equality of ratios. The
   [collision bound](../Legendre/Collision.lean) counts these coincidences:
   for `1 ≤ h ≤ H` the total multiplicity squared is at most `4HV H_H`,
   where `H_H = 1 + 1/2 + ⋯ + 1/H`. Each coarse bin joins `F²` fine bins.
   Cauchy–Schwarz then leaves a single interval for each pair of labels.
   For unequal ratios in one bin, [Kusmin–Landau](../Legendre/KusminLandau.lean)
   and the [second derivative bound](../Legendre/Reciprocal.lean) together
   give a correlation bound `48U/F²`. Under `F² ≤ V`, `UV²F² ≤ Y` and
   `YF⁶ ≤ U³V²`, the sum of absolute bilinear waves up to any frequency
   `H ≥ 1` is at most `32UVH H_H/F`. The Fejér argument uses these
   **prefix sums** directly by discrete summation by parts.
3. [DivisorSieve](../Legendre/DivisorSieve.lean) carries the aggregate
   error through the signed sieve. At each split, the two children use
   disjoint sets of divisor labels. Thus an error is not paid twice.
4. Choose `k = ⌊t/10000⌋` so that the window is below
   `2^(20002k)`. Write `M = 2n V(3334k)`, with `V` as below.
   [P2Base](../Legendre/P2Base.lean) bounds the count after sieving and
   the cost of excluding further primes, for a range of cutoffs.
   [Buchstab](../Legendre/Buchstab.lean) starts at `2^(1863k)` and raises
   the cutoff in 80 steps to `2^(3334k)`. For each newly excluded set of
   primes with reciprocal sum `r`, the old Euler product is at least
   `1+r+r²/2` times the new one. Comparing the counts at this new scale leaves
   at least `0.91398 M` squarefree candidates.
5. [P2Weights](../Legendre/P2Weights.lean) and [ShellSplit](../Legendre/ShellSplit.lean)
   sum 80 rational bounds. Charging each remaining prime divisor
   `max(9370k − ⌊log₂ p⌋, 0)` costs in total at most `(73767/100000)·9370k M`.
   Every candidate with three or more prime factors costs at least
   `(3·9370 − 20002)k = 8108k`.
6. [Separation](../Legendre/Separation.lean) removes all candidates with
   an integer divisor in `(n/C, Cn]`, where `C = 2^⌊t / 10000⌋`. This costs
   at most `M/425`. A central divisor forces a factorization
   `n² < dq ≤ n² + 2n` with `n/C < d ≤ n`. The two factors inherit the
   candidate's roughness. [PairSieve](../Legendre/PairSieve.lean) bounds
   their joint count using the product of two squared Selberg scores.
   A [fourfold lcm estimate](../Legendre/LcmMoment.lean) controls the
   accumulated divisor errors, and [HyperbolaStrip](../Legendre/HyperbolaStrip.lean)
   estimates the joint divisibility counts by bounding both endpoint
   errors. The resulting [dyadic bounds](../Legendre/HyperbolaCount.lean)
   are combined by the [staircase estimate](../Legendre/StairWindow.lean)
   below and summed over the [central band](../Legendre/Band.lean).
   The radius satisfies `C^10001 > n`.
7. [Two](../Legendre/Two.lean) allows two simultaneous finite sets of
   forbidden prime factors: `P` up to `n^(3/4)` and `Q` up to `n^(5/13)`.
   Write `L(S) = ∑_{p∈S} ⌊log₂ p⌋/p`. At least
   `n(t−48L(P)−21L(Q))/(4t²)` squarefree P₂s remain. For each factor
   in `P` or `Q`, multiply its rounded-down binary logarithm by `5/6`
   or `27/40`, respectively. This brings its total charge to at least
   `8108k`. The smaller factors permit a deeper cofactor sieve:
   193 steps instead of 104. With both sets empty we recover the full
   count. Excluding all primes in `(2^l, 2^u]` leaves at least `n/(8t)`
   candidates if `0 ≤ l ≤ u` and either `4u ≤ 3t, 97(u−l) ≤ t` or
   `13u ≤ 5t, 43(u−l) ≤ t`.

#### Prescribed prime factors and pairwise coprime values

[AnyMask](../Legendre/AnyMask.lean) allows **any** family of primes up
to `Cn`. Factors with `p³ ≤ n` or `Cp > n` cost nothing, by the
least-factor cutoff and the central exclusion. Of the remaining factors,
put those with `p¹³ ≤ n⁵` in `Q`, those with `p⁴ ≤ n³` and `n⁵ < p¹³` in
`P`, and sum `U = ∑ 1/(p(t−⌊log₂ p⌋))` over the rest. The lower bound
becomes `n(t−48L(P)−21L(Q)−(70/3)t²U)/(4t²)`.

[Coprime](../Legendre/Coprime.lean) uses the lower band to raise the
least-factor threshold. For positive integers `a,b,c` with `b ≤ 3a`
and `c(8b−21a) > 4b`, at least `n/(ct)` of these squarefree P₂s
have least prime factor above `n^(a/b)` whenever
`t ≥ max(10¹⁰, 2,000,000 + 1000bc)`. A prime dividing distinct
candidates divides their difference, so it is at most `2n`. The central
exclusion then forces it to be at most `n`, hence it must be their least
factor. The [cofactor bound](../Legendre/FactorHits.lean) limits the
number of candidates lost when we select one and delete all others
sharing that factor. This gives a pairwise coprime subfamily of size
strictly greater than `n^(a/b)/(11c)`. Examples are `(a,b,c) = (3,8,33)`,
`(19,50,201)`, and `(4,11,12)`.

#### Arbitrary dyadic exclusions and factor separation

[Balanced](../Legendre/Balanced.lean) prices a dyadic bin
`(2^j, 2^(j+1)]` by counting the labels divisible by any prime in
that bin. The proof of `square_strip` does not require squarefreeness
or a bound on the number of factors. For `t ≥ 16,000,000` and `j ≤ t`,
at most `93 n / t²` labels in the window with least prime factor above
`n^(2/7)` meet the bin.

- For `2j < t`, put `L = min(⌊11t/20⌋, t−j)`. The
  [cofactor bound](../Legendre/FactorHits.lean) charges at most
  `35n/(6Lp)` labels to each prime `p`. The logarithmic mass
  of the bin is at most `12/5`, giving `14 n / (j L)` whenever
  the bin contributes.
- For `2j ≥ t`, use [StairWindow](../Legendre/StairWindow.lean).
  Its estimate applies even to arbitrary integer divisors in that
  bin. For Selberg scores at cutoffs `D` and `E`, the mixed main
  term equals the diagonal mass at `min(D,E)`. This lets
  [Staircase](../Legendre/Staircase.lean) subtract successive first-coordinate
  scores: cross terms from distinct increments cancel in the main term.
  With `r = ⌊t/4100⌋`, the 1023 rectangles have logarithmic side
  lengths `ir` and `(1024−i)r`. Their union has triangular area
  `(1023·1024/2)r²`, while the product of the cutoffs never exceeds
  `2^(1024r)`. The proof controls every discrepancy term separately.

The union bound in `shell_deletion` still applies after any prior
prime exclusions. With no prior exclusions, any `J` with
`744 |J| ≤ t` leaves at least `n/(8t)` squarefree P₂s satisfying
the original roughness and separation conditions. Taking the bins
nearest the top yields [PowerSplit](../Legendre/PowerSplit.lean):
for fixed positive integers `a,b` satisfying
`1/b + 93·max(1/a − 1/10000, 0) < 1/4`, at least `n/(bt)`
such labels in each sufficiently late window are prime or split as
`pq` with `p < n^(1−1/a)` and `q > n^(1+1/a)`. The term
`1/10000` credits bins already excluded by the central band. More
precisely, set `d = ab·10000 − 372b·max(10000−a,0) − 4a·10000`.
The threshold is `t ≥ max(10¹⁰, ⌊1116ab·10000/d⌋ + 1)`.

For historical context on double sums of remainder terms see
[Iwaniec and Laborde (1981), §§1–3](https://doi.org/10.5802/aif.848).
The project proves its own finite estimates, not their shorter-interval
theorem. No external analytic result is imported as an assumption.

### Subintervals and reduced residue classes

The quantitative entry points are
[`Legendre.Richert.short_squarefree_P3_mod`](../Legendre/Richert.lean),
[`Legendre.Unbalanced.large_factor_P3_mod`](../Legendre/Unbalanced.lean),
[`Legendre.Unbalanced.sparse_factor_P3_mod`](../Legendre/Unbalanced.lean)
and [`Legendre.LinearSieve.many_squarefree_four`](../Legendre/Four.lean).
They use natural numbers `n, a, x, q, r` with

```text
n² ≤ a,  a + xq ≤ n² + 2n,  0 < q,  gcd(r,q) = 1.
```

All counts concern integers in `(a, a + xq]` congruent to `r mod q`.
The upper endpoint is strictly below `(n + 1)²`. The same threshold
`t ≥ 10¹⁰` works for every admissible choice of the other parameters.

### Shared inputs

1. [LinearSieve](../Legendre/LinearSieve.lean) proves two-sided counts for
   every finite set of sieving primes up to `2^k`. Deleting a prime reverses
   the sign of the discrepancy in the quotient interval. The upper and
   lower estimates therefore have separate error bounds. The kernel checks
   the rational coefficients and their recurrence in
   [LinearProfile](../Legendre/LinearProfile.lean); they are not a table
   of tested square windows. Each unit of logarithmic depth is divided
   into 80 steps. A bounded additive reserve pays for rounding the cutoffs,
   giving a fixed overhead of 1,000,000 binary digits. The
   [Euler-product comparison](../Legendre/LogRatio.lean)
   uses a single simultaneous [factorial charge](../Legendre/FactorShell.lean)
   across the primes in each shell. Averaging forty truncated primorials
   bounds the rounding cost by `7/5`.
2. [Mertens](../Legendre/Mertens.lean) proves
   `1 ≤ (139/100) k V(k)` for `k ≥ 800,000,000`, where
   `V(k) = ∏_{p ≤ 2^k} (1 − 1/p)` over primes. The proof bounds a weighted
   sum over smooth integers by a harmonic sum; it does not use a prime
   number theorem.
3. [AdaptiveClass](../Legendre/AdaptiveClass.lean) uses one Chinese
   remainder translation for all divisibility tests. This keeps the same
   candidates throughout the proof. A prime dividing `q` cannot divide any
   candidate in the reduced class.

### The P₃ count

For `n^13 ≤ x^18`, [Richert](../Legendre/Richert.lean) chooses a scale
`k` so that `202k ≤ ⌊log₂ x⌋` and `n < 2^(280k)`, with room for the
fixed overhead of the sieve. Write `M = x V(40k)`. After the
[repeated-factor estimate](../Legendre/APLoss.lean), at least `0.9981 M`
squarefree candidates remain. All their prime factors exceed `2^(40k)`.

A factor `p` costs `max(195k − ⌊log₂ p⌋, 0)`. On any candidate with four
or more factors, their [total cost](../Legendre/WeightedLabels.lean) is
at least `(4 · 195 − 2 · 280) k = 220k`. The [31 nested bounds](../Legendre/SliceCost.lean)
on cofactor counts and [summation by parts](../Legendre/WeightedShell.lean)
give an upper bound `195 · (4441/4000) k M` for the total cost across all
candidates. Subtracting the four-or-more-factor count leaves at least
`M / 72` squarefree P₃s, hence at least `x / (20 ⌊log₂ x⌋)`.

### Two bounds on the large prime factors of a P₃

[Unbalanced](../Legendre/Unbalanced.lean) gives each prime up to a cutoff
unit cost. In a band `2^L < p ≤ 2^U`, put `t = ⌊log₂ p⌋`. The inequality
`L U ≤ (L + U − t)t` and the [log-mass bound](../Legendre/FactorShell.lean)
summed over intermediate exponents give a trapezoid bound on reciprocal
mass. Multiplying each band's cost by its own quotient-sieve bound and
summing gives two kernel-checked price certificates:

- For `n^13 ≤ x^14`, use `376k ≤ ⌊log₂ x⌋`, `n < 2^(405k)`, cutoff
  `2^(365k)` and fewer than three charged factors. At least `M/48`
  candidates qualify. Two charged factors cannot reach `n²` alone,
  so one prime exceeds the cutoff and hence `x^(33/34)`. Four factors
  would force at least two uncharged primes, giving a product above
  `2^((2 · 365 + 2 · 40)k) = 2^(810k)`, outside the window.
- For `n^11 ≤ x^14`, use `251k ≤ ⌊log₂ x⌋`, `n < 2^(320k)`, cutoff
  `2^(201k)` and fewer than two charged factors. At least `M/68`
  candidates qualify. Four factors would force three uncharged primes,
  giving a product above `2^((3 · 201 + 40)k) = 2^(643k)`. Thus at most
  three factors occur, with at most one at or below `x^(4/5)`.

These are separate counts, not a simultaneous assertion about the same
integers. They trade the shorter intervals and stronger least-factor bound
of the Richert theorem for control over the largest prime factors.

### The P₄ count

For `n^99 ≤ x^100`, [Four](../Legendre/Four.lean) uses the lower estimate
at step 166 of the signed sieve. This allows a cutoff above `n^(31/65)`.
It bounds repeated factors by projecting to their cofactors across the
whole square window, and proves a count of at least `x / (7 ⌊log₂ n⌋)`.

The logarithmic weights are related to [Campbell's work](https://arxiv.org/abs/2603.10356v2).
The local proofs use no theorem from that paper. These are almost-prime
results, not a proof of Legendre's conjecture or a claim of priority.
