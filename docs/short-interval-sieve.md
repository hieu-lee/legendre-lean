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

## Counts in sufficiently large windows

### Whole-window P₂ count

[`Legendre.Two.many_squarefree_P2`](../Legendre/Two.lean) states that there
is a threshold `N` such that, for every `n ≥ N`, at least
`n / (6 ⌊log₂ n⌋)` integers in `(n², (n+1)²)` are squarefree, have at most
two prime factors counted with multiplicity, and have least prime factor
`p` satisfying `p³ > n`. The two-factor case is allowed. No assertion is
made that the threshold meets the finite certificates.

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
4. Choose `k = ⌊t/10000⌋` so that, for large `n`, the window is below
   `2^(20002k)`. Write `M = 2n V(3334k)`, with `V` as below.
   [P2Base](../Legendre/P2Base.lean) bounds the count after sieving and
   the cost of excluding further primes, for a range of cutoffs.
   [Buchstab](../Legendre/Buchstab.lean) starts at `2^(1996k)` and raises
   the cutoff in 64 steps to `2^(3334k)`. For each newly excluded set of
   primes with reciprocal sum `r`, the old Euler product is at least
   `1+r` times the new one. Comparing the counts at this new scale leaves
   at least `0.9042 M` squarefree candidates.
5. [P2Weights](../Legendre/P2Weights.lean) and [ShellSplit](../Legendre/ShellSplit.lean)
   sum 64 rational bounds. Charging each remaining prime divisor
   `max(9370k − ⌊log₂ p⌋, 0)` costs in total at most `(7457/10000)·9370k M`.
   Every candidate with three or more prime factors costs at least
   `(3·9370 − 20002)k = 8108k`.
6. [Separation](../Legendre/Separation.lean) removes all candidates with
   an integer divisor in `(n/C, Cn]`, where `C = 2^⌊t / 42500⌋`. This costs
   at most `M/800`. A central divisor forces a factorization
   `n² < dq ≤ n² + 2n` with `n/C < d ≤ n`. The two factors inherit the
   candidate's roughness. [PairSieve](../Legendre/PairSieve.lean) bounds
   their joint count using the product of two squared Selberg scores.
   A [fourfold lcm estimate](../Legendre/LcmMoment.lean) controls the
   accumulated divisor errors, and [HyperbolaStrip](../Legendre/HyperbolaStrip.lean)
   estimates the joint divisibility counts by bounding both endpoint
   errors. The resulting [dyadic bounds](../Legendre/HyperbolaCount.lean)
   sum over the [central band](../Legendre/Band.lean). The radius satisfies
   `C^42501 > n` for sufficiently large `n`.
7. One may simultaneously exclude a finite set `P` of primes up to
   `n^(3/4)`. Write `L = ∑_{p∈P} ⌊log₂ p⌋/p`. The bound from
   [Two](../Legendre/Two.lean) is `n(t−70L)/(6t²)` remaining squarefree
   P₂s. The proof charges each occurrence of a forbidden factor `p` an
   additional `(5/6)⌊log₂ p⌋`, so a candidate with such a factor pays
   at least `8108k` including its original charge. Taking `P` empty
   recovers the full count. Choosing all primes in `(2^l, 2^u]` with
   `0 ≤ l ≤ u`, `4u ≤ 3t`, and `142(u−l) ≤ t` leaves at least `n/(12t)`.

#### Prescribed prime factors and pairwise coprime values

[AnyMask](../Legendre/AnyMask.lean) allows **any** family of primes up
to `Cn`. Factors with `p³ ≤ n` or `Cp > n` cost nothing, by the
least-factor cutoff and the central exclusion. For the other factors let
`L` be the log mass of those with `p⁴ ≤ n³` and let
`U = ∑ 1/(p(t−⌊log₂ p⌋))` over the rest. The lower bound becomes
`n(t−70L−35t²U)/(6t²)`.

[Coprime](../Legendre/Coprime.lean) uses the lower band to raise the
least-factor threshold. For positive integers `a,b,c` with `b ≤ 3a`
and `c(73b−210a) > 18b`, at least `n/(ct)` of these squarefree P₂s
have least prime factor above `n^(a/b)` in every sufficiently large
window. The [cofactor bound](../Legendre/FactorHits.lean) limits the
number of candidates lost when we select one and delete all others
sharing a factor. This gives a pairwise coprime subfamily of size
strictly greater than `n^(a/b)/(22c)`. For example, take
`(a,b,c) = (347,1000,139)`.

#### Arbitrary dyadic exclusions and factor separation

[Balanced](../Legendre/Balanced.lean) prices a dyadic bin
`(2^j, 2^(j+1)]` by counting the labels divisible by any prime in
that bin. The proof of `square_strip` does not require squarefreeness
or a bound on the number of factors. For `t ≥ 16,000,000` and `j ≤ t`,
at most `230 n / t²` labels in the window with least prime factor above
`n^(2/7)` meet the bin.

- For `215 j ≤ 201 t`, put `L = min(⌊t/2⌋, t−j)`. The
  [cofactor bound](../Legendre/FactorHits.lean) charges at most
  `35n/(6Lp)` labels to each prime `p`. The logarithmic mass
  of the bin is at most `12/5`, giving `14 n / (j L)` whenever
  the bin contributes.
- For larger `j`, the [two-coordinate bound](../Legendre/Band.lean)
  with sieve depth `16 ⌊j/132⌋` and parameter `135 ⌊j/132⌋`
  gives at most `201 n / j²` labels. It even counts arbitrary
  integer divisors in that bin.

The union bound in `shell_deletion` still applies after any prior
prime exclusions. With no prior exclusions, any `J` with
`2760 |J| ≤ t` leaves at least `n/(12t)` squarefree P₂s satisfying
the original roughness and separation conditions. Taking the bins
nearest the top yields [PowerSplit](../Legendre/PowerSplit.lean):
for fixed positive integers `a,b` satisfying `1/b + 202/a < 1/6`,
at least `n/(bt)` such labels in each sufficiently late window are
prime or split as `pq` with `p < n^(1−1/a)` and `q > n^(1+1/a)`.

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
The upper endpoint is strictly below `(n + 1)²`. A single threshold for
`n` works for every admissible choice of the other parameters. No claim is
made that the project's finite checks reach this threshold.

### Shared inputs

1. [LinearSieve](../Legendre/LinearSieve.lean) proves two-sided counts for
   every finite set of sieving primes up to `2^k`. Deleting a prime reverses
   the sign of the discrepancy in the quotient interval. The upper and
   lower estimates therefore have separate error bounds. The kernel checks
   the rational coefficients and their recurrence in
   [LinearProfile](../Legendre/LinearProfile.lean); they are not a table
   of tested square windows. The [Euler-product comparison](../Legendre/LogRatio.lean)
   uses a single simultaneous [factorial charge](../Legendre/FactorShell.lean)
   across the primes in each shell. Averaging forty truncated primorials
   bounds the rounding cost by `7/5`.
2. [Mertens](../Legendre/Mertens.lean) proves
   `1 ≤ (139/100) k V(k)` for `k ≥ 10^9`, where
   `V(k) = ∏_{p ≤ 2^k} (1 − 1/p)` over primes. The proof bounds a weighted
   sum over smooth integers by a harmonic sum; it does not use a prime
   number theorem.
3. [AdaptiveClass](../Legendre/AdaptiveClass.lean) uses one Chinese
   remainder translation for all divisibility tests. This keeps the same
   candidates throughout the proof. A prime dividing `q` cannot divide any
   candidate in the reduced class.

### The P₃ count

For `n^8 ≤ x^11`, [Richert](../Legendre/Richert.lean) chooses a scale
`k` so that `202k ≤ ⌊log₂ x⌋` and `n < 2^(278k)`, with room for the
fixed overhead of the sieve. Write `M = x V(40k)`. After the
[repeated-factor estimate](../Legendre/APLoss.lean), at least `0.997 M`
squarefree candidates remain. All their prime factors exceed `2^(40k)`.

A factor `p` costs `max(195k − ⌊log₂ p⌋, 0)`. On any candidate with four
or more factors, their [total cost](../Legendre/WeightedLabels.lean) is
at least `(4 · 195 − 2 · 278) k = 224k`. The [31 nested bounds](../Legendre/SliceCost.lean)
on cofactor counts and [summation by parts](../Legendre/WeightedShell.lean)
give an upper bound `195 · (283/250) k M` for the total cost across all
candidates. Subtracting the four-or-more-factor count leaves at least
`M / 87` squarefree P₃s, hence at least `x / (24 ⌊log₂ x⌋)`.

### Two bounds on the large prime factors of a P₃

[Unbalanced](../Legendre/Unbalanced.lean) gives each prime up to a cutoff
unit cost. In a band `2^L < p ≤ 2^U`, put `t = ⌊log₂ p⌋`. The inequality
`L U ≤ (L + U − t)t` and the [log-mass bound](../Legendre/FactorShell.lean)
summed over intermediate exponents give a trapezoid bound on reciprocal
mass. Multiplying each band's cost by its own quotient-sieve bound and
summing gives two kernel-checked price certificates:

- For `n^15 ≤ x^16`, use `409k ≤ ⌊log₂ x⌋`, `n < 2^(437k)`, cutoff
  `2^(397k)` and fewer than three charged factors. At least `M/90`
  candidates qualify. Two charged factors cannot reach `n²` alone,
  so one prime exceeds the cutoff and hence `x^(33/34)`. Four factors
  would force at least two uncharged primes, giving a product above
  `2^((2 · 397 + 2 · 40)k) = 2^(874k)`, outside the window.
- For `n^11 ≤ x^14`, use `251k ≤ ⌊log₂ x⌋`, `n < 2^(320k)`, cutoff
  `2^(201k)` and fewer than two charged factors. At least `M/220`
  candidates qualify. Four factors would force three uncharged primes,
  giving a product above `2^((3 · 201 + 40)k) = 2^(643k)`. Thus at most
  three factors occur, with at most one at or below `x^(4/5)`.

These are separate counts, not a simultaneous assertion about the same
integers. They trade the shorter intervals and stronger least-factor bound
of the Richert theorem for control over the largest prime factors.

### The P₄ count

For `n^99 ≤ x^100`, [Four](../Legendre/Four.lean) uses the lower estimate
at step 83 of the signed sieve. This allows a cutoff above `n^(10/21)`.
It bounds repeated factors by projecting to their cofactors across the
whole square window, and proves a count of at least `x / (20 ⌊log₂ n⌋)`.

The logarithmic weights are related to [Campbell's work](https://arxiv.org/abs/2603.10356v2).
The local proofs use no theorem from that paper. These are almost-prime
results, not a proof of Legendre's conjecture or a claim of priority.
