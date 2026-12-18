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

### A direct P₂ sieve from n = 2^1413

Write `t = ⌊log₂ n⌋`. For **every `t ≥ 1413`**, the theorem
[`Legendre.Two.early_segment_P2`](../Legendre/EarlyTwoRH.lean) gives at least
`x/(2106t)` squarefree P₂s in any `(a,a+x]` with `n² ≤ a`, `a+x ≤ n²+2n`
and `n ≤ x`. Each prime factor exceeds `n^(2/9)`. The full-window theorem
`early_squarefree_P2` gives at least `n/(1053t)` such integers. The cutoff
comes from the [Euler-scale sieve](#the-euler-scale-linear-sieve) with
Schoenfeld's Mertens product, whose level reserve on every slice is only
`⌊7k/1317⌋ + ⌈s/2560⌉` bits. [EarlyTwo](../Legendre/EarlyTwo.lean) proves the counts under
Schoenfeld's bound, and [Schoenfeld](../Legendre/Schoenfeld.lean) proves
that bound from the pinned Lean proof of RH. The constants are weak because
the schedule sits at the lowest index the slice certificates allow.

1. Set `k = ⌊1317t/1413⌋` and `l = ⌈336k/1317⌉`. Remove primes
   through `2^l` and write `M = x V(l)`, where `V(l) = ∏_{p ≤ 2^l} (1−1/p)`.
   The inequalities `2(t+1) ≤ 9l` and `t V(l) ≥ 2.7` hold throughout.
2. The lower count uses the interval form of the Euler-scale sieve,
   `EulerSieve.sift_profile_euler`, at precision `s = 1304` and level
   `⌊7k/1317⌋ + ⌈s/2560⌉ + ⌊ls/320⌋`. The window keeps `⌊k/40⌋` further
   bits, so the floor errors cost at most `M/200000`, which fits in the
   `1/2048` fee margin. Removing repeated factors leaves at least
   `0.981489 M` labels.
3. Charge a divisor prime `p` the positive part of `k − ⌊log₂ p⌋`.
   The 300 slices use edge exponents `⌈e_j k/1317⌉` with
   `e_j = 1317 − ⌊981j/300⌋`. Rounding up preserves the upper bounds
   on logarithms. Each slice uses the better orientation of the
   [bilinear estimate](../Legendre/Dyadic.lean) with its own sieve
   precision and its own frequency margin `h_j + ⌊(t−1413)/48⌋`, where
   `48 ≤ h_j ≤ 63`. Every Richert weight in slice `j` is at most
   `c_j = 1 − e_{j+1}/1317`, so dividing the weights by `c_j` before the
   bilinear estimate charges the slice only `c_j` times the remainder.
   The slices use the Euler-scale aggregate profile
   `EulerSieve.aggregate_profile_euler` at level
   `⌊7k/1317⌋ + ⌈s/2560⌉ + ⌊ls/320⌋`. The logarithmic reserve
   `(1/8)(1923/320)log(2l)` of that sieve stays below `7k/1317 − 2`
   (`euler_ready`). The bilinear
   estimate bounds the harmonic sum `H(2^f)` by `1 + f log 2`, using
   `log 2 < 0.6931471808`. The total charge is at most `0.83516 k M`.
   Run `python3 scripts/early_schedule.py` to regenerate the margins,
   precisions and logarithm bounds. Lean checks the exponential series,
   slice inequalities and combined price using exact rational arithmetic.
4. Any remaining label with at least three factors pays at least
   `3k − 2(t+1) ≥ 0.851064 k`. Thus at most `0.981313 M` labels can
   have three or more factors. The surplus is at least `M/5682`,
   which gives the claimed count.

These certificates bound sieve costs. They enumerate no square windows.
The comparison with [Iwaniec and Laborde, Theorem 2](https://doi.org/10.5802/aif.848)
is between different guarantees. Their result treats shorter intervals
for sufficiently large arguments. Here the threshold and count are explicit.

### The Euler-scale linear sieve

[EulerSieve](../Legendre/EulerSieve.lean) is the linear sieve of the
repository. It applies to any `EulerSieve.Family` whose empty-mask remainders below the budget are
covered by its loss. The theorem `EulerSieve.family_euler` gives

```text
(1 − E⁻(s))·M·V(P) − loss ≤ count ≤ (1 + E⁺(s))·M·V(P) + loss
```

for every prime mask `P ⊆ [2, 2^k]` with `k ≥ 16` and every precision
`s > 0`, provided the budget is at least `2^φ`, where
`φ = (c + κ)·s/320 + κ·(1923/320)·log(c/(4κ))`. The constants come from
an `EulerSieve.Scale`: every prime `p > 2^16` of the mask satisfies
`log₂ p ≤ c·∏_{p < q}(1−1/q) + κ`. `floorScale` has `c = k − 1` and
`κ = 17/5` unconditionally. `rhScale` has `c = k` and `κ = 1/8` under
Schoenfeld's bound for ψ.

- **One prime at a time.** Each step removes the largest prime `p`. The
  child `d·p` is charged the Euler scale left after `p` is removed. The
  precision then rises by the Euler ratio `p/(p−1)`, and every step
  follows from one integrated delay inequality for the
  [fee](../Legendre/EulerFee.lean): with `Ψ = w·E` piecewise linear,
  each unit cell satisfies `Ψ(n) − Ψ(n+1) ≥ (w(n+1) − w(n)) E_opp(n − 320 − 1/128)`.
  This holds for every prime, including 2, 3 and 5. No Rankin seed,
  batch truncation or crossing loss is needed.
- **Fee tables.** `python3 scripts/euler_fee.py` generates 2 × 2881 knots,
  rounds every increment up and checks every cell in exact arithmetic.
  The kernel re-checks them with linear walks: the table ends at 2880, the
  kernel checks every cell through 3200, and the geometric tail beyond is
  proved symbolically. The weight `w` is the precision
  up to the cap 1920 and grows by `1921/1920` per unit beyond it. At
  `s = 1333` the lower fee is `0.014766`, against `0.014874` for the old
  `fine_fee` and `0.014496` for the exact Rosser–Iwaniec function.
  `fee_margin` proves the new fee is at most `2047/2048` of `fine_fee` at
  every integer precision `s ≥ 2`, except for the lower fee below 640,
  where both equal one. So statements phrased with `fine_fee` carry over
  (`fee_le_fine`).
- **Small primes.** [EulerSmall](../Legendre/EulerSmall.lean) checks in the
  kernel that `16.01·∏_{p ≤ q ≤ 2^16}(1−1/q) ≥ log₂ p` for every prime
  `3 ≤ p ≤ 2^16`, and that it is at least `1/3` for `p = 2`. Below `2^16` the scale is renormalized exactly, so those
  primes cost no reserve.
- **Large primes.** Above `2^16`, `log₂ p` is at most the scale plus `κ`:
  `17/5` by `shell_ratio` for `floorScale`, `1/8` by `fit_large` for
  `rhScale`. The budget pays `κ` per unit of precision and keeps
  the logarithmic term for the growth of the precision past the cap
  ([EulerWeight](../Legendre/EulerWeight.lean)).
- **Explicit Mertens product.** [ExplicitMertens](../Legendre/ExplicitMertens.lean)
  derives `∏_{y<q≤x}(1−1/q) ≥ (log y/log x)(1 − E(y) − 1/y)` for
  `65536 ≤ y ≤ x` from Schoenfeld's bound
  `|ψ(x) − x| < √x log²x/(8π)`. Here `E(y) = (3 log y + 6)/(8π√y)`, and
  the proof uses Abel summation against `1/(t log t)`. It gives slack
  `1/8` for every prime above `2^16` (`fit_large`) and the switch scale
  `k·∏_{2^16<q≤2^k}(1−1/q) ≥ 15.885` (`boundary`).
  [EulerRH](../Legendre/EulerRH.lean) packages both as `rhScale`.

For the EarlyTwo slices the reserve of `rhScale` is 7 bits at k = 1317,
against 78 bits at k = 2150 for `floorScale` and 178 bits for the
Rankin-seeded reserve of the previous signed sieve.

[EulerProfile](../Legendre/EulerProfile.lean) gives the uniform profiles
used by the rest of the repository:

- `aggregate_profile` and `aggregate_profile_coprime` keep the absolute
  divisor remainder of [DivisorSieve](../Legendre/DivisorSieve.lean) at
  any level `D ≥ 2^sieveCost(k, s)`;
- `fine_profile` bounds every sifted interval of length
  `x ≥ 2^sieveCost(k, s)` with no error term. The floor errors of all
  divisors up to the level fit in the `1/2048` fee margin, using
  `fine_fee ≥ 10⁻⁵ (319/320)^(s−2560)` and `V(P) ≥ 1/(4k)`.

Here `sieveCost(k, s) = ⌊(k+6)s/320⌋ + 16⌊log₂ k⌋ + 40`. The previous
signed sieve needed `10⁶ + ⌊ks/320⌋` bits instead. Callers with a large
`k` spend at most `k` extra bits (`sieveCost_le`), and the cost of a
logarithm `log₂ k` is no longer bounded uniformly in `k`: the adaptive
progression bounds keep `k/10⁶` bits for it.

### Larger counts with a central divisor exclusion

Let `t = ⌊log₂ n⌋`. A squarefree P₂ is a prime or a product of two
distinct primes. For every `t ≥ 10¹⁰` and every `(a,a+x]` in the open
square window with `x ≥ n`, [Two](../Legendre/Two.lean) gives at least
`2x/(7t)` such integers. Each prime factor exceeds `n^(1/3)`. The full
window has `x = 2n`, so its count is at least `4n/(7t)`. Taking either
half, or any translate of the same length inside the window, gives
at least `2n/(7t)`.

[ClassTwo](../Legendre/ClassTwo.lean) at `q = 1` (first row) and
[ShortTwo](../Legendre/ShortTwo.lean) give separate density and
least-prime-factor tradeoffs, uniform in the starting point. Each row
describes a **single** family with both guarantees. The first four
require `t ≥ 11·10⁹`; the remaining rows require only `t ≥ 10¹⁰`.

| Width at least | Count at least | Every prime factor exceeds |
| --- | --- | --- |
| `n^(24/25)/8` | `x/(111t)` | `n^(5/16)` |
| `n^(31/32)` | `x/(12t)` | `n^(20/63)` |
| `n^(59/60)` | `x/(6t)` | `n^(13/40)` |
| `n^(99/100)` | `x/(5t)` | `n^(20/61)` |
| `n` | `x/(19t)` | `n^(429000/1000001)` |
| `n` | `x/(26t)` | `n^(433700/1000001)` |
| `n` | `x/(29t)` | `n^(435000/1000001)` |
| `n` | `x/(30t)` | `n^(435400/1000001)` |
| `n` | `x/(166t)` | `n^(444500/1000001)` |

#### Discrepancy on a segment

The extra input compared with the translated sieve is a bound for
**aggregated quotient errors**. For labels `P ⊆ (1,2^u]` and coefficients
`|w(p)| ≤ 1`, the [divisor remainder](../Legendre/Distribution.lean) bounds

```text
∑_{d ≤ 2^v} |∑_{p ∈ P} w(p) (⌊(a+x)/(pd)⌋ − ⌊a/(pd)⌋ − x/(pd))| ≤ x/t⁵.
```

The absolute values are **outside** the sum over labels. This permits a
cofactor-divisor level exceeding the length of one quotient interval.
Choose integers `r ≥ 0` and `k ≥ 800` so that `n ≤ x·2^r`,
`20000k + 3r ≤ 2t` and `t ≤ 11000k`. Put `m = k+r`. The bound applies if
`3u + 4v + 6m + 2 ≤ 4t` and `u + m ≤ t+1`, possibly after interchanging
`u` and `v`. The sieve uses `k ≥ 10⁶`.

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
   give a correlation bound `48U/F²`.

   [IntervalWave](../Legendre/IntervalWave.lean) compares the endpoints
   `X ≤ Y` before bounding low frequencies. Going from order `H` to
   `F` by successive doublings costs at most `64 UV C/F` per step,
   including the last partial doubling. Here `C ≥ √H_F` bounds the
   square root of the harmonic sum retained by Cauchy–Schwarz.
   Each full doubling increases the harmonic sum by at least `1/2`.
   Differentiating the order-`H` wave cancels the harmonic denominator
   in each sine coefficient. For `1 ≤ H ≤ F`, `F² ≤ VH`, `4UV²F² ≤ X`,
   `64YqF⁶ ≤ U³V²` and `256q²F⁴ ≤ U`, the discrepancy is bounded by
   `1024 A C H_F` when `UV/F ≤ A` and `(Y−X)H/F ≤ A`. The latter
   condition drops out at `H = 1` because the first wave vanishes.
   Here `q = 1` for ordinary intervals and `q` is the progression modulus
   otherwise.

   [Dyadic](../Legendre/Dyadic.lean) sets `U = 2^i` and `V = 2^j`.
   In the orientation with `i < u` and `j < v`, put `a = u−1−i`,
   `b = v−1−j` and take
   `g = min(h−9+⌊a/2⌋+⌊b/2⌋, h+⌊a/2⌋)`.
   The oscillatory boxes use `H = 2^max(0,i+j+r−t)`,
   `F = 2^(i+j+g+r−t)` and `A = (Y−X)/2^g`.
   This works when `3u+4v+6(h−9)+6r+4 ≤ 4t` and `u+2h+r ≤ t+1`.
   For `t ≥ 180` the harmonic sum `H_F` is at most `7(t+1)/40`, since
   `H_N ≤ 1 + log N` and `log 2 < 0.6931471808`. With
   `c = 1 + ⌊429/⌊√(t+1)⌋⌋`, we can take `C = (t+1)c/1024`.
   Geometric summation gives a total at most
   `7c(t+2049)(t+1)² x/(10·2^h)`. The large-index schedule takes
   `h = ⌊k/3⌋−1`. The early sieve uses the separate margins above.
3. [DivisorSieve](../Legendre/DivisorSieve.lean) carries the aggregate
   error through the signed sieve. At each split, the two children use
   disjoint sets of divisor labels. Thus an error is not paid twice.

#### Raising the cutoff and bounding the cost of composites

For `x ≥ n`, use `r = 0` and `k = ⌊t/10000⌋`. Shorter intervals use
`r = ⌊t/d⌋+1` when `x^d ≥ n^(d−1)` and `k = ⌊(2t−3r)/20000⌋`.
[P2Base](../Legendre/P2Base.lean) estimates both the initial sifted
count and the cost of removing additional prime factors. Write
`V(l) = ∏_{p ≤ 2^l} (1−1/p)` over primes, and `M = x V(zk)`.
[Buchstab](../Legendre/Buchstab.lean) raises the cutoff from
`2^(yk)` to `2^(zk)` in 150 steps for the high cutoff and 70 steps
for the two other cutoffs. For each newly excluded set of primes
with reciprocal sum `s`, the old Euler product is at least `1+s+s²/2`
times the new one.

[P2Weights](../Legendre/P2Weights.lean) uses one proof with three sets of
70 rational coefficients. Charge each remaining prime divisor
`max(bk − ⌊log₂ p⌋,0)` via [ShellSplit](../Legendre/ShellSplit.lean).
The following bounds hold for the same squarefree candidates in each row.

| Initial y | Final z | b | Count at least | Total charge at most |
| ---: | ---: | ---: | ---: | ---: |
| 1843 | 3334 | 9998 | `0.95071 M` | `0.82579 bk M` |
| 1830 | 4287 | 9000 | `0.75617 M` | `0.56555 bk M` |
| 1784 | 2501 | 9998 | `0.99625 M` | `0.83554 bk M` |

Every candidate with three or more prime factors costs at least
`3bk − 2(t+1)`. For `x ≥ n` the three rows therefore charge at least
`9992k`, `6999.98k` and `9992k`, respectively. For smaller widths the
exact debit is handled by `short_profile` and `class_profile`.

The last 44 prices of the second row use
[Switched](../Legendre/Switched.lean). Moving the large prime onto the
divisor side leaves a shorter prime coordinate available to average.
Each combined divisor can be charged at most once per prime dividing it.
This gives the improved upper price `0.56555` for ordinary segments;
the general sample estimate retains the price `0.57623`.

[ShortTwo](../Legendre/ShortTwo.lean) raises the second cutoff from
`4287k` to `(4287+j)k` for `0 ≤ j ≤ 158`. A divisor in this range
already pays `9000k − ⌊log₂ p⌋`. A surcharge of `0.551 ⌊log₂ p⌋`
brings it to at least `6999.98k`. The aggregate estimate
`incidence_cost` uses `u ≤ 4445k`, `v = 7404k` and profile index 552.
Its multiplier is at most `2.070`. Subtraction and the Euler-product
lower bound give the rate `(203220−1141j)x/(3789000t)`.
The selected exponent `i/b` must satisfy `1/3 ≤ i/b ≤ 100(4287+j)/1000001`.
The five length-`n` rows use `j = 3,50,63,67,158`, respectively.
Each takes the largest allowed numerator for `b = 1000001` and that `j`.

#### Central divisors and forbidden factors

For `x ≥ n`, choose `10000 ≤ K ≤ 50000000` and set
`Cₓ = 2^⌊xt/(2Kn)⌋`. [Separation](../Legendre/Separation.lean)
removes candidates with an integer divisor in `(n/Cₓ,Cₓn]`.
The loss is at most `47x/(Kt)`. The first and third rows of the price
table use `K = 10000`: the cost is at most `M/425` and `M/630`,
respectively. The first count `2x/(7t)` already includes this exclusion;
the third leaves at least `x/(2t)` squarefree P₂s whose prime factors
exceed `n^(1/4)`, by [Quarter](../Legendre/Quarter.lean).

For the second row, `high_separated_P2` gives `x/(ct)` for any
`c` satisfying `3789000 K + 1141 j c K + 178083000 c ≤ 203220 c K`.
The five length-`n` rows also admit central divisor exclusions with
`K = 473692,405443,261185,376497,1526006`, respectively. For example,
the full window contains at least `n/(83t)` labels above the last
factor floor, avoiding every divisor in `(n/D,Dn]` with `D = 2^⌊t/1526006⌋`.
For the wider exclusion at `K = 10000`, the choices `j = 4,47,158`
give `c = 21,29,739` at floors `429100/1000001`, `433400/1000001`
and `444500/1000001`, respectively.

A central divisor forces a factorization `n² < dq ≤ n²+2n` with
`n/Cₓ < d ≤ n`. The two factors inherit the candidate's roughness.
[PairSieve](../Legendre/PairSieve.lean) bounds the joint count using the
product of two squared Selberg scores. A
[fourfold lcm estimate](../Legendre/LcmMoment.lean) controls accumulated
divisor errors and [HyperbolaStrip](../Legendre/HyperbolaStrip.lean)
estimates joint divisibility counts. The resulting
[dyadic bounds](../Legendre/HyperbolaCount.lean) are combined by the
[staircase estimate](../Legendre/StairWindow.lean) and summed over the
[central band](../Legendre/Band.lean). For `K = 10000` in the full window
`C = C₂ₙ = 2^⌊t/10000⌋` satisfies `C^10001 > n`.

For three finite prime families `P,Q,R`, let
`L(S) = ∑_{p∈S} ⌊log₂ p⌋/p`. Exclude primes in all three families.
In [Two](../Legendre/Two.lean), `avoiding_segment_P2` leaves at least

```text
x (2t − 46 L(P) − 25 L(Q) − 80 L(R)) / (7t²)
```

of the first-row P₂s, provided `p⁴ ≤ n³` on `P`, `p⁷⁵ ≤ n³¹` on `Q`
and `Cp ≤ n` on `R`. The proof uses the scale-specific upper bounds for
the three families. Smaller factors permit deeper cofactor sieving.
For the full window [AnyMask](../Legendre/AnyMask.lean) handles all primes
through `Cn`: primes with `p³ ≤ n` or `Cp > n` are already excluded,
and only the remaining factors incur a cost.

For the quarter-power floor, `avoiding_quarter_P2` instead gives
`x (t − 23 L(R)) / (2t²)` under the same restriction on `R`.
On the full window, choose `R` just below the excluded central band.
For rational `0 ≤ δ < 1` and `F > 0` with
`F + 23 max(δ − 1/10000, 0) < 1`, the result is at least `Fn/t` labels
that are prime or factor as `pq` with `n^(1/4) < p < n^(1−δ)` and
`q > n^(1+δ)`. The explicit onset is in `quarter_power_split`.
Both `(δ,F) = (1/23,1/440)` and `(1/24,1/23)` work for `t ≥ 10¹⁰`.

#### Pairwise coprime candidates

A prime dividing distinct candidates divides their difference, so it
is at most `2n`. The central exclusion forces it to be at most `n`,
hence it must be their least factor. The
[cofactor bound](../Legendre/FactorHits.lean) limits the number of
candidates lost when we select one and delete all others sharing that
factor. [Coprime](../Legendre/Coprime.lean) combines this estimate with
the higher least-factor floor.

For a high floor `n^(i/b)` and parameters as in `high_separated_P2`,
`high_coprime_P2` gives more than `2n^(i/b)/(11c)` pairwise coprime
labels. Examples are `2n^(433400/1000001)/319` at `K = 10000` and
`n^(444500/1000001)/913` at `K = 1526006`.

#### Prime-rich quotient intervals

[PrimeClusters](../Legendre/PrimeClusters.lean) uses the same schedule
for `i/b ≥ 13/30`. Put `C = 2^⌊t/K⌋`. Either at least `n/(ct)` primes
lie between the squares, or more than `n^(i/b)/(22c)` distinct primes
`p` with `n^(i/b) < p ≤ n/C` index disjoint intervals `(X, Y]`, where
`X = ⌊n²/p⌋`, `Y = ⌊(n²+2n)/p⌋` and `H = ⌊n/p⌋`. Each interval
contains at least `H/(2ct)` primes and has `Y−X ≤ 2H+2` and
`C ≤ H < X^((b−i)/(2b−i))`. The gap between intervals is at least
`2C(C−1)`. For `(i,b,j,c,K) = (444500,1000001,158,166,1526006)` this gives
at least `n/(166t)` primes or more than `n^(444500/1000001)/3652` disjoint
intervals with `H^1555502 < X^555501` and at least `H/(332t)` primes each.

Indeed, write each surviving composite as `pq` with `p` the least
prime factor. Three logarithmic ranges bound the reciprocal sum of
the sparse indices by `1`, so their quotient intervals account for at
most `n/(2ct)` labels. A pairwise coprime selection among labels from
the remaining intervals gives distinct `p`. The gap uses `Cp ≤ n`
and the spacing of distinct prime indices. This dichotomy does not
select the prime alternative.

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

The union bound in `shell_deletion` applies after any prior prime
exclusions. At `t ≥ 10¹⁰`, the weighted sieve instead allows a direct
estimate for a union of arbitrary bands `(2^l,2^u]` with `u ≤ t+1`:
`4nt ≤ 7t² G + 32n ∑ (5(u−l)+7)`, where `G` counts the qualifying
P₂s avoiding that union. There is a rounding penalty per band, not
per bin. In particular any set of at most `t/192` unit bins leaves at
least `2n/(7t)` qualifying integers.

[PowerSplit](../Legendre/PowerSplit.lean) applies a single lower band
and a single upper band simultaneously. Write `α = a/b ≥ 1/3`,
`δ = d/e ≥ 0`, and `F = f/g > 0`. Under

```text
7F + 50(α − 1/3) + 160·max(δ − 1/10000, 0) < 4,
```

at least `Fn/t` candidates are prime or split as `pq` with
`n^α < p < n^(1−δ)` and `q > n^(1+δ)`, and more than
`F n^α / 11` of them can be chosen pairwise coprime. The term
`1/10000` credits bins already excluded by the central band.
The explicit `splitThreshold` depends on the strict margin in the
display and only charges rounding on active bands. Setting `δ = 0`
keeps the lower cutoff alone; `α = 1/3` retains just the upper
exclusion. Both apply at once with `α = 2/5`, `δ = 1/300`,
`F = 1/47` for `t ≥ 10¹⁰`.

For historical context on double sums of remainder terms see
[Iwaniec and Laborde (1981), §§1–3](https://doi.org/10.5802/aif.848).
The project proves its own finite estimates, not their shorter-interval
theorem. These estimates import no external analytic result; only the
cutoff-1413 P₂ theorems use Schoenfeld's bound from the pinned RH proof.

### Subintervals and reduced residue classes

The quantitative entry points are
[`Legendre.Two.class_squarefree_P2`](../Legendre/ClassTwo.lean),
[`Legendre.Richert.short_squarefree_P3_mod`](../Legendre/Richert.lean),
[`Legendre.Unbalanced.large_factor_P3_mod`](../Legendre/Unbalanced.lean),
[`Legendre.Unbalanced.sparse_factor_P3_mod`](../Legendre/Unbalanced.lean)
and [`Legendre.LinearSieve.many_squarefree_four`](../Legendre/Four.lean).
They use natural numbers `n, a, x, q, r` with

```text
n² ≤ a,  a + xq ≤ n² + 2n,  0 < q,  gcd(r,q) = 1.
```

All counts concern integers in `(a, a + xq]` congruent to `r mod q`.
The upper endpoint is strictly below `(n + 1)²`. The P₂ progression theorem uses
`t ≥ 11 · 10⁹`; the P₃ and P₄ progression bounds use `t ≥ 10¹⁰`.

### Shared inputs

1. The [Euler-scale sieve](#the-euler-scale-linear-sieve) proves two-sided
   counts for every finite set of sieving primes up to `2^k`. Deleting a
   prime reverses the sign of the discrepancy in the quotient interval. The
   upper and lower estimates therefore have separate error bounds. The
   statements use the fee `fine_fee` of
   [LinearProfile](../Legendre/LinearProfile.lean), whose rational
   coefficients the kernel checks; they are not a table of tested square
   windows. Each unit of logarithmic depth is divided into 320 steps, with
   the translation bounds using every fourth step. The level costs
   `sieveCost(k, s)` bits. The
   [Euler-product comparison](../Legendre/LogRatio.lean)
   uses a single simultaneous [factorial charge](../Legendre/FactorShell.lean)
   across the primes in each shell. Averaging forty truncated primorials
   bounds the rounding cost by `7/5`.
2. [Mertens](../Legendre/Mertens.lean) proves
   `1 ≤ (101/80) k V(k)` for `k ≥ 1,000,000`, where
   `V(k) = ∏_{p ≤ 2^k} (1 − 1/p)` over primes. For an even exponent
   `k = 2j`, consider the sum of `(5j − ⌊log₂ m⌋)₊/m` over smooth
   integers. The corresponding sum over all integers also contains the
   disjoint classes `pm` with `p > 2^(2j)` prime and `1 ≤ m ≤ 2^(2j)`.
   A factorial estimate bounds three moments of the binary length left
   after choosing `p`. This lets us subtract at least `1.105 j²` from
   the all-integer bound before passing to the sieve density. The proof
   uses no prime number theorem.
3. [AdaptiveClass](../Legendre/AdaptiveClass.lean) uses one Chinese
   remainder translation for all divisibility tests. This keeps the same
   candidates throughout the proof. A prime dividing `q` cannot divide any
   candidate in the reduced class.

### P₂ counts in every reduced class

[ClassTwo](../Legendre/ClassTwo.lean) applies when `n^24 ≤ (8x)^25`.
No additional factor involving the modulus enters this test. Write
`φ` for Euler's totient. For the full square window, `q^25 ≤ n`
suffices. The two alternatives give separate lower counts:

| Every prime factor exceeds | Segment | Full window |
| --- | --- | --- |
| `n^(5/16)` | `xq / (111 t φ(q))` | `n / (56 t φ(q))` |
| `n^(47/200)` | `14xq / (111 t φ(q))` | `n / (4 t φ(q))` |

1. [Progression transport](../Legendre/AdaptiveClass.lean) chooses
   the last class representative `c ≤ a` and an index `b` with
   `qb ≡ c (mod d)` for every `d ≤ 2^(2t)` coprime to `q`. Thus
   `b+j` and `c+jq` have identical divisibility tests away from `q`.
2. [ClassData](../Legendre/ClassData.lean) removes the primes
   dividing `q` from the mask. Euler's product formula gives exactly
   `xq/φ(q)` as the effective number of positions before applying the
   ordinary density. [DivisorSieve](../Legendre/DivisorSieve.lean)
   charges only cofactor divisors coprime to `q`.
3. [APDiscrepancy](../Legendre/APDiscrepancy.lean) expresses the two
   fractional parts for a label `p` and divisor `d` using endpoints
   `c/q` and `c/q+x`, plus the same shift depending on `pd mod q`.
   After Cauchy–Schwarz, [Periodic](../Legendre/Periodic.lean) completes
   the resulting periodic weight by finite Fourier inversion. Parseval
   bounds the total coefficient norm by `√q`, while the zero mode costs
   at most one. For nonzero modes [PeriodicBand](../Legendre/PeriodicBand.lean)
   uses a reciprocal phase with a linear twist, saving the necessary
   `√q` in the individual estimate. Since `xq ≤ 2n` and `n ≤ x·2^r`
   already imply `q ≤ 2^(r+1)`, the distribution level is unchanged.
4. The resulting sample meets the same [shell estimates](../Legendre/Buchstab.lean)
   as an ordinary segment. The ordinary weighted P₂ schedule then
   applies without changing its prices. The full-window counts are
   `Legendre.Two.residue_squarefree_P2` and `Legendre.Two.dense_residue_P2`.

### The P₃ count

For `n^5 ≤ x^7`, [Richert](../Legendre/Richert.lean) chooses a scale
`k` so that `197k ≤ ⌊log₂ x⌋` and `n < 2^T` with `10T ≤ 2759k`. Write
`M = x V(40k)`. After the [repeated-factor estimate](../Legendre/APLoss.lean),
at least `0.99765 M` squarefree candidates remain. Every prime factor
`p` exceeds `2^(40k)`, so `n^10 < p^69`.

A factor `p` costs `max(193k − ⌊log₂ p⌋, 0)`. A label with four or more
prime factors has [total cost](../Legendre/WeightedLabels.lean) at least
`4 · 193k − 2T ≥ 220.2k`. We split the prime range into 153 bands,
each of width `k` on the binary log scale. Each band has its own
[cofactor count](../Legendre/SliceCost.lean). A
[trapezoid bound](../Legendre/WeightedShell.lean) with affine weights
gives a joint cost at most `215.97 k M`. Subtraction therefore leaves
at least `M/60` squarefree P₃s, hence at least `x / (16 ⌊log₂ x⌋)`.
For `q^7 ≤ n^2`, take `x = ⌊2n/q⌋`: each reduced residue occurs on
at least `n / (16 q ⌊log₂(2n)⌋)` such labels in the full square window.

### Two bounds on the large prime factors of a P₃

[Unbalanced](../Legendre/Unbalanced.lean) gives each prime up to a cutoff
unit cost. In a band `2^L < p ≤ 2^U`, put `t = ⌊log₂ p⌋`. The inequality
`L U ≤ (L + U − t)t` and the [log-mass bound](../Legendre/FactorShell.lean)
summed over intermediate exponents give a trapezoid bound on reciprocal
mass. Multiplying each band's cost by its own quotient-sieve bound and
summing gives two kernel-checked price certificates:

- For `n^13 ≤ x^14`, use `376k ≤ ⌊log₂ x⌋`, `n < 2^(405k)`, cutoff
  `2^(365k)` and fewer than three charged factors. At least `M/44`
  candidates qualify. Two charged factors cannot reach `n²` alone,
  so one prime exceeds the cutoff and hence `x^(33/34)`. Four factors
  would force at least two uncharged primes, giving a product above
  `2^((2 · 365 + 2 · 40)k) = 2^(810k)`, outside the window.
- For `n^11 ≤ x^14`, use `251k ≤ ⌊log₂ x⌋`, `n < 2^(320k)`, cutoff
  `2^(201k)` and fewer than two charged factors. At least `M/59`
  candidates qualify. Four factors would force three uncharged primes,
  giving a product above `2^((3 · 201 + 40)k) = 2^(643k)`. Thus at most
  three factors occur, with at most one at or below `x^(4/5)`.

These are separate counts, not a simultaneous assertion about the same
integers. They trade the shorter intervals and stronger least-factor bound
of the Richert theorem for control over the largest prime factors.

### The P₄ count

For `n^99 ≤ x^100`, [Four](../Legendre/Four.lean) uses the lower estimate
at step 166 on the 1/80 subgrid. This allows a cutoff above `n^(31/65)`.
It bounds repeated factors by projecting to their cofactors across the
whole square window, and proves a count of at least `x / (6 ⌊log₂ n⌋)`.

The logarithmic weights are related to [Campbell's work](https://arxiv.org/abs/2603.10356v2).
The local proofs use no theorem from that paper. These are almost-prime
results, not a proof of Legendre's conjecture or a claim of priority.
