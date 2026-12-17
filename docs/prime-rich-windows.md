# Counting prime-rich square windows

Write $W_n$ for the number of primes in $(n^2,(n+1)^2)$. The proof
controls how much of the block's prime mass can be concentrated in a
small set of windows. It does **not** give a prime in every window.

## A joint upper bound

1. [Spectral](../Legendre/Spectral.lean), `period_transfer`. Suppose a
   nonnegative function is a finite sum of periodic functions with
   periods $p_i$ dividing $P$. For $6BN\le P$ and $Bp_i\le P$, multiply
   by the squared modulus of the $B$-term geometric sum of frequencies
   $0,1/P,\ldots,(B-1)/P$. This multiplier is at least $B^2/4$ on
   $[0,N)$. Against each periodic summand it has exact average effect
   $B$ on a whole period, since translation by $p_i$ cancels every
   off-diagonal term.
2. [Covariance](../Legendre/Covariance.lean), `shifted_mean_square`.
   Let $E_d(t)$ count multiples of $d$ in $(t,t+h]$, minus $h/d$.
   Averaging $E_e(t)$ along multiples of $d$ reduces it to a centered
   count at $\gcd(d,e)$ divided by $e/\gcd(d,e)$. For any finite family
   $1\le d_i\le Q$ and $|w_i|\le1$, the complete-period covariance
   estimate and step 1 give

   $$\sum_{t<N}\left(\sum_i w_i E_{d_i}(t)\right)^2
   \le 4(6N+Q^2)h\sum_{i,j}\frac{1}{\operatorname{lcm}(d_i,d_j)}.$$

3. [LcmMoment](../Legendre/LcmMoment.lean), `lcm_four`. For the squared
   Selberg score, the moduli are $\operatorname{lcm}(a,b)$ with
   $a,b\le 2^u$. The reciprocal-lcm sum above is bounded by $(u+1)^{15}$.
   Grouping by gcd and using submultiplicativity of the divisor count
   costs $1+2+4+8$ harmonic factors.
4. [JointSelberg](../Legendre/JointSelberg.lean), `total_excess`.
   Put $L=\lfloor\log_2 z\rfloor+2\ge4096$,
   $u=\lfloor73L/100\rfloor$ and $h=2^{L-2-\lfloor L/128\rfloor}$.
   Normalize the squared Selberg score to equal one on primes above
   $2^u$. Trim the first $h$ positions of each window and average over
   shifts $1,\ldots,h$. Disjoint row ranges and Cauchy–Schwarz yield

   $$100\sum_{x\le n<y}(100L W_n-396n)_+\le z^2
   \qquad (z\le x^2,\ x\le y\le 2z).$$

   The positive part is essential: a shortfall in one window cannot
   cancel a surplus in another. This is not a bound of $396n/(100L)$
   for each individual window.

## From upper bounds to pairs

[BandDensity](../Legendre/BandDensity.lean) combines the preceding estimate
with lower bounds from [Chebyshev](../Legendre/Chebyshev.lean). Two families
of weighted prefix counts compensate for the increasing window widths.
With $z=x$ and $L\ge4096$, more than 26% of indices in $[x,2x)$ have
$W_n\ge x/(4L)$, and more than 29% have $W_n\ge x/(25L)$.

In the wider block $[x,32x)$, use $z=16x$ for the joint upper bound,
but retain $x/(25(\lfloor\log_2 x\rfloor+2))$ as the prime threshold.
The sum of qualifying indices is at least $171x^2$. If too few start a
pair of spacing $s$ or $2s$, remove those starts. The remaining set
and its translates by $s$ and $2s$ are disjoint. Their combined index
sum would exceed what fits in $[x,32x+2s)$.

Thus for $1\le s\le x/200$, one of the two spacings occurs more than
$x/200$ times. [Progressions](../Legendre/Progressions.lean)
separately guarantees triples using a bounded multiple of the requested
spacing in every sufficiently large band. The spacings concern indices,
not differences of prime witnesses.

## Consecutive runs on almost all dyadic scales

Write $W_n$ for the number of primes in $(n^2,(n+1)^2)$. Call a
dyadic exponent $j$ **good for length** $K$ when, putting $x=2^j$,
more than $x/4$ indices $n\in[x,2x)$ satisfy

$$n+K\le 2x,\qquad
  W_{n+i}\ge\frac{x}{3(j+2)}\quad (0\le i<K).$$

[PrimeRuns](../Legendre/PrimeRuns.lean), `almost_all_bands`, proves
that for **every** $t$ with $L=\lfloor\log_2 t\rfloor\ge4096$
there is one $K\ge L$ such that

$$K\ge\frac{t}{2^{201}L^{12}},\qquad
  \#\{j\in[t,2t):j\text{ is not good for }K\}\le\frac{t}{L}.$$

This counts **exponents** $j$ equally, not in proportion to the
$2^j$ windows in a band. The starts can overlap, and an individual
window or band need not be covered by the theorem.

In particular, `power_runs d N` produces $j,K>N$ with
$(j+2)^d\le K^{d+1}$ and $j$ good for $K$. Thus the exponent $d/(d+1)$
of the logarithm can be chosen arbitrarily close to one.
The corollary `consecutive_many_primes M N k` gives a start $n>N$ with
more than $k$ primes in **each** of the next $M$ windows, starting at $n$.

### Why consecutive indices become possible

Put $a_n=\sum_{n^2<p<(n+1)^2}1/p$, with $p$ prime. For each
potential start $n$, pick a row $b(n)$ of least reciprocal prime
mass among $n,\ldots,n+K-1$. The loss
$\Delta_K(n)=a_n-a_{b(n)}$ controls **every** forward drop from $n$
in the run. The proof estimates these losses in aggregate:

1. [PrimeVariation](../Legendre/PrimeVariation.lean) moves $1/K$
   units of mass from each start to $b(n)$. The signed row mask $w$
   records the difference between outgoing and incoming mass.
   At most $K$ starts can cross any cut, so its prefix sums have
   absolute value at most one. On a prefix of $M$ rows, at most
   $M$ starts can contribute at all, so
   $K\sum_{i<M}|w_i|\le2M$. Finally
   $\sum_i w_i a_i=K^{-1}\sum_n\Delta_K(n)$.

2. [Oscillation](../Legendre/Oscillation.lean) lifts a sparse,
   balanced mask to $g(m)=w_{\lfloor\sqrt m\rfloor}$. For multipliers
   $p,r$ at scales $P^2,R^2$ with $P\le R$, average $g(rq)$ over
   the preceding $r$ labels and sum by parts against $g(pq)$.
   The variation of the latter is controlled by the absolute mask
   mass on a prefix. For bounds $B$ on mask values and absolute
   prefix sums, $K\sum_{i<M}|w_i|\le BM$, $K\le T$, and a weight
   $V$ of prefix discrepancy at most $E$ from density
   $0\le\rho\le E$, the resulting estimate is

   $$K\left|\sum_{q=1}^{4T^2}V(q)g(pq)g(rq)\right|
     \le 372B^2\rho T^2P/R+31B^2KERT.$$

3. [CofactorEnergy](../Legendre/CofactorEnergy.lean) uses a Selberg
   square for $V$. The first term saves a factor on separated prime
   scales; the second is absorbed by leaving a gap between the prime
   and cofactor scales. [Maximal](../Legendre/Maximal.lean) bounds
   all variable prefixes of the prime support simultaneously: induction
   on the depth of a binary interval tree costs only $(H+1)^2$
   when there are at most $2^H$ binary exponents.

4. [PrimeStrips](../Legendre/PrimeStrips.lean) sets the roughness
   cutoff to $2^k$, $k=2^r$. For $4^j<q\le4^{j+1}$, the prime support
   ending at $2^{2j-6u-4r}$ can use a sieve at level $2^u$.
   Taking differences at successively doubled $u$ controls the full
   sum up to a discarded reciprocal mass of at most $(29+4r)/k$.
   [PrimeMask](../Legendre/PrimeMask.lean) splits every rough composite
   uniquely as $m=pq$ with $p$ its smallest prime factor and $q>1$.
   This gives the varying upper limit $p\le\operatorname{minFac}(q)$.
   Subtracting these signed terms from the rough sum estimated via
   [Sharp](../Legendre/Sharp.lean) controls the signed **prime** sum.

5. [PrimeScales](../Legendre/PrimeScales.lean) calibrates the parameters
   and bounds the sum of $\Delta_K(n)$ over the dyadic bands in question
   by $1/(3\cdot10^8L)$, discarding the last $K$ starts in each band.
   [BandDensity](../Legendre/BandDensity.lean) supplies more than
   $0.2509x$ starts with $W_n\ge12x/(35(j+2))$. A count of starts
   with excessive loss, followed by a count of exceptional exponents,
   gives the stated result.

This is a finite Lean proof, not a priority claim. In the analytic
literature, [Bazzanella, Theorem 1 (2000)](https://doi.org/10.1007/s000130050469)
gives the expected prime count outside an exceptional set of square
intervals. That stronger external estimate is **not** used here.
See the [external research map](state-of-the-art.md) for context.
