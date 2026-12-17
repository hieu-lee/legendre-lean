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

## Consecutive runs in selected bands

[PrimeRuns](../Legendre/PrimeRuns.lean), `power_runs`, states that for any
$d,N\in\mathbb N$ there are $j,K>N$ with $(j+2)^d\le K^{4d+1}$ such that,
writing $x=2^j$, more than $x/4$ indices $n\in[x,2x)$ satisfy

$$n+K\le2x,\qquad
  W_{n+i}\ge\frac{x}{3(j+2)}\quad (0\le i<K).$$

The same $K$ works at every counted start in the selected band. Starts
can overlap. The exponent $d/(4d+1)$ can be chosen arbitrarily close
to $1/4$ from below. Neither $j$ nor $K$ is selected in advance.
The corollary `consecutive_many_primes M N k` gives a start $n>N$ with
more than $k$ primes in **each** of the next $M$ windows, starting at $n$.

### Why consecutive indices become possible

Put $a_n=\sum_{n^2<p<(n+1)^2}1/p$, with $p$ prime. The crucial extra
quantity is total movement $\sum_n |a_n-a_{n+1}|$. A sufficiently small
value means most prime-rich windows do not lose too much prime mass
in the following rows. The proof estimates this quantity by testing
primes against signed weights chosen *after* observing the row masses.

1. [Oscillation](../Legendre/Oscillation.lean) lifts a sequence $w_n$
   with $|w_n|\le B$ and partial sums bounded by $B$ to
   $g(m)=w_{\lfloor\sqrt m\rfloor}$. Complete square rows have widths
   $2n+1$, so $g$ has partial sums bounded by $B(6\lfloor\sqrt m\rfloor+1)$.
   For multipliers $p,r$ at scales $P^2,R^2$ with $P\le R$, average
   $g(rq)$ over the preceding $r$ labels and sum by parts against
   $g(pq)$. If $V$ has prefix discrepancy at most $E$ from density
   $\rho$ and $0\le\rho\le E$, the resulting bound is

   $$\left|\sum_{q=1}^{4T^2}V(q)g(pq)g(rq)\right|
     \le 341B^2\rho T^2P/R+31B^2ERT.$$

2. [CofactorEnergy](../Legendre/CofactorEnergy.lean) uses a Selberg
   square for $V$. The first term saves a factor on separated prime
   scales; the second is absorbed by leaving a gap between the prime
   and cofactor scales. [PrimeStrips](../Legendre/PrimeStrips.lean)
   rounds a varying upper limit on the prime factor to one of a finite
   set of prefixes. With roughness cutoff $2^{L^4}$, the sieve for the
   cofactor uses cutoff $2^{L^3}$. Its second moment controls the
   retained prefixes, while the discarded strip has reciprocal prime
   mass at most $9/L$.

3. [PrimeMask](../Legendre/PrimeMask.lean) splits every rough composite
   uniquely as $m=pq$ with $p$ its smallest prime factor and $q>1$.
   This gives the triangular restriction $p\le \operatorname{minFac}(q)$
   used in step 2. Subtract this signed composite sum from the whole
   rough sum, which [Sharp](../Legendre/Sharp.lean) approximates in
   each row. This controls the signed **prime** sum without presuming
   cancellation of the prime indicator.

4. [PrimeVariation](../Legendre/PrimeVariation.lean) takes the discrete
   derivative of the signs of $a_n-a_{n+1}$, with zero boundary values.
   Its partial sums telescope and stay bounded by two. The signed prime
   sum is therefore the total movement itself. The proof first controls
   a broad strip of scales and then selects a dyadic band with small
   normalized movement. In particular it obtains

   $$10^8K(j+2)\sum_{n=x}^{2x-2}|a_n-a_{n+1}|\le 3.$$

5. [BandDensity](../Legendre/BandDensity.lean) supplies more than
   $0.2509x$ starts with $W_n\ge12x/(35(j+2))$. For each potential
   start, add the movement over its next $K$ steps. Each difference
   contributes to at most $K$ such sums. Removing starts that spend
   too much or approach the right endpoint leaves more than $x/4$
   starts meeting the displayed run guarantee.

This is a finite Lean proof, not a priority claim. In the analytic
literature, [Bazzanella, Theorem 1 (2000)](https://doi.org/10.1007/s000130050469)
gives the expected prime count outside an exceptional set of square
intervals. That stronger external estimate is **not** used here.
See the [external research map](state-of-the-art.md) for context.
