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
$x/200$ times. [Progressions](../Legendre/Progressions.lean),
`bounded_step_many_primes`, selects a **single** spacing before the
requested height and number of primes. For $s=1$ the step is 1 or 2.
The proof does not identify which one, and the spacing concerns indices,
not differences of prime witnesses.

The results are improvements within this Lean development, not claims of
priority. See the [external research map](state-of-the-art.md) for the
separate literature on almost all square intervals.
