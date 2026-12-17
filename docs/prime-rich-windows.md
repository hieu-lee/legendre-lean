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

Write $P(z,y)$ for the number of primes in the **open** interval
$(z,z+y)$ and $W_n=P(n^2,2n+1)$. Given positive integers $g,K$, call
an exponent $j$ **good** when, putting $x=2^j$, more than $x/4$
indices $n\in[x,2x)$ satisfy *both* of the following:

1. $n+K\le 2x$ and $W_{n+i}\ge x/(3(j+2))$ for every $0\le i<K$.
2. For every pair of integers $z,y$ with $n^2\le z<z+y\le(n+K)^2$,

   $$gy < 8x+12g(j+2)P(z,y),\qquad
     gy\ge8x\ \Longrightarrow\ P(z,y)\ge\frac{y}{36(j+2)}.$$

The second assertion holds **simultaneously** at all positions and
lengths, even for intervals crossing square boundaries. It is not a
claim that one of the tested intervals can be selected in advance
independently of the run.

[PrimeRuns](../Legendre/PrimeRuns.lean), `almost_all_bands`, proves
that for **every** $t$ with $L=\lfloor\log_2 t\rfloor\ge4096$
there is one $D\ge L$ with

$$D\ge\frac{t}{2^{201}L^{12}},$$

such that for **each** choice of $g,K\ge1$ with $gK\le D$,

$$\#\{j\in[t,2t):j\text{ is not good for }g,K\}\le\frac{t}{L}.$$

This counts **exponents** equally, not in proportion to the $2^j$
windows in a band. The exceptions and starts may depend on $g,K$.
The starts can overlap, and an individual window or band need not
be covered by this theorem.

Taking $g=D,K=1$ gives the finest resolution: in every counted window,
any translated interval of length at least $8x/D$ contains primes.
Taking $g=1,K=D$ gives the longest run. In particular,
`power_runs d N` produces $j,K>N$ with $(j+2)^d\le K^{d+1}$
and more than $2^j/4$ starts giving the first guarantee. The exponent
$d/(d+1)$ can be chosen arbitrarily close to one. The corollary
`consecutive_many_primes M N k` gives a start $n>N$ with more than
$k$ primes in **each** of the next $M$ windows, starting at $n$.

### Why the translated bounds are simultaneous

1. [Mesh](../Legendre/Mesh.lean) cuts each square window into $g$
   cells in the square-root coordinate. A prime $p$ has cell index
   $i=\lfloor g\sqrt p\rfloor$. Write $a_i$ for the sum of $1/p$
   in cell $i$. For a starting cell $i$, choose $b(i)$ minimizing
   $a_b$ for $i\le b<i+2D$. The loss
   $\Delta(i)=a_i-a_{b(i)}$ controls **every** forward drop over
   this distance. From each of the $g$ cells in an anchor row,
   all cells of the next $K$ rows are within reach.

2. [PrimeVariation](../Legendre/PrimeVariation.lean) moves $1/(2D)$
   units of mass from each start to $b(i)$. The signed cell mask $w$
   records the difference between outgoing and incoming mass.
   At most $2D$ starts can cross any cut, so its prefix sums have
   absolute value at most one. On a prefix of $M$ cells,
   $2D\sum_{i<M}|w_i|\le2M$. Finally
   $\sum_i w_i a_i=(2D)^{-1}\sum_i\Delta(i)$.

3. [Oscillation](../Legendre/Oscillation.lean) lifts the mask to
   $G(m)=w_{\lfloor\sqrt m\rfloor}$. At multiplier scales $P^2,R^2$,
   $P\le R$, average $G(rq)$ over the preceding $r$ labels and
   sum by parts against $G(pq)$. For a mask with bounds $B$ on values
   and absolute prefix sums, $2D\sum_{i<M}|w_i|\le BM$, $2D\le T$,
   and a weight $V$ of prefix discrepancy at most $E$ from density
   $0\le\rho\le E$, the estimate is

   $$2D\left|\sum_{q=1}^{4T^2}V(q)G(pq)G(rq)\right|
     \le372B^2\rho T^2P/R+62B^2DERT.$$

   Apply this to multipliers $g^2p,g^2r$. The ratio of the two scales
   is unchanged; only the second term incurs the extra factor $g$.

4. [CofactorEnergy](../Legendre/CofactorEnergy.lean) uses a Selberg
   square for $V$. [Maximal](../Legendre/Maximal.lean) controls
   all variable prefixes simultaneously: induction on the depth
   of a binary interval tree costs only $(H+1)^2$ when the support
   lies in $2^H$ binary shells. [PrimeStrips](../Legendre/PrimeStrips.lean)
   sets the roughness cutoff to $2^k$, $k=2^r$. For $4^j<q\le4^{j+1}$,
   the prime support ending at $2^{2j-6u-6r}$ can use a sieve at level
   $2^u$. Taking differences at successively doubled $u$ controls
   the sum up to discarded reciprocal mass of at most $(29+6r)/k$.

5. [PrimeMask](../Legendre/PrimeMask.lean) splits every rough composite
   uniquely as $m=pq$ with $p$ its smallest prime factor and $q>1$.
   This imposes the varying upper limit $p\le\operatorname{minFac}(q)$.
   Subtracting these signed terms from the rough sum, estimated by
   [Sharp](../Legendre/Sharp.lean) on the exact integer cells,
   controls the signed **prime** sum.

6. [PrimeScales](../Legendre/PrimeScales.lean) bounds the sum of
   $\Delta$ over the relevant cells of the dyadic bands by
   $1/(3\cdot10^8L)$. [BandDensity](../Legendre/BandDensity.lean)
   supplies more than $0.2509x$ anchor rows with
   $W_n\ge12x/(35(j+2))$. After removing excessive losses and the
   right boundary, more than $x/4$ starts remain; **every** cell in
   each corresponding run has at least $x/(3g(j+2))$ primes.

7. [Translated](../Legendre/Translated.lean) keeps only the whole
   cells strictly between the endpoints of $(z,z+y)$. If $M$ cells
   remain then $gy<4x(M+2)$ and $Mx\le3g(j+2)P(z,y)$.
   The two displayed bounds follow: when $gy\ge8x$ one has
   $M\ge1$, so $M+2\le3M$.

## Near-complete occupancy of much longer tiles

[LongTiles](../Legendre/LongTiles.lean), `long_tiles`, trades a small
fraction of exceptions inside a tile for much greater length. For every
$t$ with $L=\lfloor\log_2 t\rfloor\ge4096$ there is an integer $u$ satisfying

$$L\le u\le t-12,\qquad t\le 2^{200}u^2 L^{14}.$$

Put $H=2^u$. Outside at most $t/L$ exponents $j\in[t,2t)$, partition
$[x,2x)$, $x=2^j$, into its $x/H$ disjoint aligned tiles of $H$ indices.
**More than one quarter of these tiles** each have at most $H/L$ rows
failing

$$W_n\ge \frac{x}{3(j+2)}.$$

Thus a single length $H\ge 2^{\sqrt{t}/(2^{100}L^7)}$ works throughout
the strip. The near-full proportion is **within qualifying tiles**, not
across a whole band. This is different from the uninterrupted runs above.

### Multiscale proof

* Put $a_n=\sum_{p\in(n^2,(n+1)^2)}1/p$ over primes. For a tile $I$ let
  $E(I)=\sum_{n\in I}|a_n-\overline a_I|$. On joining adjacent length-$b$
  halves $I_0,I_1$, the increase over $E(I_0)+E(I_1)$ is at most the
  absolute difference between the two **sums** of $a_n$.
* [PrimeTiles](../Legendre/PrimeTiles.lean) gives each half a constant
  sign, positive on the larger sum and negative on the smaller. These
  masks have partial sums bounded by $2b$ and total variation on a
  prefix of $M$ rows bounded by $2M/b$. In [the correlation estimate](../Legendre/Oscillation.lean),
  the factor $b$ in one bound cancels the factor $1/b$ in the other.
  A single prime-mask estimate thus pays for every pair of halves at
  the chosen scale, without a factor proportional to the tile length.
* Iterate over $b=1,2,\ldots,2^{u-1}$ by doubling. The singleton
  deviations are zero. [PrimeScales](../Legendre/PrimeScales.lean)
  bounds the sum of the final $E(I)$ over all tiles and all bands
  by $1/(3\cdot10^8 L^2)$.
* In a nonqualifying tile, pair a prime-rich anchor with any poor row.
  Since $4096H\le x$, at least one of the two reciprocal masses differs
  from the tile mean by at least $1/(2000x(j+2))$. Either every anchor
  pays that much or all the poor rows do. There are more than $H/L$
  poor rows, so the resulting cost controls the anchor count up to a
  factor of $L$. The anchor lower bound and the strip budget give the
  announced counts.

This is a finite Lean proof, not a priority claim. In the analytic
literature, [Bazzanella, Theorem 1 (2000)](https://doi.org/10.1007/s000130050469)
gives the expected prime count outside an exceptional set of square
intervals. For translated short intervals, [Bazzanella and Perelli](https://doi.org/10.1006/jnth.1999.2429)
study the measure of the exceptional set of starting points. Neither
analytic estimate is used in this proof.
See the [external research map](state-of-the-art.md) for context.
