# Primes between squares: external research map

**Literature checked 16 December 2026.** The target is a prime strictly between
$n^2$ and $(n+1)^2$ for **every** integer $n\ge1$. I found no independently
verified solution to that statement. The results below are reports from their
authors, not theorems imported or independently checked in this repository.

## At exponent 2

- **Finite verification.** [Sorenson and Webster (2024)](https://doi.org/10.1007/s40993-024-00589-4)
  report verification through $n=70{,}500{,}000{,}000{,}000$. Their computation
  also checks Oppermann's two half-intervals, split at $n(n+1)$.
- **Larger reported computation.** [O'Neill, Kirkby, Astra and Fable (24 November 2026)](https://charlesponeill.com/maths-releases/legendre/)
  report checking Legendre through $10^{14}$. They distinguish this from
  $70{,}500{,}002{,}100{,}000$, the range covered by their public certificates
  together with Sorenson–Webster. They report that the full archive is private.
- **Almost all intervals.** [Bazzanella, Theorem 1 (2000)](https://doi.org/10.1007/s000130050469)
  gives a prime in all but $O_\varepsilon(X^{1/4+\varepsilon})$ of the square
  intervals *contained in* $[1,X]$, for every $\varepsilon>0$. Here $X$ bounds
  the squares, not the index $n$.
- **Every interval, with more factors allowed.**
  [Peter J. Campbell (2026)](https://arxiv.org/abs/2603.10356v2)
  obtains an integer with **at most three** prime factors, counted with
  multiplicity, in every open square interval for $n\ge1$. This improves
  [Dudek and Johnston's four-factor bound](https://doi.org/10.1016/j.jnt.2025.05.009).
  The conclusion allows semiprimes and products of three primes.
- **Two factors, for sufficiently large intervals.**
  [Iwaniec and Laborde (1981), Theorem 2](https://doi.org/10.5802/aif.848)
  give a number with at most two prime factors in every interval
  $(X-X^{9/20}, X]$ for sufficiently large $X$. This is an external result
  on shorter intervals. The [local theorems](short-interval-sieve.md)
  give at least $n/(1053\lfloor\log_2 n\rfloor)$ squarefree P₂s in every
  full square window for $n\ge 2^{1413}$ (using Schoenfeld's bound from the
  pinned Lean proof of RH, see below), with least prime factor above
  $n^{2/9}$. For $\lfloor\log_2 n\rfloor\ge 10^{10}$ a stronger count
  also excludes a central divisor band and raises the floor to $n^{1/3}$.
  The separate P₃ and P₄ results handle
  prescribed residues and translated subintervals.

## Increasing the exponent

The following two questions differ: treating every **integer** base and
treating every **real** base. The latter allows continuously moving intervals.

- [O'Neill et al.](https://charlesponeill.com/maths-releases/legendre/legendre.pdf)
  report a prime in $(n^{11/5},(n+1)^{11/5})$ for each positive **integer** $n$.
  Their analytic argument covers all real bases $x\ge3.5\times10^{13}$.
  Their [release notes](https://charlesponeill.com/maths-releases/legendre/)
  say that the Lean proof of this analytic part takes RH and five published
  results as hypotheses. The small integer bases are a separate computation.
- [Varadarajan, Theorem 1.1 (2 December 2026 preprint)](https://arxiv.org/abs/2612.04283)
  states, assuming RH, that for every **real** $x\ge1$ and every
  $\alpha\ge2.2158$, the closed interval $[x^\alpha,(x+1)^\alpha]$
  contains a prime. This refines [Chamberland and Straub](https://arxiv.org/abs/2602.22502)
  at $2.25$. The proof uses a six-term cosine kernel and the published
  Oppermann computation.

## Short intervals and the status of RH

- [Baker, Harman and Pintz (2001)](https://doi.org/10.1112/plms/83.3.532)
  prove prime existence at interval length $X^{0.525}$ for sufficiently
  large $X$. [Runbo Li's preprint, v8](https://arxiv.org/abs/2308.04458v8)
  reports the exponent $0.52$. [Guth and Maynard](https://arxiv.org/abs/2405.20552)
  obtain an asymptotic prime **count** on the longer scale
  $X^{17/30+o(1)}$. In comparison, the square interval starting at $X=n^2$
  has length $2\sqrt X+1$.
- [Carneiro, Milinovich and Soundararajan, Theorem 5](https://arxiv.org/abs/1708.04122)
  prove, using RH, that $[X,X+(22/25)\sqrt X\log X]$ contains a prime
  for $X\ge4$. This is an explicit input to the real-power work above.
- On 21 November 2026 the [Lean FRO and Mathlib Initiative](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)
  reported certifying Levent Alpöge's proof of RH. They describe comparing
  the statement with Mathlib's and checking the exported proof with several
  kernels. The [Clay Mathematics Institute update (4 December)](https://www.claymath.org/news/millennium-prize-problems-update/)
  discusses the separate question of mathematical review. These are external
  reports. This repository imports the compact edition of
  [grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact)
  and [schoenfeld-rh-lean](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/0e52d7b1a83fb548f6395546828a923a2e3d9627)
  as pinned Lean dependencies. Only Schoenfeld's bound for ψ is used, in
  [Schoenfeld](../Legendre/Schoenfeld.lean), and the axiom audit checks the
  imported proofs with the rest of the project.

For checking what the local Lean files prove, inspect their theorem statements
and the axiom audit rather than treating a literature citation or a separate
computation as a local proof.
