# Recent methods and the square-window sieve

Source review, 17 December 2026. I checked the published statements,
selected proof files and the mechanisms below for a possible transfer
to [EarlyTwo](../Legendre/EarlyTwo.lean). The review itself imported no
external proof. The cutoff now also uses Schoenfeld's bound for ψ, imported
from pinned Lean proofs in [Schoenfeld](../Legendre/Schoenfeld.lean).

## The estimate a transfer would have to improve

Fix an index with **`t = ⌊log₂ n⌋ ≥ 1413`** and a single segment
`(a,a+x]` in `(n²,(n+1)²)` with `x ≥ n`. Write `k = ⌊1317t/1413⌋`,
`l = ⌈336k/1317⌉` and `M = x ∏_{p ≤ 2^l} (1−1/p)` over primes. The local proof gives
a lower count `0.981489 M` after sieving and removing repeated factors.
It bounds the total Richert charge by `0.83516 · k M`. A surviving
squarefree label with three or more factors costs at least `3k − 2(t+1)`.

A useful comparison at any new scale is to bound the lower proportion
`L` and normalized charge `D` on this same segment. The positive-margin
test is `L (3k − 2(t+1)) > k D` for this choice of weights.
The [proof guide](short-interval-sieve.md) gives the actual certificate.
Passing the numerical test would still require proofs of both bounds
at the new scale.

## OpenAI

- **Decreasing-prime trees.** The [Jacobsthal paper](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/introduction.tex)
  keeps a boundary term at linear-sieve parameter two. It uses
  derivative weights to study paths, then an inverse estimate, variance
  bounds and stopped counts to pass back to actual residue classes.
  The [Lean conclusion](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Jacobsthal/Conclusions/IteratedLogBound.lean)
  gives an absolute constant in a bound of order
  `r²/(log log(3r))²` for a modulus with at most `r` distinct factors.
  For our offsets the forbidden classes are all `−a mod p`. They
  already come from one integer. The [stopping rule](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/stops.tex)
  also restricts the height of the rational intercept. Taking the
  intercept to be `−a` gives no automatic height bound of the required
  size. For a proposed small intercept `A/D`, the alignment test becomes
  `p ∣ Da + A`. This identifies exactly which primes a stopped count
  would have to handle for that proposal.
- **Joint local losses.** [Simultaneous adelic comparison, Theorem 1.3](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/build/main.tex)
  uses one geometric functional and compatible prime-local laws.
  It bounds the sum of expected local losses for a nonzero integral
  tensor by the scale times its archimedean height. The
  [powerful progression application](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-Erdos-Mollin-Walsh-conjecture-and-gaps-in-powerful-progressions-December-14-2026/build/main.tex)
  encodes the three terms as proximity to `0, 1, −1` on a degree-twelve
  cover and uses first derivatives to detect ramification.
  The [spectral height paper](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex)
  turns approximation to targets at several places into a height inequality.
  The [Beal proof](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Main.lean)
  supplies a specific bridge for power sums. Its [scope note](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md)
  distinguishes that proof from the companion manuscripts. For a sieve
  transfer the missing construction is a nonzero tensor whose local losses
  measure the charge of **distinct** divisor primes on one set of labels.
  A radical bound alone assigns the same radical-to-size ratio to every
  squarefree label, including products of three primes.
- **Prime excess and parity.** The [extended RH argument](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/build/main.tex)
  compares shared digit outputs at a fixed prime against congruences at
  varying primes. Its [Lean endpoint](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Main.lean)
  locates zeros. A localized estimate would have to retain the phases for
  this particular pair of endpoints. The [prime-predecessor parity argument](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Prime-Predecessors-with-an-Even-Number-of-Prime-Factors-September-17-2026/build/main.tex)
  uses marked factor weights and bilinear distribution. The
  [two-point correlation result](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/build/introduction.tex)
  controls initial sums for fixed affine forms. The
  [joint Dickman argument](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026/build/sections/introduction.tex)
  uses simultaneous factor-bin counts and a short-shift second moment
  averaged over base points. Our quotient sums need a bound uniform in
  the base point.

## Alpöge and collaborators

- **Rank and multiplicity.** [Alpöge and Furman](https://arxiv.org/abs/2608.13637)
  use a finite compression of Weil's form and an inertia argument to
  control a proportion of zeros. In the later [theta-lift argument](https://alpo.ge/remark.pdf),
  a chain of lifts supplies multiplicity. The [main inequality](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/MainInequality.lean)
  cancels a common main term between a spanning estimate and a determinant
  bound. The [one-sided remainder theorem](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/OneSidedBound.lean)
  concerns a smoothed cumulative sum. Subtracting two upper bounds gives
  no lower bound for their difference.
- **Arithmetic Gaussian geometry.** In the [December proof release](https://math.mit.edu/~drew/alpoge-anon-claude/),
  project 14's [`primeDefectBound`](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/14-l-function-zeros/src/P/Framework/GaussianModels/StepRankIntegrals/ArithmeticGaussianGeometry.lean)
  uses successive rank increments to allocate rows of a common integer
  matrix. It bounds a sum of prime-local defects by a weight and entropy
  cost. The relevant test here is whether a matrix of quotient incidences
  can charge a whole group of slices once while retaining a sufficiently
  large rank increment. No such rank estimate enters the present proof.
- **Higher prime powers.** Project 11 [weights Witt coordinates](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/projects/11-abc-roth-subspace-class-groups/src/P/AbcPolynomialMethod/EffectiveSubspaceTheorem/FinsuppWeight.lean)
  by powers of the residue characteristic. Project 05 gives a
  [squarefree count in short intervals](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/further/statements/SquarefreeShortIntervals.lean)
  with a tower-type threshold. Its interval condition allows `N = n²`,
  `L = n` with exponent parameter one. The count includes squarefree
  integers with arbitrarily many factors allowed. Here the repeated-factor
  loss already fits within `M/500000`. The larger cost is the charge
  for distinct prime factors after sieving.

## A quantitative test for the next attempt

The most direct place to try joint accounting is the additive remainder
in [`weighted_total_at`](../Legendre/ShellPrices.lean). The 300 slice
remainders, each already scaled by the largest weight in its slice, cost
less than `M/652` together in the normalized sum. A shared
estimate would need to preserve the sign of the charge, use the same
endpoints and justify its cost after all 300 slices are combined. For
comparison, removing even the entire repeated-factor allowance would
recover only `M/500000` in the lower count.
