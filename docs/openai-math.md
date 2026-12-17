# OpenAI math source review

We cloned and inspected [openai/math at d8a83e9](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676),
which pins Lean 4.34.1. The source review is not an independent build or
axiom audit of those proofs. None is imported as an assumption in this project.

- [ABC, family 383](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/383.md):
  the integer source includes a uniform radical inequality and a finiteness
  theorem for exceptions at each fixed positive exponent increment. The
  family documentation identifies additional rational and number-field results.
- [Extended RH, family 384](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/384.md):
  the source states results for Dedekind zeta functions, Mathlib's exact
  Riemann Hypothesis, finite-order Hecke zeros, and Artin zeros and poles.
  These are not statements about a prime in every square window.
- [Beal, family 385](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md):
  the Lean proof uses a spectral inequality, a local bridge, and exponent
  signature families; the source includes the classical Fermat consequence.
  Its documentation explicitly distinguishes the Lean proof from the paper
  and excludes the main results of the other companion papers, including
  the broader arithmetic tensor geometry framework.
- [Jacobsthal, family 021](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/021.md):
  the closest direct lead. A Jacobsthal bound gives an integer in a short
  interval that is coprime to a prescribed product of primes. Our exact
  factorial-sieve characterization shows how to turn such a witness into a
  prime in a square window if the sieving reaches every prime at most the
  lower square root. No unproved improvement to the Jacobsthal bound is
  included among this project's results.

Comparator challenge files specify target statements; they should not be
confused with proof entry points.

The [square-window transfer review](sieve-transfers.md) checks these methods
and Alpöge's recent proofs against the explicit two-factor sieve.
