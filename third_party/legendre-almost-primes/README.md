# legendre-almost-primes (ported files)

`Legendre/P2/{Greaves,Selberg,Vaaler,Interval,Gram,Primes}` are ported from
[legendre-almost-primes](https://github.com/bernkastel299792458/legendre-almost-primes)
at commit `712e9027e019827c8dfe6b7d5d3948885681399d` (`lean/LegendreP2/…`),
licensed under the Apache License, Version 2.0 (`LICENSE-APACHE-2.0` here; the
upstream licence pointer is copied as `LICENSE`). Copyright 2026 the contributors
listed in `CONTRIBUTORS.md`.

Changes: the namespace `LegendreP2` became `Legendre.P2`; module headers
(`module`, `public import`, `public section`) became ordinary imports and
sections; deprecated `if_pos`/`if_neg`/`if_false` became
`ite_eq_left`/`ite_eq_right`/`ite_false`; single-goal `<;>` combinators and
one no-op `ring` were removed for the warnings-as-errors build. The audit,
example and benchmark files, and `Selberg/Verify.lean`, were not ported. Every ported file names its
source path in a header comment. `Greaves/Ledger.lean`, `Selberg/Shifts.lean`,
`Selberg/Outer.lean`, `Selberg/Moment.lean`, `Selberg/Gram.lean`,
`Selberg/Kernel.lean` and `Selberg/ClassMass.lean` have no such header: they are original to this repository, not ported.

`Gram/` holds the proof of the full Gram bound (`Proofs/G13/` upstream except
`G2b.lean` and `Verify.lean`, which were not ported; this repository proves its
own restricted bound in `Selberg/Gram.lean`), with its finite prime tables
`Primes/{Finite,FiniteLog,ProductGamma}.lean`. Upstream it depends on skeleton
files that also state unproved (`sorry`) theorems; none of those are ported.
`Gram/Defs.lean` keeps only the definitions `gram` and `gramSupport` from
`Skeleton/SieveSquare.lean` (with classical decidability, and the specific
Mathlib imports the proofs need instead of all of Mathlib), and
`Gram/Inputs.lean` keeps only `primesLE` and `primeH` from `Inputs.lean`
(without its `Mathlib.NumberTheory.Chebyshev` import); the Dusart hypothesis
there is not used, and `Primes/{Finite,FiniteLog}.lean` import
`Gram/Inputs.lean` in its place. Both files have new module doc comments.
Further changes in these files: line endings are LF; `Proofs/G13/G2a.lean`
lost a `#check`; deprecated `if_pos`/`if_neg`/`if_true` became
`ite_eq_left`/`ite_eq_right`/`ite_true`; `<;>` combinators were removed, split
onto separate lines, or (once, in `LogLower.lean`) joined with `;`;
`field_simp` steps that now close their goals lost their trailing `ring`; one
unused `add_assoc` was dropped from a `simp` list in `ShortPrefix.lean`, and a
redundant `open` from `FullGram.lean`.
