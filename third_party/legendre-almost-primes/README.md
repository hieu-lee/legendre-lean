# legendre-almost-primes (ported files)

`Legendre/P2/{Greaves,Selberg,Vaaler,Interval,Gram,Primes,Capacity}` are ported from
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

`Capacity/` is the capacity-indexed sieve of `Proofs/H23/` upstream. These are
copied with only the namespace change (`LegendreP2.Proofs.H23` became
`Legendre.P2.Capacity`), the header and LF line endings: `SieveData`,
`PrimeData`, `PrimeTable`, `Prefix`, `ListScan` and the prefix checkpoints
`Scan00`–`Scan11`. Their docstrings are upstream's and keep upstream
references (S9 §4, the F2b bound at δ ≥ 1/5, generate_primes.py, the F8
classifier) that do not apply here: in this repository the starting error is
the shift bound of `SieveCore.initial_bounds`.
`SieveCore.lean` and `Sieve.lean` are modified. Upstream bounds a
trapezoid-weighted mass on an odd lattice at δ ≥ 1/5, using `G16`/`G23` and the
skeleton. Here the same prices bound the summed sifted count over S translates
(a+s, b+s] with 4S ≥ b − a, and the initial error comes from this repository's
`shiftRemainder` bounds. `Sieve.lean` includes `prefix_sound` from upstream `Checker.lean`,
and its `sieve_lower`/`sieve_upper` bound a sifted count for any prime set
below (respectively containing all primes below) the checkpoint. No other upstream `H23` file is ported, nor any skeleton file for the sieve.

`Legendre/P2/Smooth` is original to this repository. Its generated receipt
modules (`Ray*Data*.lean`, `Ray*Header.lean`) are written by
`scripts/smooth5570.py`, whose numerical replay imports the S8/S9 price
formulas adapted from the same upstream commit; no upstream code is copied
into those files. The Lean kernel rechecks every receipt.

`Legendre/P2/Moment` is original to this repository. It formalizes the signed
moment method of `PHASE8.md` and `phase8_moment.py` from the same upstream
commit, which `Moment/Wheel.lean` cites. The generators
`scripts/generate-p2-moment-{euler,prefix,wheel}.py` follow the formulas in
`phase8_moment.py`, but no upstream code is copied into the Lean files. The
Lean kernel rechecks every generated table.

Twelve modules in `Legendre/P2/Fourier` are adapted from the same upstream
commit, and each names its sources in a header comment (paths under
`lean/LegendreP2/`): `Series` (`Proofs/G20/SmoothSeries.lean`), `BoxFrequency`
(`Proofs/G20/Frequency.lean` and `Skeleton/Oscillation.lean`), `SmoothFrequency`,
`SmoothBoxSeries` and `SmoothFourier` (the `Proofs/G20` files of the same
names), `HalfBand` (`Proofs/G19/HalfBand.lean`), `HalfStrips`
(`Proofs/G19/Bands.lean` and `Strips.lean`), `Moment` (`Proofs/G19/Weighted.lean`),
`GcdSeparate` (`Proofs/G14/GcdSeparate.lean`), `DyadicBoxes`
(`Proofs/G28/OddDyadic.lean`), `GeAxes` (`Proofs/H28/ACProduct.lean` and
`ProductEnergy.lean`), and `GeBoxes` (geometry from `Proofs/H28/FreqGEAxes.lean`).
Changes: the namespace became `Legendre.P2.Fourier`; the window is the common
square window of `Fourier/Window.lean` with `δ = 0.27`, and both translates are
kept; deprecated `if_pos`/`if_neg` and single-goal `<;>` combinators were
replaced for the warnings-as-errors build. The other 28 Fourier modules are
original to this repository; `EulerPrefix` reuses the wheel-and-bound pattern
of the ported `Gram/EulerProduct.lean`.
