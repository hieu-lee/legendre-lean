# legendre-almost-primes (ported files)

`Legendre/P2/{Greaves,Selberg,Vaaler,Interval}` are ported from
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
`Selberg/Outer.lean`, `Selberg/Moment.lean` and `Selberg/Gram.lean` have no
such header: they are original to this repository, not ported.
