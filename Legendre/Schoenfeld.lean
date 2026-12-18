import Main
import SchoenfeldRH.Main
import Legendre.ExplicitMertens

/-!
# Schoenfeld's explicit bound for ψ

The Riemann hypothesis is imported from the compact edition of
[grh-lean](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact)
(`riemannHypothesis`, stated with Mathlib's `RiemannHypothesis`). Sutherland's
[schoenfeld-rh-lean](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/0e52d7b1a83fb548f6395546828a923a2e3d9627)
derives Schoenfeld's bound (Math. Comp. 30 (1976), Theorem 10, (6.2)) from it.
Both are Apache-2.0 Lake dependencies pinned in `lakefile.lean`. This module is
the only place where they enter the project.
-/

namespace Legendre.ExplicitMertens

/-- **Schoenfeld's bound.** `|ψ(x) - x| < √x (log x)² / (8π)` for every real `x ≥ 73.2`. -/
theorem schoenfeld : SchoenfeldPsi :=
  SchoenfeldRH.schoenfeldBoundStrict_of_riemannHypothesis riemannHypothesis

end Legendre.ExplicitMertens
