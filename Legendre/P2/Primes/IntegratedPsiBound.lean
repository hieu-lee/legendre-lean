import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The integrated Chebyshev bound as a hypothesis

`IntegratedPsiBound` states `|∫₀ˣ (ψ(t) − t) dt| ≤ 0.052·x^(3/2)` for every real
`x ≥ 2^25`. Downstream estimates take it as a hypothesis, like `SchoenfeldPsi`,
so they never import the pinned RH dependencies. `Legendre.P2.Primes.integratedPsiBound`
proves it from the pinned RH proof.
-/

namespace Legendre.P2.Primes

open Chebyshev

/-- The primitive used for a second partial summation of the Mangoldt sum. -/
noncomputable def integratedPsiError (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, ψ t - t

/-- The integrated Chebyshev error is at most `0.052·x^(3/2)` from `2^25` on. -/
def IntegratedPsiBound : Prop :=
  ∀ x : ℝ, 2 ^ 25 ≤ x → |integratedPsiError x| ≤ 0.052 * x ^ (3 / 2 : ℝ)

end Legendre.P2.Primes
