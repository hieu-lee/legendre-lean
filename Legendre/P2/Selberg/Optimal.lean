-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Selberg/Optimal.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.

import Legendre.P2.Selberg.Quadratic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Minimum of the finite Selberg quadratic form

For normalized real weights on a divisor-closed squarefree support, the Cauchy–Schwarz
inequality in the diagonal coordinates gives the lower bound `1 / gram D`. Together with
`quadratic_eq` this identifies the minimum attained by the weights of §3 of
`V3_review_lowest/R3_AUDIT.md`.
-/

section

namespace Legendre.P2.Selberg

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Every normalized real weight has quadratic form at least the reciprocal Gram sum. -/
theorem quadratic_min (D : Finset ℕ) (h1 : 1 ∈ D)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k)
    (w : ℕ → ℝ) (hw : w 1 = 1) :
    1 / gram D ≤ ∑ a ∈ D, ∑ b ∈ D, w a * w b / (Nat.lcm a b : ℝ) := by
  let v (k : ℕ) : ℝ := ∑ d ∈ D with k ∣ d, w d / (d : ℝ)
  have hnorm : (∑ k ∈ D, (μ k : ℝ) * v k) = 1 := by
    calc
      _ = ∑ d ∈ D, (∑ k ∈ D with k ∣ d, (μ k : ℝ)) * (w d / (d : ℝ)) := by
        simp_rw [v, mul_sum, sum_mul, sum_filter]
        exact sum_comm
      _ = ∑ d ∈ D, (if d = 1 then (1 : ℝ) else 0) * (w d / (d : ℝ)) := by
        refine sum_congr rfl fun d hd => ?_
        rw [filter_dvd_eq_divisors D hclosed hd (hsq d hd).ne_zero, sum_moebius_divisors_real]
      _ = 1 := by simp [ite_mul, h1, hw]
  rw [quadratic_diagonal D hclosed (fun k hk => (hsq k hk).ne_zero)]
  change 1 / gram D ≤ ∑ k ∈ D, (k.totient : ℝ) * (v k) ^ 2
  have hpos (k : ℕ) (hk : k ∈ D) : 0 < 1 / (k.totient : ℝ) := by
    apply one_div_pos.mpr
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hsq k hk).ne_zero)
  have hcs := sq_sum_div_le_sum_sq_div D (fun k => (μ k : ℝ) * v k) hpos
  rw [hnorm, one_pow] at hcs
  refine hcs.trans (sum_le_sum fun k hk => ?_)
  have hμ : (μ k : ℝ) ^ 2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree (hsq k hk)
  simp [mul_pow, hμ, div_eq_mul_inv, mul_comm]

end Legendre.P2.Selberg
