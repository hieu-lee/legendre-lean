import Legendre.P2.Tree.AnchorPackedFinite
import Legendre.P2.Tree.AnchorReciprocal

namespace Legendre.P2.Tree
open Real

private theorem exp_nat_lower (n : ℕ) : (2.718 : ℝ)^n ≤ exp (n : ℝ) := by
  rw [show exp (n : ℝ) = exp 1 ^ n by rw [← exp_nat_mul, mul_one]]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _

private theorem reciprocal_of_large (hS : ExplicitMertens.SchoenfeldPsi)
    (hR : Primes.IntegratedPsiBound) {z : ℝ} (hz : 32768 < z) :
    |centeredReciprocal z| ≤ 1 / log z^3 := by
  rcases le_or_gt z 33554433 with hf | ha
  · exact Anchor.reciprocal_finite_eleven hz hf
  · apply centeredReciprocal_analytic_one hS hR
    norm_num
    exact ha.le

/-- The strict reciprocal-error tier above log cutoff 11. -/
theorem centeredReciprocal_eleven (hS : ExplicitMertens.SchoenfeldPsi)
    (hR : Primes.IntegratedPsiBound) {z : ℝ} (hz₀ : 0 < z) (hz : 11 ≤ log z) :
    |centeredReciprocal z| ≤ 1 / log z^3 := by
  have hex : (2.718 : ℝ)^11 ≤ exp 11 := exp_nat_lower 11
  exact reciprocal_of_large hS hR
    (((by norm_num : (32768 : ℝ) < (2.718 : ℝ)^11).trans_le hex).trans_le
      ((le_log_iff_exp_le hz₀).mp hz))

/-- The strict reciprocal-error tier above log cutoff 7. -/
theorem centeredReciprocal_seven (hS : ExplicitMertens.SchoenfeldPsi)
    (hR : Primes.IntegratedPsiBound) {z : ℝ} (hz₀ : 0 < z) (hz : 7 ≤ log z) :
    |centeredReciprocal z| ≤ 2.5 / log z^3 := by
  rcases le_or_gt z 32768 with hf | ha
  · have hex : (2.718 : ℝ)^7 ≤ exp 7 := exp_nat_lower 7
    exact Anchor.reciprocal_finite_seven
      (((by norm_num : (1024 : ℝ) < (2.718 : ℝ)^7).trans_le hex).trans_le
        ((le_log_iff_exp_le hz₀).mp hz)) (hf.trans (by norm_num))
  · have hlog : 0 < log z := by linarith
    exact (reciprocal_of_large hS hR ha).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

end Legendre.P2.Tree
