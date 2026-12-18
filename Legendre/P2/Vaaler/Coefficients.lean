-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Vaaler/Coefficients.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Vaaler.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Bounds for the Vaaler coefficients

This is the coefficient estimate in the section on finite trigonometric interpolation of
`VAALER_PROOF.md`. The tangent inequality on the first half of the period and reflection
give both bounds for the real weight.
-/

namespace Legendre.P2.Vaaler

theorem weight_reflect (s : ℝ) : weight (1 - s) = 1 - weight s := by
  simp only [weight, Real.cot_eq_cos_div_sin, mul_sub, mul_one, Real.cos_pi_sub,
    Real.sin_pi_sub]
  ring

private theorem weight_half {s : ℝ} (h0 : 0 < s) (hs : s ≤ 1 / 2) :
    0 ≤ weight s ∧ weight s ≤ 1 := by
  have hx : 0 < Real.pi * s := mul_pos Real.pi_pos h0
  have hhalf : Real.pi * s ≤ Real.pi / 2 := by nlinarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hcos := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hhalf⟩
  have hlo : 0 ≤ Real.pi * s * Real.cot (Real.pi * s) := by
    rw [Real.cot_eq_cos_div_sin]
    exact mul_nonneg hx.le (div_nonneg hcos hsin.le)
  have hhi : Real.pi * s * Real.cot (Real.pi * s) ≤ 1 := by
    rcases lt_or_eq_of_le hhalf with h | h
    · have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
      have ht := Real.le_tan hx.le h
      rw [Real.tan_eq_sin_div_cos] at ht
      rw [Real.cot_eq_cos_div_sin, ← mul_div_assoc, div_le_iff₀ hsin, one_mul]
      exact (le_div_iff₀ hc).mp ht
    · rw [h, Real.cot_eq_cos_div_sin, Real.cos_pi_div_two]
      norm_num
  have hs' : 0 ≤ 1 - s := by linarith
  unfold weight
  constructor
  · nlinarith [mul_nonneg hs' hlo]
  · nlinarith [mul_le_mul_of_nonneg_left hhi hs']

theorem weight_bounds {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    0 ≤ weight s ∧ weight s ≤ 1 := by
  by_cases hs : s ≤ 1 / 2
  · exact weight_half h0 hs
  · have h := weight_half (s := 1 - s) (by linarith) (by linarith)
    rw [weight_reflect] at h
    constructor <;> linarith [h.1, h.2]

theorem norm_coeff_le (K : ℕ) (k : ℤ) (hk : 1 ≤ |(k : ℝ)|) (hK : |(k : ℝ)| ≤ (K : ℝ)) :
    ‖coeff K k‖ ≤ 1 / (2 * Real.pi * |(k : ℝ)|) := by
  have hn : 0 < (K : ℝ) + 1 := by positivity
  have hw := weight_bounds (s := |(k : ℝ)| / (K + 1))
    (div_pos (by linarith) hn) ((div_lt_one hn).2 (by linarith))
  simp only [coeff, norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hw.1, norm_mul, Complex.norm_I, mul_one, Complex.norm_two,
    abs_of_pos Real.pi_pos, Complex.norm_intCast]
  exact div_le_div_of_nonneg_right hw.2 (by positivity)

end Legendre.P2.Vaaler
