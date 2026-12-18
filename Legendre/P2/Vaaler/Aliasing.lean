-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Vaaler/Aliasing.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Vaaler.Coefficients

/-!
# Aliasing at interpolation nodes
This proves the two-frequency coefficient calculation used in the finite
Fourier interpolation argument in R1, audit_lemma_b and R4, VAALER_PROOF.
-/

noncomputable section
open Complex Finset
namespace Legendre.P2.Vaaler

/-- Frequencies differing by the number of nodes have complementary weights. -/
theorem alias_weight (K r : ℕ) (hr : r < K) :
    weight (|(↑r - ↑K : ℝ)| / ((K:ℝ)+1)) =
      1 - weight (|((r+1:ℕ):ℝ)| / ((K:ℝ)+1)) := by
  rw [abs_of_nonpos (by exact_mod_cast (Int.sub_nonpos_of_le (by omega) : (r:ℤ) - K ≤ 0)),
    abs_of_nonneg (by positivity), ← weight_reflect]
  congr 1
  push_cast
  field_simp
  ring

/-- The coefficient obtained by identifying the frequencies modulo the number of nodes. -/
private theorem alias_value (K r : ℕ) (hr : r < K) :
    coeff K (r+1:ℕ) + coeff K ((r:ℤ)-K) =
      -(Real.cot (Real.pi * (((r+1:ℕ):ℝ) / ((K:ℝ)+1))) : ℂ) /
        (2 * ((K:ℂ)+1) * I) := by
  unfold coeff
  simp only [Int.cast_natCast, Int.cast_sub]
  rw [alias_weight K r hr, abs_of_nonneg (by positivity)]
  have hk : (r:ℂ) - K ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt hr))
  have hN : (K:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero K
  have hR : (r:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  unfold weight
  push_cast
  field_simp [Real.pi_ne_zero, hk, hN, hR, I_ne_zero]
  ring

private theorem cot_character (s : ℝ) (hs : 0 < s) (hs' : s < 1) :
    (Real.cot (Real.pi*s) : ℂ) * (character s - 1) = I * (character s + 1) := by
  have hsine : Real.sin (Real.pi*s) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hs)
      (by simpa using mul_lt_mul_of_pos_left hs' Real.pi_pos)).ne'
  apply Complex.ext <;>
    simp only [character, mul_assoc (2:ℝ) Real.pi s, mul_re, mul_im, add_re, sub_re,
      add_im, sub_im, ofReal_re, ofReal_im, I_re, I_im, one_re, one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      zero_mul, one_mul, zero_add, add_zero, sub_zero, zero_sub, Real.cot_eq_cos_div_sin,
      Real.sin_two_mul]
  · rw [Real.cos_two_mul_eq_one_sub]
    field_simp [hsine] ; ring
  · rw [Real.cos_two_mul]
    field_simp [hsine] ; ring

theorem alias_difference (K r : ℕ) (hr : r < K) :
    (coeff K (r+1:ℕ) + coeff K ((r:ℤ)-K)) *
        (character ((((r+1:ℕ):ℝ)/((K:ℝ)+1))) - 1) =
    -(character ((((r+1:ℕ):ℝ)/((K:ℝ)+1))) + 1) / (2 * ((K:ℂ)+1)) := by
  rw [alias_value K r hr]
  have h := cot_character ((((r+1:ℕ):ℝ)/((K:ℝ)+1))) (by positivity)
    (by apply (div_lt_one (by positivity)).2; exact_mod_cast (Nat.succ_lt_succ hr))
  have hN : (K:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero K
  rw [div_mul_eq_mul_div, neg_mul, h]
  field_simp [I_ne_zero, hN]

end Legendre.P2.Vaaler
