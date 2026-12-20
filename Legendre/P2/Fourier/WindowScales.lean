import Legendre.P2.Fourier.Price
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! The exact square-window scaling and the rounded spacing coefficients. -/

namespace Legendre.P2.Fourier

noncomputable section

theorem exp_logSquare_half {n : ℕ} (hn : 0 < n) :
    Real.exp (Real.log ((n : ℝ)^2)/2) = n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Real.log_pow, show (↑(2 : ℕ) : ℝ) * Real.log n / 2 = Real.log n by norm_num,
    Real.exp_log hn']

theorem windowScale_bounds {n : ℕ} (hL : 200 ≤ Real.log ((n : ℝ)^2)) :
    128 ≤ (n : ℝ) ∧ 0 < shiftLength n ∧ 0 < shortLength n := by
  have hn : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    subst n
    norm_num at hL
  have hlog : 7*Real.log 2 ≤ Real.log ((n : ℝ)^2)/2 := by
    linarith [Real.log_two_lt_d9]
  have htwo : Real.exp (7*Real.log 2) = 128 := by
    rw [show Real.exp (7*Real.log 2) = Real.exp (Real.log 2)^7 from Real.exp_nat_mul _ 7,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h := Real.exp_le_exp.mpr hlog
  rw [htwo, exp_logSquare_half hn] at h
  have hpos : (0 : ℝ) < n := by linarith
  exact ⟨h, by unfold shiftLength; positivity, by unfold shortLength; positivity⟩

/-- In the odd case the shift length and parity modulus cancel in the
coefficient. In the even lattice case the shift contributes (2^{-1/4})
in the price instead, so the rounded coefficient is (2.84). -/
theorem cusp_multiplier_le {n : ℕ} (hn : 128 ≤ (n : ℝ)) (ge : Bool) :
    Real.sqrt 8 * (1+2/(n : ℝ))^(1/4 : ℝ) *
      (if ge then 1 else (2 : ℝ)^(-1/4 : ℝ)) ≤ if ge then 2.84 else 2.39 := by
  have hn' : (0 : ℝ) < n := by linarith
  have hsmall : 1+2/(n : ℝ) ≤ 65/64 := by
    have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (0:ℝ)<128) hn
    linarith
  have hpos : 0 < 1+2/(n : ℝ) := by positivity
  have hpow (u : ℝ) (hu : 0 < u) (a : ℝ) : (u^a)^4 = u^(4*a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, mul_comm]
    norm_num
  have hs : (Real.sqrt 8)^4 = 64 := by
    rw [show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
    norm_num
  cases ge
  · simp only [Bool.false_eq_true, ite_false]
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    simp only [mul_pow]
    rw [hs, hpow _ hpos, hpow _ (by norm_num : (0:ℝ)<2)]
    norm_num [Real.rpow_neg_one]
    linarith
  · simp only [ite_true, mul_one]
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    simp only [mul_pow]
    rw [hs, hpow _ hpos]
    norm_num
    linarith

theorem harmonic_multiplier_le (ge : Bool) :
    Real.sqrt (2/(Real.pi*(if ge then 1 else 2))) *
      (if ge then 1 else Real.sqrt 2) ≤ 1 := by
  have hπ := Real.pi_gt_three
  cases ge
  · simp only [Bool.false_eq_true, ite_false]
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    field_simp [Real.pi_ne_zero]
    linarith
  · simp only [ite_true, mul_one]
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    simpa using (div_le_one Real.pi_pos).2 (show (2 : ℝ) ≤ Real.pi by linarith)

end
end Legendre.P2.Fourier
