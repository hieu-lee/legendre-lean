import Legendre.P2.Fourier.Dyadic

/-! Individual ray terms with finite-shell and Gram corrections. -/

namespace Legendre.P2.Fourier

noncomputable section

/-- The finite-shell correction costs one additional power of the log-window
size when evaluated at the left endpoint. -/
theorem finite_shell_ray_le {l L P E a b : ℝ} (hl : 0 < l) (hL : l ≤ L)
    (hP : 0 ≤ P) (hE : E*l ≤ -(P+1)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    L^P * Real.exp (E*L) * (1-Real.exp (-(a+b*L))) ≤
      l^P * Real.exp (E*l) * (1-Real.exp (-(a+b*l))) := by
  have hL' := hl.trans_le hL
  have hs : 0 ≤ 1-Real.exp (-(a+b*l)) := by
    apply sub_nonneg.mpr
    exact Real.exp_le_one_iff.mpr (by linarith [mul_nonneg hb hl.le])
  have h := rpow_mul_exp_le_at_left hl hL (by linarith : 0 ≤ P+1) hE
  calc
    _ ≤ L^P * Real.exp (E*L) * (L/l*(1-Real.exp (-(a+b*l)))) :=
      mul_le_mul_of_nonneg_left (finite_saving_le hl hL ha) (by positivity)
    _ = (L^(P+1) * Real.exp (E*L)) * ((1-Real.exp (-(a+b*l)))/l) := by
      rw [Real.rpow_add hL', Real.rpow_one]
      ring
    _ ≤ (l^(P+1) * Real.exp (E*l)) * ((1-Real.exp (-(a+b*l)))/l) :=
      mul_le_mul_of_nonneg_right h (div_nonneg hs hl.le)
    _ = _ := by rw [Real.rpow_add hl, Real.rpow_one]; field_simp

/-- Applying a finite geometric cap at the evaluation point is safe as soon
as the stronger decay condition holds there. -/
theorem odd_shell_ray_le {l L P E a b : ℝ} (hl : 0 < l) (hL : l ≤ L)
    (hP : 0 ≤ P) (hE : E*l ≤ -P) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    L^P * Real.exp (E*L) * (1-Real.exp (-(a+b*L))) ≤
      l^P * Real.exp (E*l) *
        (if E*l ≤ -(P+1) then 1-Real.exp (-(a+b*l)) else 1) := by
  split
  · exact finite_shell_ray_le hl hL hP (by assumption) ha hb
  · rw [mul_one]
    refine (mul_le_of_le_one_right (by positivity [hl.trans_le hL]) (by linarith [Real.exp_pos (-(a+b*L))])).trans ?_
    exact rpow_mul_exp_le_at_left hl hL hP hE

/-- Using a log-proportional lower Gram bound can only improve ray decay. -/
theorem gram_shell_ray_le {l L P E G : ℝ} (hl : 0 < l) (hL : l ≤ L)
    (hP : 0 ≤ P) (hE : E*l ≤ -P) (hG : 0 < G) :
    (L^P * Real.exp (E*L))/(G*L)^2 ≤
      (l^P * Real.exp (E*l))/(G*l)^2 := by
  have hL' := hl.trans_le hL
  calc
    _ ≤ (l^P * Real.exp (E*l))/(G*L)^2 :=
      div_le_div_of_nonneg_right (rpow_mul_exp_le_at_left hl hL hP hE) (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hL hG.le) _)

end
end Legendre.P2.Fourier
