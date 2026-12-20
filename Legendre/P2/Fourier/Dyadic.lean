import Legendre.P2.Fourier.Price
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Field.GeomSum

/-! Dyadic shell sums and their uniform evaluation on a log-window ray. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

/-- The dyadic shell ratio `2^(-p)`. -/
def shellRatio (p : ℝ) : ℝ := (2 : ℝ)^(-p)

private theorem shellRatio_pos (p : ℝ) : 0 < shellRatio p := by
  unfold shellRatio
  positivity

private theorem shellRatio_lt_one {p : ℝ} (hp : 0 < p) : shellRatio p < 1 := by
  unfold shellRatio
  exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hp)

/-- The affine full Gram majorant with the three small-shell corrections. -/
def shellGram (j : ℕ) : ℝ :=
  0.694*((j : ℝ)+1)+1.48 -
    (if j = 0 then 1.17 else 0) -
    (if j = 1 then 0.36 else 0) -
    (if j = 2 then 0.14 else 0)

theorem hasSum_dyadic (ge : Bool) {p : ℝ} (hp : 0 < p) :
    HasSum (fun j : ℕ => (if ge then shellGram j else 1) * shellRatio p ^ j)
      (dyadicSum ge p) := by
  let z := shellRatio p
  have hz := shellRatio_pos p
  have hlt := shellRatio_lt_one hp
  have hnorm : ‖z‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hz]
  have hgeom : HasSum (fun j : ℕ => z ^ j) (1/(1-z)) := by
    simpa only [one_div] using hasSum_geometric_of_lt_one hz.le hlt
  cases ge
  · simpa [dyadicSum, shellRatio, z] using hgeom
  · have hj : HasSum (fun j : ℕ => (j : ℝ)*z^j) (z/(1-z)^2) := by
      simpa using hasSum_coe_mul_geometric_of_norm_lt_one hnorm
    have hlin := (hj.mul_left (0.694 : ℝ)).add (hgeom.mul_left (0.694+1.48))
    have hterm (k : ℕ) (c : ℝ) :
        HasSum (fun j => (if j = k then c else 0)*z^j) (c*z^k) := by
      convert hasSum_ite_eq k (c*z^k) using 1
      ext j
      by_cases hjk : j = k
      · subst j
        simp
      · simp [hjk]
    have h := ((hlin.sub (hterm 0 1.17)).sub (hterm 1 0.36)).sub (hterm 2 0.14)
    have hden : 1-z ≠ 0 := ne_of_gt (sub_pos.mpr hlt)
    have hinv : 1/(1-z) = (1-z)/(1-z)^2 := by
      rw [sq, div_mul_eq_div_div, div_self hden]
    have hmain : (0.694/(1-z) + 1.48)/(1-z) =
        0.694*(z/(1-z)^2) + (0.694+1.48)*(1/(1-z)) := by
      rw [add_div, div_div, ← sq, show 1.48/(1-z) = 1.48*(1/(1-z)) by
        simp only [div_eq_mul_inv, one_mul]]
      rw [hinv]
      simp only [div_eq_mul_inv]
      ring
    convert h using 1
    · ext j
      change shellGram j * z^j = _
      unfold shellGram
      ring
    · change (0.694/(1-z) + 1.48)/(1-z) - 1.17 - 0.36*z - 0.14*z^2 = _
      simp only [hmain, pow_zero, pow_one, mul_one]

/-- The geometric sum truncated to a finite number of prime shells. -/
theorem sum_dyadic_le {p d : ℝ} (hp : 0 < p) {N : ℕ} (hN : (N : ℝ) ≤ 1+d/Real.log 2) :
    ∑ j ∈ range N, shellRatio p^j ≤
      (1-Real.exp (-p*(Real.log 2+d)))/(1-shellRatio p) := by
  let z := shellRatio p
  have hz := shellRatio_pos p
  have hz' := shellRatio_lt_one hp
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hd : (N : ℝ)*Real.log 2 ≤ Real.log 2+d := by
    have h := mul_le_mul_of_nonneg_right hN hlog.le
    rwa [add_mul, one_mul, div_mul_cancel₀ _ hlog.ne'] at h
  have he : Real.exp (-p*(Real.log 2+d)) ≤ z^N := by
    rw [← Real.rpow_natCast, show z = Real.exp (Real.log 2 * -p) by
      exact Real.rpow_def_of_pos (by norm_num) _,
      Real.rpow_def_of_pos (Real.exp_pos _) _, Real.log_exp]
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr hp.le)]
  change ∑ j ∈ range N, z^j ≤ _
  rw [geom_sum_eq hz'.ne N]
  rw [show z^N-1 = -(1-z^N) by ring, show z-1 = -(1-z) by ring, neg_div_neg_eq]
  exact div_le_div_of_nonneg_right (sub_le_sub_left he _) (sub_nonneg.mpr hz'.le)

/-- The log-window power is absorbed when the exponent at the evaluation point
is at least as negative as the power. -/
theorem rpow_mul_exp_le_at_left {l L P E : ℝ} (hl : 0 < l) (hL : l ≤ L)
    (hP : 0 ≤ P) (hE : E*l ≤ -P) :
    L^P * Real.exp (E*L) ≤ l^P * Real.exp (E*l) := by
  have hL' := hl.trans_le hL
  rw [Real.rpow_def_of_pos hL', Real.rpow_def_of_pos hl, ← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog : Real.log L - Real.log l ≤ (L-l)/l := by
    have h := Real.log_le_sub_one_of_pos (div_pos hL' hl)
    rw [Real.log_div hL'.ne' hl.ne'] at h
    rwa [sub_div, div_self hl.ne']
  have h₁ := mul_le_mul_of_nonneg_right hlog hP
  have h₂ : P/l ≤ -E := by
    apply (div_le_iff₀ hl).2
    linarith
  have h₃ := mul_le_mul_of_nonneg_right h₂ (sub_nonneg.mpr hL)
  have he : ((L-l)/l)*P = P/l*(L-l) := by ring
  linarith only [h₁, h₃, he]

/-- The finite-shell saving can grow by at most `L/l` along a ray. -/
theorem finite_saving_le {l L a b : ℝ} (hl : 0 < l) (hL : l ≤ L)
    (ha : 0 ≤ a) :
    1-Real.exp (-(a+b*L)) ≤ L/l*(1-Real.exp (-(a+b*l))) := by
  let w := l/L
  have hL' := hl.trans_le hL
  have hw : 0 < w := div_pos hl hL'
  have hw' : w ≤ 1 := (div_le_one hL').2 hL
  have h := convexOn_exp.2 (Set.mem_univ (-(a+b*L))) (Set.mem_univ 0)
    hw.le (sub_nonneg.mpr hw') (show w+(1-w) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have hwL : w*L = l := by dsimp [w]; exact div_mul_cancel₀ _ hL'.ne'
  have harg : w * (-(a+b*L)) ≥ -(a+b*l) := by
    have h₀ : w*a ≤ a := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hw' ha
    rw [show w * -(a+b*L) = -(w*a + b*(w*L)) by ring, hwL]
    linarith only [h₀]
  have hb := (Real.exp_le_exp.mpr harg).trans h
  have hh : w*(1-Real.exp (-(a+b*L))) ≤ 1-Real.exp (-(a+b*l)) := by linarith
  have hrec : 1/w = L/l := by dsimp [w]; rw [one_div, inv_div]
  rw [← hrec]
  calc
    _ = (1/w)*(w*(1-Real.exp (-(a+b*L)))) := by rw [← mul_assoc, one_div_mul_cancel hw.ne', one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

end
end Legendre.P2.Fourier
