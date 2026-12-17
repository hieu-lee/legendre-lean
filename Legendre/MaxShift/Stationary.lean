import Legendre.MaxShift.Block
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

private lemma exp_change (x y : ℝ) : ‖e x - e y‖ ≤ 8*|x-y| := by
  have he : (e (x-y)-1)*e y = e x-e y := by rw [sub_mul,one_mul,← e_add,sub_add_cancel]
  rw [← he,norm_mul,norm_e,mul_one,e,mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hs := Real.abs_sin_le_abs (x:=2*Real.pi*(x-y)/2)
  rw [show 2*Real.pi*(x-y)/2=Real.pi*(x-y) by ring] at hs ⊢
  rw [abs_mul,abs_of_pos Real.pi_pos] at hs
  linarith only [hs,mul_le_mul_of_nonneg_right Real.pi_le_four (abs_nonneg (x-y))]

/-- Rounding the stationary center by one perturbs the exact quadratic
remainder by O(W/U+W³/U²), uniformly over all offsets in a strip. -/
private theorem tangent_remainder {u c s W U : ℝ} (hU : 0 < U)
    (hu : U ≤ u) (hc : U ≤ 2*c) (hs : |s| ≤ W) (hround : |u-c-s| ≤ 1) :
    |(u-c)^2/u - s^2/c| ≤ (2*W+1)/U + (2*W^2*(W+1))/U^2 := by
  have hu' := hU.trans_le hu
  have hc' : 0 < c := by linarith
  have hW := (abs_nonneg s).trans hs
  have hγ : |u-c| ≤ W+1 := by
    calc
      _ = |(u-c-s)+s| := by rw [sub_add_cancel]
      _ ≤ |u-c-s|+|s| := abs_add_le ..
      _ ≤ _ := by linarith
  have hs' : |(u-c)^2-s^2| ≤ 2*W+1 := by
    rw [sq_sub_sq,abs_mul]
    calc
      _ ≤ (|u-c|+|s|)*1 := mul_le_mul (abs_add_le ..) hround (abs_nonneg _) (by positivity)
      _ ≤ _ := by linarith
  have huc : U^2/2 ≤ u*c := by
    have := mul_le_mul hu (by linarith : U/2 ≤ c) (by linarith : 0 ≤ U/2) hu'.le
    linarith
  have hδ : |s^2*(u-c)| ≤ W^2*(W+1) := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hs 2) hγ (abs_nonneg _) (sq_nonneg _)
  calc
    _ = |((u-c)^2-s^2)/u - s^2*(u-c)/(u*c)| := by congr 1; field_simp; ring
    _ ≤ |((u-c)^2-s^2)/u| + |s^2*(u-c)/(u*c)| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_div,abs_div,abs_of_pos hu',abs_of_pos (mul_pos hu' hc')]
      refine add_le_add (div_le_div₀ (by linarith : 0 ≤ 2*W+1) hs' hU hu) ?_
      refine (div_le_div₀ (by positivity : 0 ≤ W^2*(W+1)) hδ (by positivity : 0 < U^2/2) huc).trans_eq ?_
      ring

/-- Reciprocal phase to dual square-root phase, with the integer tangent
removed exactly and the floor-induced perturbation quantitatively bounded.
`s` is the fixed signed offset from the integral stationary center. -/
theorem stationary_change {u k ℓ : ℕ} {A U W s θ : ℝ}
    (hA : 0 < A) (hl : 0 < ℓ) (hk : 0 < k) (hU : 0 < U)
    (hu : U ≤ u) (hc : U ≤ 2*(Real.sqrt (A/ℓ)*Real.sqrt k))
    (hs : |s| ≤ W) (hround : |(u:ℝ)-Real.sqrt (A/ℓ)*Real.sqrt k-s| ≤ 1) :
    ‖e (A*k/u-θ*k) - e ((2*ℓ*Real.sqrt (A/ℓ))*Real.sqrt k +
      (ℓ*s^2/Real.sqrt (A/ℓ))/Real.sqrt k-θ*k)‖ ≤
      8*ℓ*((2*W+1)/U+(2*W^2*(W+1))/U^2) := by
  let c := Real.sqrt (A/ℓ)*Real.sqrt k
  have hℓ : 0 < (ℓ:ℝ) := by exact_mod_cast hl
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hf : 0 < Real.sqrt (A/ℓ) := by positivity
  have hkf : 0 < Real.sqrt k := by positivity
  have hu' := hU.trans_le hu
  have hmain : (ℓ:ℝ)*c^2 = A*k := by
    rw [show c^2 = (A/ℓ)*k by dsimp [c]; rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]]
    field_simp
  have hi : e (A*k/u-θ*k) = e ((A*k/u-θ*k)+↑(ℓ*u)) := by rw [e_add,e_nat,mul_one]
  rw [hi]
  apply (exp_change _ _).trans
  have hx : (A*k/u-θ*k)+(↑(ℓ*u):ℝ)-
      ((2*ℓ*Real.sqrt (A/ℓ))*Real.sqrt k+(ℓ*s^2/Real.sqrt (A/ℓ))/Real.sqrt k-θ*k) =
      (ℓ:ℝ)*((u-c)^2/u - s^2/c) := by
    push_cast
    rw [←hmain,show (2*ℓ*Real.sqrt (A/ℓ))*Real.sqrt k = 2*ℓ*c by dsimp [c]; ring,
      show (ℓ*s^2/Real.sqrt (A/ℓ))/Real.sqrt k = ℓ*s^2/c by dsimp [c]; ring]
    have hc' : 0 < c := mul_pos hf hkf
    field_simp
    ring
  rw [hx,abs_mul,abs_of_pos hℓ,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tangent_remainder hU hu hc hs hround) hℓ.le) (by norm_num)

end
end Legendre.SquareShift
