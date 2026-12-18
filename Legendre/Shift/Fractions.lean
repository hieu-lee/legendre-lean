import Legendre.Shift.Smooth
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

private def cf (p : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => cf p j * ((j:ℝ)-p)

private def term (p : ℝ) (j : ℕ) (x : ℝ) := cf p j * x^(p-j)

private lemma term_deriv (p : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (term p j) (-term p (j+1) x) x := by
  have hh := (Real.hasDerivAt_rpow_const (p:=p-j) (Or.inl hx.ne')).const_mul (cf p j)
  convert hh using 1
  · rfl
  · simp only [term,cf,Nat.cast_succ,← sub_sub]
    ring

def rootKernel (b d θ : ℝ) (j : ℕ) (x : ℝ) :=
  (-b) * term (1/2) j x + (-d) * term (-(1/2)) j x + θ * term 1 j x

theorem rootKernel_deriv (b d θ : ℝ) (j : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rootKernel b d θ j) (-rootKernel b d θ (j+1) x) x := by
  convert (((term_deriv (1/2) j hx).const_mul (-b)).add
    ((term_deriv (-(1/2)) j hx).const_mul (-d))).add ((term_deriv 1 j hx).const_mul θ) using 1
  · funext y
    simp only [rootKernel, Pi.add_apply]
  · unfold rootKernel
    ring

theorem rootKernel_zero (b d θ : ℝ) {x : ℝ} (hx : 0 < x) :
    rootKernel b d θ 0 x = -b * Real.sqrt x - d / Real.sqrt x + θ*x := by
  simp only [rootKernel,term,cf,Nat.cast_zero,sub_zero,one_mul,Real.rpow_one]
  rw [Real.rpow_neg hx.le,← Real.sqrt_eq_rpow]
  ring

private lemma rpow_down (p : ℝ) {x : ℝ} (hx : 0 < x) : x^(p-1) = x^p/x := by
  rw [Real.rpow_sub hx,Real.rpow_one]

private lemma third {x : ℝ} (hx : 0 < x) (b d θ : ℝ) :
    rootKernel b d θ 3 x = x^(-(5/2):ℝ) * (3*b/8 - 15*d/(8*x)) := by
  norm_num [rootKernel,term,cf]
  rw [show -(7/2:ℝ) = -(5/2:ℝ)-1 by norm_num,rpow_down _ hx]
  ring

private lemma fourth {x : ℝ} (hx : 0 < x) (b d θ : ℝ) :
    rootKernel b d θ 4 x = x^(-(7/2):ℝ) * (15*b/16 - 105*d/(16*x)) := by
  norm_num [rootKernel,term,cf]
  rw [show -(9/2:ℝ) = -(7/2:ℝ)-1 by norm_num,rpow_down _ hx]
  ring

theorem rootKernel_bounds {K b d θ : ℝ} (hK : 0 < K) (hb : 0 < b) (hd : 0 ≤ d)
    (hsep : 100*d ≤ b*K) {x : ℝ} (hlo : K ≤ x) (hhi : x ≤ 40*K) :
    b*K^(-(5/2):ℝ)/500000 ≤ rootKernel b d θ 3 x ∧
    rootKernel b d θ 3 x ≤ b*K^(-(5/2):ℝ) ∧ 0 ≤ rootKernel b d θ 4 x := by
  have hx := hK.trans_le hlo
  have hdx : d/x ≤ b/100 := by
    rw [div_le_iff₀ hx]
    linarith only [hsep, mul_le_mul_of_nonneg_left hlo hb.le]
  have hdx₀ : 0 ≤ d/x := by positivity
  have hpos : 0 < x^(-(5/2):ℝ) := Real.rpow_pos_of_pos hx _
  have hhigh : x^(-(5/2):ℝ) ≤ K^(-(5/2):ℝ) :=
    Real.rpow_le_rpow_of_nonpos hK hlo (by norm_num)
  have hc : (1:ℝ)/64000 ≤ (40:ℝ)^(-(5/2):ℝ) := by
    calc
      _ = (40:ℝ)^(-(3:ℝ)) := by rw [Real.rpow_neg (by norm_num)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hlow : K^(-(5/2):ℝ)/64000 ≤ x^(-(5/2):ℝ) := by
    calc
      _ ≤ (40:ℝ)^(-(5/2):ℝ)*K^(-(5/2):ℝ) := by
        simpa [div_eq_inv_mul] using mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hK.le (-(5/2):ℝ))
      _ = (40*K)^(-(5/2):ℝ) := (Real.mul_rpow (by norm_num) hK.le).symm
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hx hhi (by norm_num)
  rw [third hx,fourth hx]
  have hh₁ : b/4 ≤ 3*b/8 - 15*d/(8*x) := by
    rw [show 15*d/(8*x) = 15/8*(d/x) by ring]
    linarith only [hdx,hb]
  have hh₂ : 3*b/8 - 15*d/(8*x) ≤ b := by
    rw [show 15*d/(8*x) = 15/8*(d/x) by ring]
    linarith only [hdx₀,hb]
  refine ⟨?_,?_,?_⟩
  · have hh := mul_le_mul hlow hh₁ (by positivity) hpos.le
    nlinarith only [hh,mul_nonneg hb.le (Real.rpow_nonneg hK.le (-(5/2):ℝ))]
  · rw [mul_comm b]
    exact mul_le_mul hhigh hh₂ (by linarith only [hh₁,hb]) (Real.rpow_nonneg hK.le _)
  · apply mul_nonneg (Real.rpow_nonneg hx.le _)
    rw [show 105*d/(16*x) = 105/16*(d/x) by ring]
    linarith only [hdx,hb]

end
end Legendre.SquareShift
