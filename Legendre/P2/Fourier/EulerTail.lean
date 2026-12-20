import Legendre.P2.Fourier.EulerPrefix
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons

/-! The finite Euler prefix and elementary integral bounds for the tail. -/

namespace Legendre.P2.Fourier

open Finset MeasureTheory Set
noncomputable section

private theorem eulerFactor_one_le (harmonic : Bool) {p : ℝ} (hp : 1 < p) :
    1 ≤ eulerFactor harmonic p := by
  have hu : 1 ≤ (p/(p-1))^2 := by
    have h := (one_le_div (sub_pos.mpr hp)).2 (sub_le_self p zero_le_one)
    nlinarith [sq_nonneg (p/(p-1)-1)]
  unfold eulerFactor
  dsimp only
  split <;> linarith only [show 0 ≤ ((p/(p-1))^2-1)/p from div_nonneg (sub_nonneg.mpr hu) (by linarith),
    show 0 ≤ (p/(p-1))^2*(2/(p*Real.sqrt p)) from by positivity,
    show 0 ≤ (p/(p-1))^2*(1/(p^2*Real.sqrt p)+1/p^2) from by positivity]

private theorem eulerFactor_le_exp (harmonic : Bool) {p : ℝ} (hp : 4097 ≤ p) :
    eulerFactor harmonic p ≤
      Real.exp (3*p^(-2 : ℝ) + 2*(4097/4096)^2*p^(-3/2 : ℝ)) := by
  have hp' : 0 < p := by linarith
  have hm : 0 < p-1 := by linarith
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp'
  have hU₀ : p/(p-1) ≤ 4097/4096 := by
    apply (div_le_iff₀ hm).2
    linarith
  have hU := pow_le_pow_left₀ (by positivity : 0 ≤ p/(p-1)) hU₀ 2
  have hδ : ((p/(p-1))^2-1)/p ≤ 3*p^(-2 : ℝ) := by
    rw [show (-2 : ℝ) = -(↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp'.le, Real.rpow_natCast]
    rw [show ((p/(p-1))^2-1)/p = (2*p-1)/(p*(p-1)^2) by
      field_simp [hp'.ne', hm.ne']
      ring, ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (mul_pos hp' (pow_pos hm 2)) (pow_pos hp' 2)).2
    have h : (2*p-1)*p ≤ 3*(p-1)^2 := by
      nlinarith only [mul_nonneg (show 0 ≤ p-5 by linarith) hp'.le]
    calc
      (2*p-1)*p^2 = p*((2*p-1)*p) := by ring
      _ ≤ p*(3*(p-1)^2) := mul_le_mul_of_nonneg_left h hp'.le
      _ = 3*(p*(p-1)^2) := by ring
  have hR : 1/(p*Real.sqrt p) = p^(-3/2 : ℝ) := by
    have hpow : p*Real.sqrt p = p^(1+1/2 : ℝ) := by
      rw [Real.rpow_add hp', Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hpow, show (-3/2 : ℝ) = -(1+1/2) by norm_num, Real.rpow_neg hp'.le, one_div]
  have hsmall : 1/(p^2*Real.sqrt p)+1/p^2 ≤ 2/(p*Real.sqrt p) := by
    have hsp : Real.sqrt p ≤ p := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg p) hp'.le).mp
      rw [Real.sq_sqrt hp'.le, sq]
      exact le_mul_of_one_le_right hp'.le (by linarith)
    have hp₁ : 1 ≤ p := by linarith
    have h₀ : 1/(p^2*Real.sqrt p) ≤ 1/(p*Real.sqrt p) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sub_nonneg.mpr hp₁) hp'.le]) hs.le)
    have h₁ : 1/p^2 ≤ 1/(p*Real.sqrt p) :=
      one_div_le_one_div_of_le (by positivity)
        (by rw [sq]; exact mul_le_mul_of_nonneg_left hsp hp'.le)
    linarith only [h₀, h₁, show 2/(p*Real.sqrt p) = 2*(1/(p*Real.sqrt p)) by ring]
  apply le_trans _ (Real.add_one_le_exp _)
  have ht : (if harmonic then 1/(p^2*Real.sqrt p)+1/p^2 else 2/(p*Real.sqrt p)) ≤
      2*p^(-3/2 : ℝ) := by
    rw [← hR, mul_one_div]
    split
    · exact hsmall
    · exact le_rfl
  have ht' : 0 ≤ (if harmonic then 1/(p^2*Real.sqrt p)+1/p^2 else 2/(p*Real.sqrt p)) := by
    split <;> positivity
  have hterm := mul_le_mul hU ht ht' (by positivity : 0 ≤ (4097/4096 : ℝ)^2)
  unfold eulerFactor
  dsimp only
  linarith only [hterm, hδ]

private theorem sum_tail_rpow_le (S : Finset ℕ) (hS : ∀ p ∈ S, 4097 ≤ p)
    {a : ℝ} (ha : a < -1) :
    ∑ p ∈ S, (p : ℝ)^a ≤ -(4096 : ℝ)^(a+1)/(a+1) := by
  let K := S.sup id
  let T := Finset.Ico 4096 K
  have hsub : S ⊆ T.image (fun p : ℕ => p+1) := by
    intro p hp
    have hlow := hS p hp
    have hK : p ≤ K := Finset.le_sup (f := id) hp
    exact Finset.mem_image.mpr ⟨p-1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  have hcut : (0 : ℝ) < (↑(4096 : ℕ) : ℝ) := by norm_num
  have hanti : AntitoneOn (fun x : ℝ => x^a) (Set.Icc (↑(4096 : ℕ) : ℝ) (K : ℝ)) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos (hcut.trans_le hx.1) hxy
      (ha.le.trans (by norm_num))
  have hi : IntegrableOn (fun x : ℝ => x^a) (Set.Ioi (↑(4096 : ℕ) : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt ha hcut
  have hnonneg (x : ℝ) (hx : x ∈ Set.Ioi (↑(4096 : ℕ) : ℝ)) : 0 ≤ x^a :=
    Real.rpow_nonneg (hcut.trans (Set.mem_Ioi.mp hx)).le _
  calc
    _ ≤ ∑ p ∈ T.image (fun i : ℕ => i+1), (p : ℝ)^a :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ p ∈ T, (↑(p+1 : ℕ) : ℝ)^a := by
      rw [sum_image (fun i _ j _ hij => Nat.add_right_cancel hij)]
    _ ≤ ∫ x in Ioi (4096 : ℝ), x^a := by
      simpa only [Nat.cast_ofNat] using
        AntitoneOn.sum_Ico_le_integral (a := 4096) (b := K) hanti hi hnonneg
    _ = _ := integral_Ioi_rpow_of_lt ha (by norm_num)

private theorem euler_tail_le (harmonic : Bool) (S : Finset ℕ) (hS : ∀ p ∈ S, 4097 ≤ p) :
    ∏ p ∈ S, eulerFactor harmonic p ≤ 15/14 := by
  let A : ℝ := (4097/4096)^2
  let f (p : ℕ) : ℝ := 3*(p : ℝ)^(-2 : ℝ) + 2*A*(p : ℝ)^(-3/2 : ℝ)
  have hsum₀ := sum_tail_rpow_le S hS (by norm_num : (-2 : ℝ) < -1)
  have hsum₁ := sum_tail_rpow_le S hS (by norm_num : (-3/2 : ℝ) < -1)
  have h₀ : ∑ p ∈ S, (p : ℝ)^(-2 : ℝ) ≤ 1/4096 := by
    refine hsum₀.trans_eq ?_
    rw [show (-2 : ℝ)+1 = -1 by norm_num, Real.rpow_neg_one]
    norm_num
  have h₁ : ∑ p ∈ S, (p : ℝ)^(-3/2 : ℝ) ≤ 1/32 := by
    have he : (4096 : ℝ)^(-1/2 : ℝ) = 1/64 := by
      rw [show (-1/2 : ℝ) = -(1/2) by ring, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4096),
        ← Real.sqrt_eq_rpow, show (4096 : ℝ) = (64 : ℝ)^2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 64), one_div]
    refine hsum₁.trans_eq ?_
    rw [show (-3/2 : ℝ)+1 = -1/2 by norm_num, he]
    norm_num
  have hsum : ∑ p ∈ S, f p ≤ 1/15 := by
    simp only [f, sum_add_distrib, ← mul_sum]
    exact (add_le_add (mul_le_mul_of_nonneg_left h₀ (by norm_num : (0 : ℝ) ≤ 3))
      (mul_le_mul_of_nonneg_left h₁ (by dsimp [A]; positivity : 0 ≤ 2*A))).trans
      (by norm_num [A])
  have hlog : (1/15 : ℝ) ≤ Real.log (15/14) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 14/15)
    rw [show (14/15 : ℝ) = (15/14)⁻¹ by norm_num, Real.log_inv] at h
    linarith
  calc
    _ ≤ ∏ p ∈ S, Real.exp (f p) := by
      apply prod_le_prod₀
      · intro p hp
        exact zero_le_one.trans (eulerFactor_one_le harmonic (by exact_mod_cast (show 1 < p from by have := hS p hp; omega)))
      · intro p hp
        exact eulerFactor_le_exp harmonic (by exact_mod_cast hS p hp)
    _ = Real.exp (∑ p ∈ S, f p) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (Real.log (15/14)) := Real.exp_le_exp.mpr (hsum.trans hlog)
    _ = _ := Real.exp_log (by norm_num)

/-- Full finite products are bounded by 33 and 12 uniformly in their prime
support. This does not require a convergence theorem for Euler products. -/
theorem euler_product_le (harmonic : Bool) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∏ p ∈ S, eulerFactor harmonic p ≤ if harmonic then 12 else 33 := by
  let A := S.filter (fun p => p ≤ 4096)
  let B := S.filter (fun p => ¬ p ≤ 4096)
  let P := (range 4097).filter Nat.Prime
  have hA : A ⊆ P := by
    intro p hp
    obtain ⟨hpS, hcut⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hcut), hS p hpS⟩
  have hA' : ∏ p ∈ A, eulerFactor harmonic p ≤ if harmonic then 11.18 else 30.6 := by
    apply le_trans (b := ∏ p ∈ P, eulerFactor harmonic p) _ (euler_prefix_le harmonic)
    apply prod_le_prod_of_subset_of_one_le₀ hA
    · intro p hp
      exact zero_le_one.trans (eulerFactor_one_le harmonic
        (by exact_mod_cast (hS p (mem_filter.mp hp).1).one_lt))
    · intro p hp _
      exact eulerFactor_one_le harmonic (by exact_mod_cast (mem_filter.mp hp).2.one_lt)
  have hB' := euler_tail_le harmonic B (fun p hp => by have := (mem_filter.mp hp).2; omega)
  rw [← prod_filter_mul_prod_filter_not S (fun p => p ≤ 4096)]
  change (∏ p ∈ A, eulerFactor harmonic p) * ∏ p ∈ B, eulerFactor harmonic p ≤ _
  have hB₀ : 0 ≤ ∏ p ∈ B, eulerFactor harmonic p :=
    prod_nonneg fun p hp => zero_le_one.trans (eulerFactor_one_le harmonic
      (by exact_mod_cast (hS p (mem_filter.mp hp).1).one_lt))
  cases harmonic
  · change (∏ p ∈ A, eulerFactor false p) ≤ (30.6 : ℝ) at hA'
    exact (mul_le_mul hA' hB' hB₀ (by norm_num)).trans
      (show (30.6 : ℝ)*(15/14) ≤ 33 by norm_num)
  · change (∏ p ∈ A, eulerFactor true p) ≤ (11.18 : ℝ) at hA'
    exact (mul_le_mul hA' hB' hB₀ (by norm_num)).trans
      (show (11.18 : ℝ)*(15/14) ≤ 12 by norm_num)

end
end Legendre.P2.Fourier
