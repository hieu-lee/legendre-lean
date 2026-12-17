import Legendre.MaxShift.Scale
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

def tangentRadius (P : ℝ) (ℓ : ℕ) := ⌊P^5300/ℓ⌋₊

def cellKernel (A θ : ℝ) (a z U ℓ : ℕ) (s : ℤ) :=
  ∑ k ∈ (Ioc a z).filter (fun k => U < ordinate A ℓ s k ∧ ordinate A ℓ s k ≤ 2*U),
    e (A*k/(ordinate A ℓ s k)-θ*k)

private theorem cell_all_scales {P A θ : ℝ} {a z ℓ U g : ℕ} (s : ℤ)
    (hP : 64 ≤ P) (hA : 0 < A) (hl : 0 < ℓ) (hA' : 4*A ≤ (U:ℝ)^2)
    (hs : |(s:ℝ)| ≤ tangentRadius P ℓ)
    (hUlo : P^9800 ≤ (U:ℝ)) (hUhi : (U:ℝ) ≤ P^10000)
    (hℓ : (ℓ:ℝ) ≤ P^350) (hz : (z:ℝ) ≤ P^5240)
    (hg : P^5250 ≤ (2:ℝ)^g) (hg' : 10000*((g:ℝ)+1) ≤ P^2) :
    ‖cellKernel A θ a z U ℓ s‖ ≤ P^4413 := by
  have hp : 0 < P := by linarith
  have hP' : 1 ≤ P := by linarith
  have hℓ' : 1 ≤ (ℓ:ℝ) := by exact_mod_cast hl
  have hℓ₀ : 0 < (ℓ:ℝ) := by exact_mod_cast hl
  have hU' : 0 < (U:ℝ) := (pow_pos hp _).trans_le hUlo
  let B := A/ℓ
  let L := (U:ℝ)^2/(4*B)
  let W := (tangentRadius P ℓ:ℝ)
  have hB : 0 < B := div_pos hA hℓ₀
  have hL1 : 1 ≤ L := by
    apply (le_div_iff₀ (show 0 < 4*B by positivity)).mpr
    have hb : B ≤ A := div_le_self hA.le hℓ'
    linarith only [hb,hA']
  have hsc : 4*B*L = (U:ℝ)^2 := by dsimp [L]; field_simp
  have hW : W ≤ P^5300 := (Nat.floor_le (show 0 ≤ P^5300/(ℓ:ℝ) by positivity)).trans (div_le_self (by positivity) hℓ')
  by_cases hL : L ≤ P^5250
  · exact stationary_cell_scaled s hP hA hl hL1 hsc hs hW hUlo hUhi hℓ hz hL hg hg'
  have ht : 1 ≤ P^5300 := one_le_pow₀ hP'
  have hsmall : 2*(W+1) ≤ (U:ℝ) := by
    calc
      _ ≤ 4*P^5300 := by linarith only [ht,hW]
      _ ≤ P^5300*P := by nlinarith only [mul_nonneg (pow_nonneg hp.le 5300) (show 0 ≤ P-4 by linarith)]
      _ = P^5301 := (pow_succ P _).symm
      _ ≤ _ := (pow_le_pow_right₀ hP' (by decide : 5301 ≤ 9800)).trans hUlo
  have he : (Ioc a z).filter (fun k => U < ordinate A ℓ s k ∧ ordinate A ℓ s k ≤ 2*U) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hx,hy⟩ := mem_filter.mp hk
    have hu : (U:ℝ) ≤ ordinate A ℓ s k := by exact_mod_cast hy.1.le
    have hr := ordinate_round A ℓ s k (Nat.zero_lt_of_lt hy.1)
    have hb : (U:ℝ) ≤ 2*(Real.sqrt B*Real.sqrt k) := by
      obtain ⟨ha',hb'⟩ := abs_le.mp hr
      obtain ⟨hs',hs''⟩ := abs_le.mp hs
      change _ ≤ (tangentRadius P ℓ:ℝ) at hs''
      change _ ≤ W at hs''
      change _ ≤ _ at hb'
      dsimp [B]
      linarith only [hu,hb',hs'',hsmall]
    have hsq := pow_le_pow_left₀ hU'.le hb 2
    rw [mul_pow,mul_pow,Real.sq_sqrt hB.le,Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    have hkl : L ≤ (k:ℝ) := by apply le_of_mul_le_mul_left ?_ hB; linarith only [hsq,hsc]
    exact hL (hkl.trans ((Nat.cast_le.mpr (mem_Ioc.mp hx).2).trans (hz.trans (pow_le_pow_right₀ hP' (by decide : 5240 ≤ 5250)))))
  unfold cellKernel
  rw [he,sum_empty,norm_zero]
  positivity

/-- Total contribution of *all* integral stationary offsets in each
resonant strip at the critical reciprocal scales. Uniform in arbitrary
real linear twist θ and truncation (a,z]. No numerical windows checked. -/
theorem near_bound {P A θ : ℝ} {a z R U g : ℕ}
    (hP : 64 ≤ P) (hA : 0 < A) (hA' : 4*A ≤ (U:ℝ)^2)
    (hUlo : P^9800 ≤ (U:ℝ)) (hUhi : (U:ℝ) ≤ P^10000)
    (hR : (R:ℝ) ≤ P^350) (hz : (z:ℝ) ≤ P^5240)
    (hg : P^5250 ≤ (2:ℝ)^g) (hg' : 10000*((g:ℝ)+1) ≤ P^2) :
    ‖∑ ℓ ∈ Icc 1 R, ∑ j ∈ range (2*tangentRadius P ℓ+1),
      cellKernel A θ a z U ℓ ((j:ℤ)-(tangentRadius P ℓ:ℤ))‖ ≤ P^9716 := by
  have hp : 0 < P := by linarith
  have hP' : 1 ≤ P := by linarith
  have pm {i j : ℕ} (h : i ≤ j) : P^i ≤ P^j := pow_le_pow_right₀ hP' h
  have hrow (ℓ : ℕ) (hl : ℓ ∈ Icc 1 R) :
      ‖∑ j ∈ range (2*tangentRadius P ℓ+1), cellKernel A θ a z U ℓ ((j:ℤ)-(tangentRadius P ℓ:ℤ))‖ ≤
        (2*(P^5300*(1/(ℓ:ℝ)))+1)*P^4413 := by
    have hl0 : 0 < ℓ := (mem_Icc.mp hl).1
    have hℓ' : (ℓ:ℝ) ≤ P^350 := (Nat.cast_le.mpr (mem_Icc.mp hl).2).trans hR
    have hc (j : ℕ) (hj : j ∈ range (2*tangentRadius P ℓ+1)) :=
      cell_all_scales (a:=a) (θ:=θ) ((j:ℤ)-(tangentRadius P ℓ:ℤ)) hP hA hl0 hA' (by
        have he : j ≤ 2*tangentRadius P ℓ := by have := mem_range.mp hj; omega
        push_cast
        rw [abs_le]
        exact_mod_cast (show -(tangentRadius P ℓ:ℤ) ≤ (j:ℤ)-(tangentRadius P ℓ:ℤ) ∧
          (j:ℤ)-(tangentRadius P ℓ:ℤ) ≤ tangentRadius P ℓ by omega)) hUlo hUhi hℓ' hz hg hg'
    refine (norm_sum_le _ _).trans ((sum_le_sum hc).trans ?_)
    simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have hw : (tangentRadius P ℓ:ℝ) ≤ P^5300/ℓ := Nat.floor_le (by positivity)
    rw [show P^5300*(1/(ℓ:ℝ))=P^5300/ℓ by ring]; linarith only [hw]
  have hsize : (R:ℝ) ≤ (2:ℝ)^g := hR.trans ((pm (by decide : 350 ≤ 5250)).trans hg)
  have hd : harmonic R ≤ (g:ℝ)+1 := by
    apply (le_trans ?_ (harmonic_dyadic g))
    exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (by exact_mod_cast hsize)) (by intros; positivity)
  have hc : ∑ ℓ ∈ Icc 1 R, (2*(P^5300*(1/(ℓ:ℝ)))+1)*P^4413 =
      (2*(P^5300*harmonic R)+(R:ℝ))*P^4413 := by
    rw [←sum_mul,sum_add_distrib,←mul_sum,←mul_sum,harmonic]
    simp
  refine (norm_sum_le _ _).trans ((sum_le_sum hrow).trans ?_)
  rw [hc]
  have hM : (g:ℝ)+1 ≤ P^2 := by linarith only [hg',Nat.cast_nonneg (α:=ℝ) g]
  have hR' : (R:ℝ) ≤ P^5300*P^2 := hR.trans (by rw [←pow_add]; exact pm (by decide))
  calc
    _ ≤ (2*(P^5300*P^2)+(P^5300*P^2))*P^4413 := by gcongr; exact hd.trans hM
    _ = 3*((P^5300*P^2)*P^4413) := by ring
    _ ≤ P*((P^5300*P^2)*P^4413) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = P^9716 := by rw [←pow_add,←pow_add,mul_comm]; exact (pow_succ P 9715).symm

end
end Legendre.SquareShift
