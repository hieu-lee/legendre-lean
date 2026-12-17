import Legendre.MaxShift.Kernel
open Finset
open scoped ComplexConjugate
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

/-- Sharp Fourier aperture for directions h/v with 1 ≤ h ≤ H. -/
def aperture (q H r : ℕ) := ∑ h ∈ Icc 1 H, e (-(r:ℝ)/q*h)

lemma aperture_period {q : ℕ} (hq : 0 < q) (H r : ℕ) : aperture q H r = aperture q H (r%q) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  unfold aperture; apply sum_congr rfl; intro h _
  have he : (r:ℝ) = ((r%q:ℕ):ℝ)+q*((r/q:ℕ):ℝ) := by exact_mod_cast (Nat.mod_add_div r q).symm
  have hr : -(r:ℝ)/q*h = -((r%q:ℕ):ℝ)/q*h - ((r/q*h:ℕ):ℝ) := by
    push_cast; field_simp; nlinarith only [congrArg (fun x : ℝ => x*h) he]
  rw [hr,sub_eq_add_neg,e_add,e_neg,e_nat,map_one,mul_one]

private lemma aperture_bound {q H r : ℕ} (hr : 0 < r) (hrq : r < q) :
    ‖aperture q H r‖ ≤ 2*q*(1/(r:ℝ) + 1/((q-r:ℕ):ℝ)) := by
  by_cases hH : H=0
  · subst H; simp [aperture]; positivity
  have h₀ : 0 < (r:ℝ) := by exact_mod_cast hr
  have hq' : (r:ℝ)<q := by exact_mod_cast hrq
  have hq : 0 < (q:ℝ) := h₀.trans hq'
  have hq₀ : 0 < (q:ℝ)-r := by linarith
  let δ := min ((r:ℝ)/q) (((q:ℝ)-r)/q)
  have hd : 0 < δ := lt_min (div_pos h₀ hq) (div_pos hq₀ hq)
  let f (h : ℕ) := -(r:ℝ)/q*h
  have df (i : ℕ) : f i - f (i+1) = (r:ℝ)/q := by dsimp [f]; push_cast; ring
  have he := kusmin_landau f (a:=1) (b:=H) (k:=0) (by omega) hd (by
    intro i _; rw [df,Nat.cast_zero,sub_zero]
    refine ⟨min_le_left _ _,?_⟩
    have he := min_le_right ((r:ℝ)/q) ((q-r:ℝ)/q)
    have hid : (q-r:ℝ)/q=1-r/q := by field_simp
    dsimp [δ]; rw [hid] at he ⊢; linarith only [he])
    (by intro i _; rw [df,df])
  apply he.trans
  rw [Nat.cast_sub hrq.le]
  by_cases hh : (r:ℝ)/q ≤ (q-r:ℝ)/q
  · rw [show δ=(r:ℝ)/q from min_eq_left hh,div_div_eq_mul_div]
    have h : 0 ≤ 2*(q:ℝ)*(1/(q-r)) := by positivity
    linarith only [h,show 2*(q:ℝ)*(1/(r:ℝ))=2*q/r by ring]
  · rw [show δ=((q:ℝ)-r)/q from min_eq_right (le_of_not_ge hh),div_div_eq_mul_div]
    have h : 0 ≤ 2*(q:ℝ)*(1/r) := by positivity
    linarith only [h,show 2*(q:ℝ)*(1/(q-r:ℝ))=2*q/(q-r:ℝ) by ring]

/-- Complete L¹ price of a sharp aperture, uniformly in its length H≤q. -/
theorem aperture_L1 {q H : ℕ} (hq : 0 < q) (hH : H ≤ q) :
    (∑ r ∈ range q, ‖aperture q H r‖) ≤ 5*q*harmonic q := by
  have hh : 1 ≤ harmonic q := harmonic_one hq
  have h0 : ‖aperture q H 0‖ ≤ q := by
    unfold aperture
    simp only [Nat.cast_zero]
    calc
      _ ≤ ∑ h ∈ Icc 1 H, ‖e (-(0:ℝ)/q*h)‖ := norm_sum_le _ _
      _ = (H:ℝ) := by simp
      _ ≤ _ := Nat.cast_le.mpr hH
  let S := (range q).erase 0
  have hmem {r : ℕ} (hr : r ∈ S) : 0 < r ∧ r < q := by
    obtain ⟨hh,h'⟩ := mem_erase.mp hr; exact ⟨Nat.pos_of_ne_zero hh,mem_range.mp h'⟩
  have href : (∑ r ∈ S, (1:ℝ)/(q-r:ℕ)) = ∑ r ∈ S, (1:ℝ)/r := by
    refine sum_bij' (fun r _ => q-r) (fun r _ => q-r) ?_ ?_ ?_ ?_ ?_
    · intro r hr; obtain ⟨l,u⟩ := hmem hr; change q-r ∈ S; exact mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
    · intro r hr; obtain ⟨l,u⟩ := hmem hr; change q-r ∈ S; exact mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
    · intro r hr; have := (hmem hr).2; change q-(q-r)=r; omega
    · intro r hr; have := (hmem hr).2; change q-(q-r)=r; omega
    · intros; rfl
  have hs : (∑ r ∈ S, (1:ℝ)/r) ≤ harmonic q := by
    exact sum_le_sum_of_subset_of_nonneg (fun r hr => mem_Icc.mpr ⟨(hmem hr).1,(hmem hr).2.le⟩) (by intros; positivity)
  rw [←sum_erase_add _ _ (mem_range.mpr hq)]
  change (∑ r ∈ S, ‖aperture q H r‖)+_ ≤ _
  refine (add_le_add (sum_le_sum (fun r hr => aperture_bound (H:=H) (hmem hr).1 (hmem hr).2)) h0).trans ?_
  rw [←mul_sum,sum_add_distrib,href]
  nlinarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α:=ℝ) q),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (sub_nonneg.mpr hh)]

end
end Legendre.SquareShift
