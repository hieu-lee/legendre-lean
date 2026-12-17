import Legendre.MaxShift.Near
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

/-- Integer center of the stationary strip with slope ℓ and frequency k. -/
def center (A : ℝ) (k ℓ : ℕ) : ℤ := ⌊Real.sqrt (A/ℓ)*Real.sqrt k⌋

def farPred (A P : ℝ) (k m u : ℕ) : Prop :=
  center A k (m+1)+(tangentRadius P (m+1):ℤ) < (u:ℤ) ∧
  (m=0 ∨ (u:ℤ) < center A k m-(tangentRadius P m:ℤ))

private lemma below_strip {c T : ℝ} {m u : ℕ} (hm : 0 < (m:ℝ))
    (hu : (u:ℤ) < ⌊c⌋ - (⌊T/m⌋₊:ℤ)) : T ≤ (m:ℝ)*(c-u) := by
  have h₀ : (u:ℝ)+(⌊T/m⌋₊:ℝ)+1 ≤ (⌊c⌋:ℝ) := by
    exact_mod_cast (show (u:ℤ)+(⌊T/m⌋₊:ℤ)+1 ≤ ⌊c⌋ by omega)
  have h₁ := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one (T/m))
  have h₂ : (⌊T/m⌋₊:ℝ)+1 ≤ c-u := by linarith only [h₀,Int.floor_le c]
  nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ hm.le]

private lemma above_strip {c T : ℝ} {m u : ℕ} (hm : 0 < (m:ℝ))
    (hu : ⌊c⌋+(⌊T/m⌋₊:ℤ) < (u:ℤ)) : T-m ≤ (m:ℝ)*(u-c) := by
  have h₀ : (⌊c⌋:ℝ)+(⌊T/m⌋₊:ℝ)+1 ≤ u := by
    exact_mod_cast (show ⌊c⌋+(⌊T/m⌋₊:ℤ)+1 ≤ (u:ℤ) by omega)
  have h₁ := (div_lt_iff₀ hm).mp (Nat.lt_floor_add_one (T/m))
  have h₂ : (⌊T/m⌋₊:ℝ) ≤ u-c := by linarith only [h₀,Int.lt_floor_add_one c]
  nlinarith only [h₁,mul_le_mul_of_nonneg_left h₂ hm.le]

private lemma strip_gap {A P : ℝ} {k m U u : ℕ} (hA : 0 < A) (hP : 0 < P) (hU : 0 < U)
    (hu : U ≤ u) (hv : u ≤ 2*U) (hT : P^5300*U ≤ A*k) (hbudget : 2*((m:ℝ)+1) ≤ P^5300)
    (hf : farPred A P k m u) :
    P^5300/(10*U) ≤ A*k/(u*((u:ℝ)+1)) - m ∧ A*k/(u*((u:ℝ)+1))-m ≤ 1 - P^5300/(10*U) := by
  let T := P^5300
  let c (j : ℕ) := Real.sqrt (A/j)*Real.sqrt k
  have hT' : 0 < T := by dsimp [T]; positivity
  have hU1 : (1:ℝ) ≤ U := by exact_mod_cast hU
  have hU' : 0 < (U:ℝ) := by linarith
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hU.trans_le hu
  have hv' : (u:ℝ) ≤ 2*U := by exact_mod_cast hv
  have hden : 0 < (u:ℝ)*(u+1) := by positivity
  have hcs (j : ℕ) (hj : 0 < (j:ℝ)) : (j:ℝ)*(c j)^2 = A*k := by
    dsimp [c]; rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]; field_simp
  have hco (j : ℕ) : 0 ≤ c j := by dsimp [c]; positivity
  have hδ : T/(10*(U:ℝ)) ≤ T/(2*((u:ℝ)+1)) :=
    div_le_div_of_nonneg_left hT'.le (by positivity) (by linarith)
  have he : (T/(2*((u:ℝ)+1)))*(u*(u+1)) = T*u/2 := by field_simp
  have he' : (A*k/(u*((u:ℝ)+1)))*(u*(u+1)) = A*k := div_mul_cancel₀ _ hden.ne'
  have hlow : T*u/2 ≤ A*k - m*(u*((u:ℝ)+1)) := by
    rcases hf.2 with hm | hl
    · subst m; simp only [Nat.cast_zero,zero_mul,sub_zero]
      nlinarith only [hT,mul_le_mul_of_nonneg_left hv' hT'.le]
    · by_cases hm : m=0
      · subst m; simp only [Nat.cast_zero,zero_mul,sub_zero]
        nlinarith only [hT,mul_le_mul_of_nonneg_left hv' hT'.le]
      have hm' : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hd : T ≤ (m:ℝ)*(c m-u) := below_strip hm' hl
      have hmT : (m:ℝ) ≤ T := by change _ ≤ T at hbudget; linarith only [hbudget,hm']
      nlinarith only [hcs m hm',mul_le_mul_of_nonneg_right hd hu'.le,
        mul_le_mul_of_nonneg_right hmT hu'.le,mul_nonneg hm'.le (sq_nonneg (c m-u)),mul_nonneg hT'.le hu'.le]
  have hhi : T*u/2 ≤ ((m:ℝ)+1)*(u*((u:ℝ)+1))-A*k := by
    let j := m+1
    have hj : 0 < (j:ℝ) := by dsimp [j]; positivity
    have hjr : (j:ℝ) = (m:ℝ)+1 := by simp [j]
    have hd : T-j ≤ (j:ℝ)*(u-c j) := above_strip hj hf.1
    have hd' : T/2 ≤ (j:ℝ)*(u-c j) := by rw [hjr] at hd ⊢; change _ ≤ T at hbudget; linarith
    have huc : 0 ≤ (u:ℝ)-c j := by apply nonneg_of_mul_nonneg_right (a:=(j:ℝ)) _ hj; linarith
    rw [←hjr]
    nlinarith only [hcs j hj,mul_le_mul_of_nonneg_right hd' hu'.le,
      mul_nonneg hj.le (mul_nonneg (hco j) huc),mul_nonneg hj.le hu'.le]
  change T/(10*(U:ℝ)) ≤ _ ∧ _ ≤ 1-T/(10*(U:ℝ))
  constructor
  · apply hδ.trans
    apply le_of_mul_le_mul_right ?_ hden
    rw [he,sub_mul,he']; exact hlow
  · suffices T/(10*(U:ℝ)) ≤ ((m:ℝ)+1) - A*k/(u*((u:ℝ)+1)) by linarith
    apply hδ.trans
    apply le_of_mul_le_mul_right ?_ hden
    rw [he,sub_mul,he']; exact hhi

open scoped Classical in
def farKernel (A P θ : ℝ) (U k m : ℕ) :=
  ∑ u ∈ (Ioc U (2*U)).filter (farPred A P k m), e (A*k/u-θ*k)

/-- The nonstationary complement between two consecutive stationary strips
has good monotone forward drops throughout; hence this bound costs nothing
per denominator in its entire length. Includes the exterior zero-slope cell. -/
theorem far_cell {A P θ : ℝ} {k m U : ℕ} (hA : 0 < A) (hP : 0 < P) (hU : 0 < U)
    (hT : P^5300*U ≤ A*k) (hbudget : 2*((m:ℝ)+1) ≤ P^5300) :
    ‖farKernel A P θ U k m‖ ≤ 20*U/P^5300 := by
  classical
  let S := (Ioc U (2*U)).filter (farPred A P k m)
  let f (u : ℕ) := A*k/u-θ*k
  change ‖∑ u ∈ S, e (f u)‖ ≤ _
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty,norm_zero]; positivity
  let i := S.min' h
  let j := S.max' h
  have him : i ∈ S := min'_mem S h
  have hjm : j ∈ S := max'_mem S h
  obtain ⟨hi,hi'⟩ := mem_filter.mp him
  obtain ⟨hj,hj'⟩ := mem_filter.mp hjm
  have he : S=Icc i j := by
    ext x; constructor
    · intro hx; exact mem_Icc.mpr ⟨min'_le S x hx, le_max' S x hx⟩
    · intro hx
      obtain ⟨hl',hu'⟩ := mem_Icc.mp hx
      have hlz : (i:ℤ) ≤ x := by exact_mod_cast hl'
      have huz : (x:ℤ) ≤ j := by exact_mod_cast hu'
      refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1.trans_le hl',hu'.trans (mem_Ioc.mp hj).2⟩,
        hi'.1.trans_le hlz,?_⟩
      exact hj'.2.imp_right fun hj'' => huz.trans_lt hj''
  have hδ : 0 < P^5300/(10*(U:ℝ)) := by positivity
  have hstep (u : ℕ) (hu : 0 < u) : f u-f (u+1)=A*k/(u*((u:ℝ)+1)) := by
    dsimp [f]; rw [Nat.cast_add_one]; have h' : (0:ℝ)<u := by exact_mod_cast hu
    field_simp; ring
  rw [he]
  refine (kusmin_landau f (k:=m) (S.min'_le_max' h) hδ ?_ ?_).trans_eq ?_
  · intro u hu
    obtain ⟨hu₁,hu₂⟩ := mem_filter.mp (he ▸ hu : u ∈ S)
    obtain ⟨hl,hv⟩ := mem_Ioc.mp hu₁
    rw [hstep _ (hU.trans hl)]
    exact strip_gap hA hP hU hl.le hv hT hbudget hu₂
  · intro u hux
    have hu : 0 < u := hU.trans_le ((mem_Ioc.mp hi).1.le.trans (mem_Ico.mp hux).1)
    have hp : (0:ℝ) < u := by exact_mod_cast hu
    rw [hstep u hu,hstep (u+1) (by omega),Nat.cast_add_one]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith only [hp]
  · field_simp; ring

end
end Legendre.SquareShift
