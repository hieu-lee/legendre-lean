import Legendre.Shift.Double
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

private def iterDiff : List ℕ → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | h::hs, f => fun x => iterDiff hs f x - iterDiff hs f (x+h)

private lemma diff_deriv {kernel : ℕ → ℝ → ℝ} (hker : ∀ j : ℕ, ∀ {x : ℝ}, 0 < x → HasDerivAt (kernel j) (-kernel (j+1) x) x) (j : ℕ) (hs : List ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iterDiff hs (kernel j)) (-iterDiff hs (kernel (j+1)) x) x := by
  induction hs generalizing x with
  | nil => exact hker j hx
  | cons h hs ih =>
    have h1 := ih (x:=x+h) (by positivity)
    have h2 := h1.comp x ((hasDerivAt_id' x).add_const (h:ℝ))
    simpa only [iterDiff,Function.comp_def,mul_one,neg_sub_neg,neg_sub] using (ih hx).sub h2

private lemma diff_point {kernel : ℕ → ℝ → ℝ} (hker : ∀ j : ℕ, ∀ {x : ℝ}, 0 < x → HasDerivAt (kernel j) (-kernel (j+1) x) x) (j : ℕ) (hs : List ℕ) {x : ℝ} (hx : 0 < x) :
    ∃ c ∈ Set.Icc x (x+hs.sum), iterDiff hs (kernel j) x = hs.prod * kernel (j+hs.length) c := by
  induction hs generalizing j x with
  | nil => exact ⟨x,by simp,by simp [iterDiff]⟩
  | cons h hs ih =>
    by_cases hz : h = 0
    · subst h
      exact ⟨x,⟨le_rfl,le_add_of_nonneg_right (by positivity)⟩,by simp [iterDiff]⟩
    have hh : (0:ℝ) < h := by exact_mod_cast Nat.pos_of_ne_zero hz
    have hc : ContinuousOn (iterDiff hs (kernel j)) (Set.Icc x (x+h)) := by
      intro y hy
      exact (diff_deriv hker j hs (hx.trans_le hy.1)).continuousAt.continuousWithinAt
    obtain ⟨u,hu,heu⟩ := exists_hasDerivAt_eq_slope (iterDiff hs (kernel j))
      (fun y => -iterDiff hs (kernel (j+1)) y) (by linarith : x < x+h) hc
      (fun _ hy => diff_deriv hker j hs (hx.trans hy.1))
    obtain ⟨c,hc',hec⟩ := ih (j+1) (hx.trans hu.1)
    refine ⟨c,⟨hu.1.le.trans hc'.1,?_⟩,?_⟩
    · rw [List.sum_cons,Nat.cast_add,← add_assoc]
      exact hc'.2.trans (add_le_add_left hu.2.le _)
    · rw [add_sub_cancel_left,hec] at heu
      rw [eq_div_iff hh.ne'] at heu
      rw [iterDiff,List.prod_cons,List.length_cons,Nat.cast_mul,
        show j+(hs.length+1) = j+1+hs.length by omega]
      linarith only [heu]


theorem third_mixed (kernel : ℕ → ℝ → ℝ)
    (hker : ∀ j : ℕ, ∀ {x : ℝ}, 0 < x → HasDerivAt (kernel j) (-kernel (j+1) x) x)
    {a b r s : ℕ} (hr : 0 < r) (hs : 0 < s) {lo Λ : ℝ} (hlo : 0 < lo)
    (hscale : Λ*r*s ≤ 1/2)
    (hthree : ∀ x ∈ Set.Icc (a:ℝ) ((b:ℝ)+2), lo ≤ kernel 3 x ∧ kernel 3 x ≤ Λ)
    (hfour : ∀ x ∈ Set.Icc (a:ℝ) ((b:ℝ)+2), 0 ≤ kernel 4 x) :
    ‖∑ n ∈ Ioc a (b-r-s), e (diffNat s (diffNat r (fun i : ℕ => kernel 0 i)) n)‖ ≤
      2/(lo*r*s) := by
  let f := diffNat s (diffNat r (fun i : ℕ => kernel 0 i))
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hd : 0 < lo*r*s := by positivity
  by_cases hab : a < b-r-s
  · have hb : r+s ≤ b := by omega
    rw [show Ioc a (b-r-s) = Icc (a+1) (b-r-s) by ext; simp only [mem_Ioc,mem_Icc]; omega]
    apply kusmin_landau f (k:=0) hab hd
    · intro i hi
      obtain ⟨hl,hu⟩ := mem_Icc.mp hi
      obtain ⟨c,hc,he⟩ := diff_point hker 0 [1,s,r] (show (0:ℝ) < i by exact_mod_cast (show 0 < i by omega))
      have hc' : c ∈ Set.Icc (a:ℝ) ((b:ℝ)+2) := by
        refine ⟨(Nat.cast_le.mpr (by omega : a ≤ i)).trans hc.1,hc.2.trans ?_⟩
        exact_mod_cast (show i + [1,s,r].sum ≤ b+2 by simp; omega)
      have hd' : f i - f (i+1) = ((s:ℝ)*r) * kernel 3 c := by
        simpa [f,diffNat,iterDiff,Nat.cast_add] using he
      obtain ⟨hc₁,hc₂⟩ := hthree c hc'
      rw [hd',Nat.cast_zero,sub_zero]
      constructor <;> nlinarith only [mul_le_mul_of_nonneg_left hc₁ (by positivity : 0 ≤ (s:ℝ)*r),
        mul_le_mul_of_nonneg_left hc₂ (by positivity : 0 ≤ (s:ℝ)*r),hscale]
    · intro i hi
      obtain ⟨hl,hu⟩ := mem_Ico.mp hi
      obtain ⟨c,hc,he⟩ := diff_point hker 0 [1,1,s,r] (show (0:ℝ) < i by exact_mod_cast (show 0 < i by omega))
      have hc' : c ∈ Set.Icc (a:ℝ) ((b:ℝ)+2) := by
        refine ⟨(Nat.cast_le.mpr (by omega : a ≤ i)).trans hc.1,hc.2.trans ?_⟩
        exact_mod_cast (show i + [1,1,s,r].sum ≤ b+2 by simp; omega)
      have hd' : (f i - f (i+1)) - (f (i+1) - f (i+2)) = ((s:ℝ)*r) * kernel 4 c := by
        simpa [f,diffNat,iterDiff,Nat.cast_add,show (2:ℝ) = 1+1 by norm_num,← add_assoc] using he
      have hh := mul_nonneg (by positivity : 0 ≤ (s:ℝ)*r) (hfour c hc')
      linarith only [hd',hh]
  · rw [Ioc_eq_empty (by omega),sum_empty,norm_zero]
    positivity

end
end Legendre.SquareShift
