import Legendre.TripleCharge

/-!
# Paying two logarithmic bills in every sufficiently large block

The complementary widths t and t−⌊28l/5⌋ are both compared to fixed
multiples of l+1. Retaining the linear term in the tangent of log
keeps the cost of rounding the scale bounded uniformly.
-/
namespace Legendre.Triple
open Finset WeightedShell WeightedLabels

private theorem tangent {x y d : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hd : Real.log y ≤ d) : Real.log x ≤ d + (x/y-1) := by
  have hh := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at hh
  linarith

private theorem log_eight : Real.log 8 ≤ 20795/10000 := by
  have h := exp_quote (by norm_num : (0:ℚ) < 8)
    (by norm_num : (0:ℚ) ≤ 20795/10000) (by decide +kernel)
  push_cast at h
  exact h

private theorem log_tail : Real.log (12/5) ≤ 8755/10000 := by
  have h := exp_quote (by norm_num : (0:ℚ) < 12/5)
    (by norm_num : (0:ℚ) ≤ 8755/10000) (by decide +kernel)
  push_cast at h
  exact h

private theorem reciprocal {l t R : ℝ} (hl : 40 ≤ l)
    (ht : 8*l ≤ t) (hu : t ≤ 8*l+7)
    (hr : t*R ≤ t*Real.log (t/(l+1)) - (l+1-12/5)*(t/(l+1)-1) + (t-(l+1)+7/5)) :
    l*R ≤ l*(20795/10000) + (t-8*l)/8 + 128/100 := by
  have ht0 : 0 < t := by linarith
  have hl0 : 0 < l := by linarith
  have h1 := tangent (by positivity : 0 < t/(l+1)) (by norm_num) log_eight
  have h2 : t*R ≤ t*(20795/10000) + t*((t-8*l+56/5)/(8*(l+1))) - 1 := by
    refine hr.trans ?_
    have h := mul_le_mul_of_nonneg_left h1 ht0.le
    refine (add_le_add_left (sub_le_sub h le_rfl) _).trans_eq ?_
    field_simp
    ring
  have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by linarith : 0 ≤ t-8*l+56/5) (by positivity : 0 < 8*l)
    (by linarith : 8*l ≤ 8*(l+1))) ht0.le
  have h4 : 3*t/(25*l) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h5 : t*R ≤ t*(20795/10000) + t*((t-8*l+56/5)/(8*l)) - 3*t/(25*l) := by
    linarith only [h2,h3,h4]
  field_simp at h5
  linarith only [h5]

private theorem weighted {l w : ℝ} (hl : 40 ≤ l)
    (hw : 12/5*l ≤ w) (hu : w ≤ 12/5*l+39/5) :
    w*Real.log (w/(l+1)) - (l+1-12/5)*(w/(l+1)-1) ≤
      w*(8755/10000) - 7/5*l + 13/5 := by
  have hl0 : 0 < l := by linarith
  have hw0 : 0 < w := by linarith
  have h1 := tangent (by positivity : 0 < w/(l+1)) (by norm_num) log_tail
  have h2 := mul_le_mul_of_nonneg_left h1 hw0.le
  refine (sub_le_sub h2 le_rfl).trans ?_
  have h3 : (w-12/5*l-12/5)*((w-12/5*l)*5/12+7/5) ≤ 16/25*(l+1) := by
    calc
      _ ≤ 27/5 * ((w-12/5*l)*5/12+7/5) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ ≤ _ := by linarith
  field_simp
  linarith only [h3]

private theorem split_bill {t : ℕ} (P : Finset ℕ) :
    (t:ℚ)*(∑ p ∈ P, 1/(p:ℚ)) ≤ budget P t + ∑ p ∈ P, (Nat.log 2 p:ℚ)/p := by
  rw [mul_sum,budget,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← mul_div_assoc,mul_one,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast (show t ≤ fee t p + Nat.log 2 p by unfold fee; omega)

/-- The charge is strictly smaller than the cost of four factors. -/
theorem profit {l t : ℕ} (hl : 40 ≤ l) (ht : 8*l ≤ t) (hu : t ≤ 8*l+7) :
    cost l t < 95/100 * (4*(t:ℚ)-2*(t+1)) := by
  let P := shell (l+1) t
  have hp : ∀ p ∈ P, p.Prime ∧ 2^(l+1) < p ∧ p ≤ 2^t :=
    fun p h => ⟨(mem_filter.mp h).2,mem_Ioc.mp (mem_filter.mp h).1⟩
  have hp' : ∀ p ∈ P, p.Prime ∧ 2^(l+1) < p :=
    fun p h => ⟨(hp p h).1,(hp p h).2.1⟩
  have hlt : l+1 ≤ t := by omega
  have h1 := (split_bill (t := t) P).trans
    (add_le_add le_rfl (FactorShell.log_mass hlt hp))
  have h1' := (Rat.cast_le (K := ℝ)).mpr h1
  have h2 := budget_bound (Nat.succ_pos l) hlt hp'
  let w := t - 28*l/5
  have h3 := budget_bound (Nat.succ_pos l) (by unfold w; omega : l+1 ≤ w) hp'
  have hl' : (40:ℝ) ≤ l := by exact_mod_cast hl
  have ht' : 8*(l:ℝ) ≤ t := by exact_mod_cast ht
  have hu' : (t:ℝ) ≤ 8*l+7 := by exact_mod_cast hu
  have hw0 : 12*(l:ℝ) ≤ 5*w := by exact_mod_cast (show 12*l ≤ 5*w by unfold w; omega)
  have hw1 : 5*(w:ℝ)+28*l ≤ 5*t+4 := by
    exact_mod_cast (show 5*w+28*l ≤ 5*t+4 by unfold w; omega)
  push_cast at h1' h2 h3
  have h4 := reciprocal hl' ht' hu' (h1'.trans (add_le_add_left h2 _))
  have h5 := h3.trans (weighted hl' (by linarith) (by linarith))
  apply (Rat.cast_lt (K := ℝ)).mp
  unfold cost
  push_cast
  unfold P at h4 h5
  unfold w at h5 hw1
  linarith only [h4,h5,hl',ht',hw1]

end Legendre.Triple
