import Legendre.TripleCharge

/-!
# Paying two logarithmic bills in every sufficiently large block

The complementary widths t and t−6l are both compared to fixed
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

private theorem log_ten : Real.log 10 ≤ 23026/10000 := by
  have h := exp_quote (by norm_num : (0:ℚ) < 10)
    (by norm_num : (0:ℚ) ≤ 23026/10000) (by decide +kernel)
  push_cast at h
  exact h

private theorem log_four : Real.log 4 ≤ 13863/10000 := by
  have h := exp_quote (by norm_num : (0:ℚ) < 4)
    (by norm_num : (0:ℚ) ≤ 13863/10000) (by decide +kernel)
  push_cast at h
  exact h

private theorem reciprocal {l t R : ℝ} (hl : 25 ≤ l)
    (ht : 10*l ≤ t+10) (hu : t ≤ 10*l)
    (hr : t*R ≤ t*Real.log (t/(l+1)) - (l+1-12/5)*(t/(l+1)-1) + (t-(l+1)+7/5)) :
    l*R ≤ l*(23026/10000) + (13-(10*l-t))/10 := by
  have ht0 : 0 < t := by linarith
  have hl0 : 0 < l := by linarith
  have h1 := tangent (by positivity : 0 < t/(l+1)) (by norm_num) log_ten
  have h2 : t*R ≤ t*(23026/10000) + t*((t-10*l+14)/(10*(l+1))) - 1 := by
    refine hr.trans ?_
    have h := mul_le_mul_of_nonneg_left h1 ht0.le
    refine (add_le_add_left (sub_le_sub h le_rfl) _).trans_eq ?_
    field_simp
    ring
  have h3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
    (by linarith : 0 ≤ t-10*l+14) (by positivity : 0 < 10*l)
    (by linarith : 10*l ≤ 10*(l+1))) ht0.le
  have h4 : t/(10*l) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h5 : t*R ≤ t*(23026/10000) + t*((t-10*l+14)/(10*l)) - t/(10*l) := by
    linarith only [h2,h3,h4]
  field_simp at h5
  linarith only [h5]

private theorem weighted {l t : ℝ} (hl : 25 ≤ l) (ht : 10*l ≤ t+10) (hu : t ≤ 10*l) :
    (t-6*l)*Real.log ((t-6*l)/(l+1)) - (l+1-12/5)*((t-6*l)/(l+1)-1) ≤
      (t-6*l)*(13863/10000) - 3*l + 5 := by
  have hl0 : 0 < l := by linarith
  have ht0 : 0 < t-6*l := by linarith
  have h1 := tangent (by positivity : 0 < (t-6*l)/(l+1)) (by norm_num) log_four
  have h2 := mul_le_mul_of_nonneg_left h1 ht0.le
  refine (sub_le_sub h2 le_rfl).trans ?_
  have h3 : ((10*l-t)/4-7/5)*(10*l-t+4) ≤ 4/5*(l+1) := by
    calc
      _ ≤ 11/10 * (10*l-t+4) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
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
theorem profit {l t : ℕ} (hl : 25 ≤ l) (ht : 10*l ≤ t+10) (hu : t ≤ 10*l) :
    cost l t < 978/1000 * (4*(t:ℚ)-2*(t+1)) := by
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
  have h3 := budget_bound (Nat.succ_pos l) (by omega : l+1 ≤ t-6*l) hp'
  have ht0 : 6*l ≤ t := by omega
  rw [Nat.cast_sub ht0] at h3
  have hl' : (25:ℝ) ≤ l := by exact_mod_cast hl
  have ht' : 10*(l:ℝ) ≤ t+10 := by exact_mod_cast ht
  have hu' : (t:ℝ) ≤ 10*l := by exact_mod_cast hu
  push_cast at h1' h2 h3
  have h4 := reciprocal hl' ht' hu' (h1'.trans (add_le_add_left h2 _))
  have h5 := h3.trans (weighted hl' ht' hu')
  apply (Rat.cast_lt (K := ℝ)).mp
  unfold cost
  push_cast
  unfold P at h4 h5
  linarith only [h4,h5,hl',ht',hu']

end Legendre.Triple
