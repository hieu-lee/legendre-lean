import Legendre.P2.Selberg.Moment

/-! Expansion in dual Selberg labels for two possibly different downward-closed supports. -/

namespace Legendre.P2.Moment

open Finset Selberg
open scoped ArithmeticFunction.Moebius

/-- Expand a linear form in optimal coefficients into a linear form in dual labels. -/
theorem sum_weight_eq (D : Finset ℕ)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D)
    (hsq : ∀ k ∈ D, Squarefree k) (f : ℕ → ℝ) :
    (∑ d ∈ D, weight D d * f d) =
      (∑ k ∈ D, (∑ d ∈ k.divisors, (μ d : ℝ)*d*f d) / (k.totient : ℝ)) / gram D := by
  have swap (g : ℕ → ℕ → ℝ) :
      ∑ d ∈ D, ∑ k ∈ D with d ∣ k, g d k = ∑ k ∈ D, ∑ d ∈ k.divisors, g d k := by
    refine sum_comm' fun d k => ?_
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hk, hdk⟩
      exact ⟨⟨hdk, (hsq k hk).ne_zero⟩, hk⟩
    · rintro ⟨⟨hdk, _⟩, hk⟩
      exact ⟨hclosed k hk d hdk, hk, hdk⟩
  simp_rw [weight_eq D hsq]
  simp only [sum_mul, sum_div, mul_sum]
  rw [swap]
  refine sum_congr rfl fun k _ => sum_congr rfl fun d _ => ?_
  ring

/-- The signed pair expansion with independent supports and Gram sums. -/
theorem sum_bilinear_lcm_eq (D E : Finset ℕ)
    (hD : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D)
    (hE : ∀ k ∈ E, ∀ d, d ∣ k → d ∈ E)
    (hsD : ∀ k ∈ D, Squarefree k) (hsE : ∀ k ∈ E, Squarefree k) (f : ℕ → ℝ) :
    (∑ d ∈ D, ∑ e ∈ E, weight D d * weight E e * f (d.lcm e)) =
      (∑ k ∈ D, ∑ l ∈ E, pairSum k l f / ((k.totient : ℝ)*l.totient)) /
        (gram D * gram E) := by
  simp_rw [mul_assoc, ← mul_sum]
  rw [sum_weight_eq D hD hsD]
  simp_rw [sum_weight_eq E hE hsE]
  simp only [sum_div, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  unfold pairSum
  simp only [sum_div]
  refine sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  ring

end Legendre.P2.Moment
