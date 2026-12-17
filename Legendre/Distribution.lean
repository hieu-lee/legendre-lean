import Legendre.Dyadic
import Legendre.AggregateError

/-!
# A level of distribution for families of quotient intervals

The absolute values are taken *after* collecting all labels at each
divisor, but *before* summing over divisors. No primality or distribution
hypothesis on the outer labels is required.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Reciprocal

/-- Summable cofactor-divisor errors in a square window. The level D=2^v
may exceed the length 2n/p of a single cofactor interval. -/
theorem divisor_remainder {u v n m : ℕ} (hm : 800 ≤ m) (hn : 0 < n)
    (ht : Nat.log 2 n ≤ 10001*m) (h : admissible (Nat.log 2 n) m u v)
    {P : Finset ℕ} (hp : ∀ p ∈ P, 1 < p ∧ p ≤ 2^u)
    {w : ℕ → ℚ} (hw : ∀ p ∈ P, |w p| ≤ 1) :
    (∑ d ∈ Icc 1 (2^v), |B n P w d ∅ - X n P w/d|) ≤ n / ((Nat.log 2 n:ℚ)^5) := by
  let t := Nat.log 2 n
  let R := ∑ d ∈ Icc 1 (2^v), |B n P w d ∅ - X n P w/d|
  have ht0 : 0 < t := by unfold admissible at h; unfold t; omega
  have hn₁ : (2:ℝ)^t ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hn₂ : (n:ℝ)+1 ≤ 2^(t+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
  have hlo : (2:ℝ)^(2*t) ≤ (n:ℝ)^2 := by
    rw [mul_comm 2 t,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hn₁ 2
  have hhi : (n:ℝ)^2+2*n ≤ (2:ℝ)^(2*t+2) := by
    rw [show 2*t+2=(t+1)*2 by omega, pow_mul]
    nlinarith only [pow_le_pow_left₀ (by positivity) hn₂ 2]
  have he : (n:ℝ)^2 ≤ (n:ℝ)^2+2*n := le_add_of_nonneg_right (by positivity)
  obtain ⟨β,hb,hβ⟩ := aggregate_discrepancy n (2^v) P w
  have hw' : ∀ p ∈ P, |(w p:ℝ)| ≤ 1 := fun p hp => by exact_mod_cast hw p hp
  have h₁ := dyadic_discrepancy hm ht hlo (he.trans hhi) h hp hw' hb
  have h₂ := dyadic_discrepancy hm ht (hlo.trans he) hhi h hp hw' hb
  have he' : (R:ℝ) * (t:ℝ)^5 ≤ n := by
    have hh := mul_le_mul_of_nonneg_left hβ (by positivity : 0 ≤ 2*(t:ℝ)^5)
    dsimp only [R,t] at *
    linarith only [hh,h₁,h₂,hn₁]
  exact (le_div_iff₀ (by positivity : 0 < (t:ℚ)^5)).mpr (by exact_mod_cast he')

end Legendre.LinearSieve
