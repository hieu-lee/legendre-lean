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

/-- Summable cofactor-divisor errors in a subinterval of a square window.
The level D=2^v may exceed the length x/p of a single cofactor interval. -/
theorem divisor_remainder {u v n k r a x : ℕ} (hm : 800 ≤ k) (seg : Segment k n a x r)
    (h : admissible (Nat.log 2 n) (k+r) u v)
    {P : Finset ℕ} (hp : ∀ p ∈ P, 1 < p ∧ p ≤ 2^u)
    {w : ℕ → ℚ} (hw : ∀ p ∈ P, |w p| ≤ 1) :
    (∑ d ∈ Icc 1 (2^v), |B a x P w d ∅ - X x P w/d|) ≤ x / ((Nat.log 2 n:ℚ)^5) := by
  let t := Nat.log 2 n
  let R := ∑ d ∈ Icc 1 (2^v), |B a x P w d ∅ - X x P w/d|
  have ht0 : 0 < t := by unfold admissible at h; unfold t; omega
  have hn₁ : (2:ℝ)^t ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 seg.pos.ne'
  have hn₂ : (n:ℝ)+1 ≤ 2^(t+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
  have hlo₀ : (2:ℝ)^(2*t) ≤ (n:ℝ)^2 := by
    rw [mul_comm 2 t,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hn₁ 2
  have hhi₀ : (n:ℝ)^2+2*n ≤ (2:ℝ)^(2*t+2) := by
    rw [show 2*t+2=(t+1)*2 by omega, pow_mul]
    nlinarith only [pow_le_pow_left₀ (by positivity) hn₂ 2]
  have hlo : (2:ℝ)^(2*t) ≤ a := hlo₀.trans (by exact_mod_cast seg.left)
  have hhi : (a:ℝ)+x ≤ 2^(2*t+2) := le_trans (by exact_mod_cast seg.right) hhi₀
  have hx : (2:ℝ)^(t-r) ≤ x := by
    have hx' : 2^(t-r) ≤ x := by
      refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2^r)
      rw [← pow_add,Nat.sub_add_cancel (by have := seg.deep; unfold t; omega : r ≤ t)]
      exact (Nat.pow_log_le_self _ seg.pos.ne').trans seg.width
    exact_mod_cast hx'
  obtain ⟨β,hb,hβ⟩ := aggregate_discrepancy a x (2^v) P w
  have hw' : ∀ p ∈ P, |(w p:ℝ)| ≤ 1 := fun p hp => by exact_mod_cast hw p hp
  have hx' : (2:ℝ)^(t-r) ≤ (a:ℝ)+x-a := by rw [add_sub_cancel_left]; exact hx
  have hs := dyadic_discrepancy hm seg.top hlo hhi hx' h hp hw' hb
  have he' : (R:ℝ) * (t:ℝ)^5 ≤ x := by
    rw [add_sub_cancel_left] at hs
    dsimp only [R,t] at *
    rw [hβ,mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans hs
  exact (le_div_iff₀ (by positivity : 0 < (t:ℚ)^5)).mpr (by exact_mod_cast he')

end Legendre.LinearSieve
