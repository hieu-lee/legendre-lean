import Legendre.LinearSieve

/-!
# Signed sieve costs at arbitrary precision

The root and every cofactor use a common mask through 2^(40k).
Divisors up to 2^(t*k) leave s - t steps of precision on the
quotient interval. No comparison across different masks is needed.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough

/-- Upper multiplier for the count of labels hit by a prime on slice j. -/
def sliceRate (j : ℕ) : ℚ := 1 + fee false (7+5*j)

/-- Simultaneous bounds on every translate of the index interval. -/
theorem adaptive_slice_cost : ∃ H : ℕ, ∀ k s a x : ℕ, 1 ≤ k → 2 ≤ s →
    2^(H + s*k) ≤ x →
    let S := through (2^(40*k))
    let A := sift S a (a+x)
    let M := (x:ℚ)*density S
    (1-fee true s)*M ≤ A.card ∧ ∀ t p : ℕ, t+2 ≤ s → p.Prime →
      p ≤ 2^(t*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤ (1+fee false (s-t)) * M / p := by
  obtain ⟨H,h⟩ := profile
  refine ⟨H, ?_⟩
  intro k s a x hk hs0 hx
  let S := through (2^(40*k))
  have hs : ∀ p ∈ S, p.Prime ∧ p ≤ 2^(40*k) :=
    fun p h => ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  have he := aligned_add a x
  have hN : (2:ℚ) ^ (H + s*k) ≤ x := by exact_mod_cast hx
  have hp := h (40*k) (by omega)
  constructor
  · have hb : (2:ℚ) ^ (H + 40*k*s/40) ≤ x := by
      rwa [mul_assoc, Nat.mul_div_cancel_left _ (by decide), mul_comm k s]
    exact (hp s _ _ _ hs0 he hb S hs).1
  intro t p ht hprime hu
  have hpp : (0 : ℚ) < p := by exact_mod_cast hprime.pos
  have hchild : (2:ℚ) ^ (H + 40*k*(s-t)/40) ≤ (x:ℚ) / p := by
    rw [le_div_iff₀ hpp]
    have hp' : (p:ℚ) ≤ 2^(t*k) := by exact_mod_cast hu
    refine (mul_le_mul_of_nonneg_left hp' (by positivity)).trans ?_
    have heq : 40*k*(s-t)/40 + t*k = s*k := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide), mul_comm k, ← Nat.add_mul,
        show s-t+t = s by omega]
    rwa [← pow_add,Nat.add_assoc,heq]
  have hhi := (hp _ _ _ _ (by omega) (aligned_div he hprime.pos) hchild S hs).2
  have hh : (((sift S a (a+x)).filter (p ∣ ·)).card : ℚ) ≤
      (sift S (a/p) ((a+x)/p)).card := by
    exact_mod_cast quotient_card (a := a) (x := x) (z := 2^(40*k)) hprime.pos
  exact (hh.trans hhi).trans_eq (by ring)

end Legendre.LinearSieve
