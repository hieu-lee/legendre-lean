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

/-- The arithmetic-progression estimates use every second profile entry. -/
def coarseFee (neg : Bool) (s : ℕ) := fee neg (2*s)

/-- Upper multiplier for primes above 2^((j+40)k) up to 2^((j+41)k). -/
def sliceRate (s j : ℕ) : ℚ := 1 + coarseFee false (s - (j+41))

/-- Simultaneous bounds on every translate of the index interval. -/
theorem adaptive_slice_cost (H : ℕ) (hH : 1000000 ≤ H) :
    ∀ k s a x : ℕ, 1 ≤ k → 2 ≤ s →
    2^(H + s*k) ≤ x →
    let S := through (2^(40*k))
    let A := sift S a (a+x)
    let M := (x:ℚ)*density S
    (1-coarseFee true s)*M ≤ A.card ∧ ∀ t p : ℕ, t+2 ≤ s → p.Prime →
      p ≤ 2^(t*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤ (1+coarseFee false (s-t)) * M / p := by
  have h := profile H hH
  intro k s a x hk hs0 hx
  let S := through (2^(40*k))
  have hs : ∀ p ∈ S, p.Prime ∧ p ≤ 2^(40*k) :=
    fun p h => ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  have he := aligned_add a x
  have hN : (2:ℚ) ^ (H + s*k) ≤ x := by exact_mod_cast hx
  have hp := h (40*k) (by omega)
  constructor
  · have hb : (2:ℚ) ^ (H + 40*k*(2*s)/80) ≤ x := by
      rwa [show 40*k*(2*s) = 80*(s*k) by ring, Nat.mul_div_cancel_left _ (by decide)]
    exact (hp (2*s) _ _ _ (by omega) he hb S hs).1
  intro t p ht hprime hu
  have hpp : (0 : ℚ) < p := by exact_mod_cast hprime.pos
  have hchild : (2:ℚ) ^ (H + 40*k*(2*(s-t))/80) ≤ (x:ℚ) / p := by
    rw [le_div_iff₀ hpp]
    have hp' : (p:ℚ) ≤ 2^(t*k) := by exact_mod_cast hu
    refine (mul_le_mul_of_nonneg_left hp' (by positivity)).trans ?_
    have heq : 40*k*(2*(s-t))/80 + t*k = s*k := by
      rw [show 40*k*(2*(s-t)) = 80*((s-t)*k) by ring,
        Nat.mul_div_cancel_left _ (by decide), ← Nat.add_mul,
        show s-t+t = s by omega]
    rwa [← pow_add,Nat.add_assoc,heq]
  have hhi := (hp _ _ _ _ (by omega) (aligned_div he hprime.pos) hchild S hs).2
  have hh : (((sift S a (a+x)).filter (p ∣ ·)).card : ℚ) ≤
      (sift S (a/p) ((a+x)/p)).card := by
    exact_mod_cast quotient_card (a := a) (x := x) (z := 2^(40*k)) hprime.pos
  exact (hh.trans hhi).trans_eq (by unfold coarseFee; ring)

end Legendre.LinearSieve
