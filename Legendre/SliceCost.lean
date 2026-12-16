import Legendre.LinearSieve

/-!
# Signed sieve costs on the Richert slices

The root and every cofactor use a common mask through 2^(40k).
The quotient interval has at least 7 + 5j steps of precision in
the jth slice. No comparison across different masks is needed.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough

/-- Upper multiplier for the count of labels hit by a prime on slice j. -/
def sliceRate (j : ℕ) : ℚ := 1 + fee false (7+5*j)

/-- Simultaneous bounds on every translate of the index interval. -/
theorem adaptive_slice_cost : ∃ H : ℕ, ∀ k a x : ℕ, 1 ≤ k →
    2^(H + 202*k) ≤ x →
    let S := through (2^(40*k))
    let A := sift S a (a+x)
    let M := (x:ℚ)*density S
    (9975/10000:ℚ)*M ≤ A.card ∧ ∀ j p : ℕ, j ≤ 30 → p.Prime →
      p ≤ 2^((195-5*j)*k) →
      ((A.filter (p ∣ ·)).card : ℚ) ≤ sliceRate j * M / p := by
  obtain ⟨H,h⟩ := profile
  refine ⟨H, ?_⟩
  intro k a x hk hx
  let S := through (2^(40*k))
  have hs : ∀ p ∈ S, p.Prime ∧ p ≤ 2^(40*k) :=
    fun p h => ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  have he := aligned_add a x
  have hN : (2:ℚ) ^ (H + 202*k) ≤ x := by exact_mod_cast hx
  have hp := h (40*k) (by omega)
  constructor
  · have hb : (2:ℚ) ^ (H + 40*k*202/40) ≤ x := by
      rwa [show 40*k*202/40 = 202*k by omega]
    have hlo := (hp 202 _ _ _ (by decide) he hb S hs).1
    have hr : 9975/10000 ≤ 1 - fee true 202 := by decide +kernel
    exact (mul_le_mul_of_nonneg_right hr (mul_nonneg (Nat.cast_nonneg x)
      (density_pos (fun p h => (hs p h).1)).le)).trans hlo
  intro j p hj hprime hu
  have hpp : (0 : ℚ) < p := by exact_mod_cast hprime.pos
  have hchild : (2:ℚ) ^ (H + 40*k*(7+5*j)/40) ≤ (x:ℚ) / p := by
    rw [le_div_iff₀ hpp]
    have hp' : (p:ℚ) ≤ 2^((195-5*j)*k) := by exact_mod_cast hu
    refine (mul_le_mul_of_nonneg_left hp' (by positivity)).trans ?_
    have heq : 40*k*(7+5*j)/40 + (195-5*j)*k = 202*k := by
      rw [mul_assoc, Nat.mul_div_cancel_left _ (by decide), mul_comm k, ← Nat.add_mul,
        show 7+5*j+(195-5*j) = 202 by omega]
    rwa [← pow_add,Nat.add_assoc,heq]
  have hhi := (hp _ _ _ _ (by omega) (aligned_div he hprime.pos) hchild S hs).2
  have hh : (((sift S a (a+x)).filter (p ∣ ·)).card : ℚ) ≤
      (sift S (a/p) ((a+x)/p)).card := by
    exact_mod_cast quotient_card (a := a) (x := x) (z := 2^(40*k)) hprime.pos
  exact (hh.trans hhi).trans_eq (by unfold sliceRate; ring)

end Legendre.LinearSieve
