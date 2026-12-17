import Legendre.Sharp
import Legendre.Repeated

/-!
# Squarefree counts at a variable cutoff

For every admissible dyadic cutoff, combine the rational sieve in
Legendre.Sharp and the simultaneous cofactor bound in Legendre.Repeated.
The count starts at index 32,768 and permits any eligible cutoff.
For a stronger least-factor guarantee with a three-factor constraint,
see Legendre.UniformThree.
-/

open Finset Legendre.Rough
open Legendre.Repeated (clean joint_bound lost_covered)

namespace Legendre.Sharp

/-- Sieve survivors at every eligible cutoff. -/
theorem sharp_square_lower {n k : ℕ} (hn : 32768 ≤ n) (hk : 5 ≤ k)
    (ht : k = 5 ∨ 2 ^ (9 * (k-1)) ≤ 2 * n) :
    4 * n ≤ 2 ^ k * (sift (through (2 ^ k)) (n^2) (n^2 + 2*n)).card := by
  rcases ht with e|ht
  · subst k
    have ha := aligned_square n
    have hp : primes (through 32) := fun _ h => (mem_filter.mp h).2
    have hd := error_crude hp ha
    rw [show (through 32).card = 11 by decide +kernel, error, abs_le] at hd
    have hv : (1:ℚ)/8 ≤ density (through 32) := by decide +kernel
    have hn' : 32768 ≤ (n:ℚ) := by exact_mod_cast hn
    have h : 4 * (n:ℚ) ≤ 32 * (sift (through 32) (n^2) (n^2 + 2*n)).card := by
      linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)]
    change 4*n ≤ 32 * (sift (through 32) (n^2) (n^2 + 2*n)).card
    exact_mod_cast h
  let S := through (2^k)
  have hz : 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hv : 4 ≤ (2:ℚ) ^ k * density S := by
    simpa only [S, Nat.cast_pow, Nat.cast_ofNat] using density_four hz
  have hm : budget k+k*2 ≤ 9 * (k-1) := by have := budget_le k; omega
  have ha := aligned_square n
  have h1 := sift_geometric_exact hk 2 _ _ _ ha
    (by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans ht)
    S (fun p hp => ⟨(mem_filter.mp hp).2, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩)
  have hx : (11:ℚ)/2 * error S (n^2) (n^2+2*n) (2*n) ≤
      (11:ℚ)/4 * (2*n) * density S := by
    refine (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ error S (n^2) (n^2+2*n) (2*n)
      from abs_nonneg _)).trans h1
    norm_num
  unfold error at hx
  have hd : (n:ℚ) * density S ≤ (sift S (n^2) (n^2 + 2*n)).card := by
    linarith only [hx,neg_le_abs (((sift S (n^2) (n^2 + 2*n)).card:ℚ) - 2 * n * density S)]
  have h : 4 * (n:ℚ) ≤ (2:ℚ)^k * (sift S (n^2) (n^2 + 2*n)).card := by
    linarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2:ℚ)^k)]
  exact_mod_cast h

/-- Quantitative lower bound after removing every second-layer loss. -/
theorem squarefree_count {n k : ℕ} (hn : 32768 ≤ n) (hk : 5 ≤ k)
    (ht : k = 5 ∨ 2 ^ (9 * (k-1)) ≤ 2 * n) :
    n ≤ 2 ^ k * (clean n (2 ^ k)).card + (2 ^ k)^3 := by
  have h1 := sharp_square_lower hn hk ht
  have h2 := joint_bound n (2 ^ k) (by positivity)
  have h3 := (card_le_card (lost_covered n (2^k))).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have h4 := Nat.mul_le_mul_left (2^k) h3
  nlinarith

end Legendre.Sharp
