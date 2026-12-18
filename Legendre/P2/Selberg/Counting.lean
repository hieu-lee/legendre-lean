-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Selberg/Counting.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.

import Legendre.P2.Selberg.Quadratic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
# The signed remainder in the Selberg upper bound

We sum the pointwise square over a finite set of integers and count multiples of each
least common multiple. This gives the signed remainder for the square in §3 of
`V3_review_lowest/R3_AUDIT.md`, including integer intervals that contain zero.
-/

section

open Finset
noncomputable section

namespace Legendre.P2.Selberg

/-- The error in approximating the number of multiples of `d` in `I` by `#I / d`. -/
def countRemainder (I : Finset ℤ) (d : ℕ) : ℝ :=
  ((I.filter fun m => (d : ℤ) ∣ m).card : ℝ) - (I.card : ℝ) / (d : ℝ)

private theorem square_eq_lcm_sum (D : Finset ℕ) (w : ℕ → ℝ) (m : ℤ) :
    (∑ d ∈ D with d ∣ m.natAbs, w d) ^ 2 =
      ∑ a ∈ D, ∑ b ∈ D, if (Nat.lcm a b : ℤ) ∣ m then w a * w b else 0 := by
  rw [sq, sum_mul]
  simp_rw [mul_sum, sum_filter, ite_sum_zero, ← ite_and, Int.natCast_dvd, Nat.lcm_dvd_iff]

private theorem count_of_square (I : Finset ℤ) (D : Finset ℕ) (w : ℕ → ℝ) :
    (∑ m ∈ I, (∑ d ∈ D with d ∣ m.natAbs, w d) ^ 2) =
      ∑ a ∈ D, ∑ b ∈ D,
        w a * w b * ((I.filter fun m => (Nat.lcm a b : ℤ) ∣ m).card : ℝ) := by
  simp_rw [square_eq_lcm_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [← sum_boole, mul_sum]
  apply sum_congr rfl
  intro m hm
  split_ifs <;> simp

/-- The sifted count on any finite set of integers, with the signed error for every pair
of Selberg weights. Integer intervals of any boundary convention are special cases. -/
theorem sifted_card_le (I : Finset ℤ) (D : Finset ℕ) (h1 : 1 ∈ D)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k)
    (P : ℕ) (hP : ∀ d ∈ D, d ∣ P) :
    ((I.filter fun m => Nat.Coprime m.natAbs P).card : ℝ) ≤
      (I.card : ℝ) / gram D +
      ∑ a ∈ D, ∑ b ∈ D, weight D a * weight D b * countRemainder I (Nat.lcm a b) := by
  calc
    _ = ∑ m ∈ I, if Nat.Coprime m.natAbs P then (1 : ℝ) else 0 := (sum_boole _ _).symm
    _ ≤ ∑ m ∈ I, (∑ d ∈ D with d ∣ m.natAbs, weight D d) ^ 2 :=
      sum_le_sum fun m _ => pointwise D h1 hsq P hP m.natAbs
    _ = _ := by
      rw [count_of_square, div_eq_mul_one_div (I.card : ℝ), ← quadratic_eq D h1 hclosed hsq]
      simp_rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      unfold countRemainder
      ring

end Legendre.P2.Selberg
