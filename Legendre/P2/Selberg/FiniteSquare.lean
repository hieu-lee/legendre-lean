-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Selberg/FiniteSquare.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.

import Legendre.P2.Selberg.Counting
import Legendre.P2.Selberg.WeightBound

/-!
# The finite Selberg square on a divisor-closed support

This theorem collects the five claims from blueprint node G1 and §3 of
`V3_review_lowest/R3_AUDIT.md`. All weights and the signed counting remainder
are expanded in its statement.
-/

section

namespace Legendre.P2.Selberg

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- Normalization, pointwise bound, exact quadratic form, coefficient bound and signed
interval-counting inequality for the density `1 / d` on a finite squarefree support. -/
theorem finite_selberg_square (D : Finset ℕ) (hn : D.Nonempty)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k)
    (P : ℕ) (hP : ∀ d ∈ D, d ∣ P) :
    let G : ℝ := ∑ k ∈ D, 1 / (k.totient : ℝ)
    let y : ℕ → ℝ := fun k => (μ k : ℝ) / (G * (k.totient : ℝ))
    let w : ℕ → ℝ := fun d =>
      (d : ℝ) * ∑ k ∈ D with d ∣ k, (μ (k / d) : ℝ) * y k
    let r : Finset ℤ → ℕ → ℝ := fun I d =>
      ((I.filter fun m => (d : ℤ) ∣ m).card : ℝ) - (I.card : ℝ) / (d : ℝ)
    w 1 = 1 ∧
    (∀ m : ℕ, (if Nat.Coprime m P then (1 : ℝ) else 0) ≤
      (∑ d ∈ D with d ∣ m, w d) ^ 2) ∧
    (∑ a ∈ D, ∑ b ∈ D, w a * w b / (Nat.lcm a b : ℝ)) = 1 / G ∧
    (∀ d ∈ D, |w d| ≤ 1) ∧
    ∀ I : Finset ℤ, ((I.filter fun m => Nat.Coprime m.natAbs P).card : ℝ) ≤
      (I.card : ℝ) / G + ∑ a ∈ D, ∑ b ∈ D, w a * w b * r I (Nat.lcm a b) := by
  obtain ⟨k, hk⟩ := hn
  have h1 : 1 ∈ D := hclosed k hk 1 (one_dvd k)
  exact ⟨weight_one D h1 hsq, pointwise D h1 hsq P hP, quadratic_eq D h1 hclosed hsq,
    fun _ hd => abs_weight_le_one D hclosed hsq hd,
    fun I => sifted_card_le I D h1 hclosed hsq P hP⟩

end Legendre.P2.Selberg
