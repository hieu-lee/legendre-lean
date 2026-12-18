-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Selberg/Basic.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.

import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Field

/-!
# Normalized Selberg weights on a finite support

Definitions, normalization and pointwise majorization from §3 of `V3_review_lowest/R3_AUDIT.md`.
The modulus may be any common multiple of the support.
-/

section

namespace Legendre.P2.Selberg

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable section

/-- The Gram denominator for density `1 / d`. -/
def gram (D : Finset ℕ) : ℝ := ∑ k ∈ D, 1 / (k.totient : ℝ)

/-- Diagonal coordinates of the normalized optimal weight. -/
def dual (D : Finset ℕ) (k : ℕ) : ℝ := (μ k : ℝ) / (gram D * (k.totient : ℝ))

/-- The inverse Möbius transform on multiples in the finite support. -/
def weight (D : Finset ℕ) (d : ℕ) : ℝ :=
  (d : ℝ) * ∑ k ∈ D with d ∣ k, (μ (k / d) : ℝ) * dual D k

/-- The term at one makes the denominator positive. -/
theorem gram_pos (D : Finset ℕ) (h1 : 1 ∈ D) : 0 < gram D := by
  unfold gram
  apply sum_pos' (fun k _ => by positivity)
  exact ⟨1, h1, by simp⟩

/-- The normalized Selberg weight has its required value at one. -/
theorem weight_one (D : Finset ℕ) (h1 : 1 ∈ D) (hsq : ∀ k ∈ D, Squarefree k) :
    weight D 1 = 1 := by
  simp only [weight, Nat.cast_one, one_dvd, filter_true, Nat.div_one, one_mul, dual]
  calc
    ∑ k ∈ D, (μ k : ℝ) * ((μ k : ℝ) / (gram D * (k.totient : ℝ))) =
        ∑ k ∈ D, (1 / (k.totient : ℝ)) / gram D := by
      apply sum_congr rfl
      intro k hk
      have hμ : (μ k : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree (hsq k hk)
      rw [div_eq_mul_inv, mul_inv, ← mul_assoc, ← sq, hμ]
      ring
    _ = 1 := by rw [← sum_div, ← gram, div_self (gram_pos D h1).ne']

/-- Mathlib's upper Möbius sieve with these specific normalized coefficients. -/
theorem upperMoebius (D : Finset ℕ) (h1 : 1 ∈ D) (hsq : ∀ k ∈ D, Squarefree k) :
    BoundingSieve.IsUpperMoebius (BoundingSieve.lambdaSquared (weight D)) :=
  BoundingSieve.upperMoebius_lambdaSquared _ (weight_one D h1 hsq)

/-- Every survivor receives weight one and the square is everywhere nonnegative. -/
theorem pointwise (D : Finset ℕ) (h1 : 1 ∈ D) (hsq : ∀ k ∈ D, Squarefree k)
    (P : ℕ) (hP : ∀ d ∈ D, d ∣ P) (m : ℕ) :
    (if Nat.Coprime m P then (1 : ℝ) else 0) ≤ (∑ d ∈ D with d ∣ m, weight D d) ^ 2 := by
  by_cases hc : Nat.Coprime m P
  · have hfilter : D.filter (fun d => d ∣ m) = {1} := by
      ext d
      simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hd, hm⟩ => Nat.eq_one_of_dvd_coprimes hc hm (hP d hd),
        fun h => h ▸ ⟨h1, one_dvd m⟩⟩
    rw [ite_eq_left hc, hfilter, sum_singleton, weight_one D h1 hsq, one_pow]
  · simpa [hc] using sq_nonneg (∑ d ∈ D with d ∣ m, weight D d)

end

end Legendre.P2.Selberg
