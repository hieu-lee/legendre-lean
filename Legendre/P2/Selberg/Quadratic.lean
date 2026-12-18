-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Selberg/Quadratic.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.

import Legendre.P2.Selberg.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The exact Selberg quadratic form

We specialize the divisor-sum diagonalization in Mathlib's Selberg sieve to the kernel
`1 / lcm a b` on a finite divisor-closed support. The upper Möbius inversion and its
evaluation at the optimal weight give the main term in §3 of `V3_review_lowest/R3_AUDIT.md`.
-/

section

namespace Legendre.P2.Selberg

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- On a divisor-closed support the divisors of a positive member appear in full. -/
theorem filter_dvd_eq_divisors (D : Finset ℕ)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) {n : ℕ} (hn : n ∈ D) (hn0 : n ≠ 0) :
    D.filter (fun d => d ∣ n) = n.divisors := by
  ext d
  simp only [mem_filter, Nat.mem_divisors]
  exact ⟨fun h => ⟨h.2, hn0⟩, fun h => ⟨hclosed n hn d h.1, h.1⟩⟩

/-- The elementary divisor sum of the Möbius function, with values in ℝ. -/
theorem sum_moebius_divisors_real (n : ℕ) :
    (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then 1 else 0 := by
  change (∑ d ∈ n.divisors, (↑μ : ArithmeticFunction ℝ) d) = _
  rw [← ArithmeticFunction.coe_mul_zeta_apply, coe_moebius_mul_coe_zeta, one_apply]

private theorem moebius_interval (D : Finset ℕ)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D)
    (k n : ℕ) (hn : n ∈ D) (hn0 : n ≠ 0) :
    (∑ d ∈ D, if k ∣ d ∧ d ∣ n then (μ (n / d) : ℝ) else 0) =
      if n = k then 1 else 0 := by
  by_cases hkn : k ∣ n
  · have hk : 0 < k := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn0 hkn)
    have htest : n / k = 1 ↔ n = k := by
      simpa using (Nat.div_eq_iff_eq_mul_left (c := 1) hk hkn)
    calc
      _ = ∑ d ∈ D with d ∣ n, if k ∣ d then (μ (n / d) : ℝ) else 0 := by
        rw [sum_filter]
        apply sum_congr rfl
        intro d _
        by_cases h : d ∣ n <;> simp [h]
      _ = ∑ d ∈ n.divisors, (fun e => if e ∣ n / k then (μ e : ℝ) else 0) (n / d) := by
        rw [filter_dvd_eq_divisors D hclosed hn hn0]
        apply sum_congr rfl
        intro d hd
        simp [Nat.div_dvd_div_iff_left (Nat.pos_of_ne_zero hn0) (Nat.dvd_of_mem_divisors hd) hkn]
      _ = ∑ e ∈ (n / k).divisors, (μ e : ℝ) := by
        rw [Nat.sum_div_divisors n (fun e => if e ∣ n / k then (μ e : ℝ) else 0)]
        rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd hn0 (Nat.div_dvd_of_dvd hkn)]
      _ = _ := by simp only [sum_moebius_divisors_real, htest]
  · have hne : n ≠ k := by rintro rfl; exact hkn dvd_rfl
    simp only [hne, ite_false]
    apply sum_eq_zero
    intro d _
    exact ite_eq_right (fun h => hkn (h.1.trans h.2))

/-- Möbius inversion along the multiples in the support recovers the dual coordinates. -/
theorem weight_transform (D : Finset ℕ)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k)
    {k : ℕ} (hk : k ∈ D) :
    (∑ d ∈ D with k ∣ d, weight D d / (d : ℝ)) = dual D k := by
  calc
    _ = ∑ d ∈ D, ∑ n ∈ D, if k ∣ d ∧ d ∣ n then (μ (n / d) : ℝ) * dual D n else 0 := by
      rw [sum_filter]
      apply sum_congr rfl
      intro d hd
      have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (hsq d hd).ne_zero
      by_cases hkd : k ∣ d
      · simp [hkd, weight, hd0, sum_filter]
      · simp [hkd]
    _ = ∑ n ∈ D, (if n = k then 1 else 0) * dual D n := by
      rw [sum_comm]
      apply sum_congr rfl
      intro n hn
      rw [← moebius_interval D hclosed k n hn (hsq n hn).ne_zero, sum_mul]
      simp only [ite_mul, zero_mul]
    _ = dual D k := by simp [ite_mul, hk]

/-- The divisor-sum diagonalization for arbitrary real weights supported on `D`. -/
theorem quadratic_diagonal (D : Finset ℕ)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hpos : ∀ k ∈ D, k ≠ 0)
    (w : ℕ → ℝ) :
    (∑ a ∈ D, ∑ b ∈ D, w a * w b / (Nat.lcm a b : ℝ)) =
      ∑ k ∈ D, (k.totient : ℝ) * (∑ d ∈ D with k ∣ d, w d / (d : ℝ)) ^ 2 := by
  calc
    _ = ∑ a ∈ D, ∑ b ∈ D, ∑ k ∈ D, if k ∣ Nat.gcd a b then
        (k.totient : ℝ) * (w a / a) * (w b / b) else 0 := by
      refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
      have hg := hclosed a ha _ (Nat.gcd_dvd_left a b)
      have hg0 := Nat.gcd_ne_zero_left (n := b) (hpos a ha)
      rw [← sum_filter, ← sum_mul, ← sum_mul, filter_dvd_eq_divisors D hclosed hg hg0]
      have hφ : (∑ k ∈ (Nat.gcd a b).divisors, (k.totient : ℝ)) = Nat.gcd a b := by
        exact_mod_cast Nat.sum_totient (Nat.gcd a b)
      rw [hφ]
      have he : (a.gcd b : ℝ) * (a.lcm b : ℝ) = (a : ℝ) * (b : ℝ) := by
        exact_mod_cast Nat.gcd_mul_lcm a b
      have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast hpos a ha
      have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hpos b hb
      have hl0 : (a.lcm b : ℝ) ≠ 0 := by exact_mod_cast Nat.lcm_ne_zero (hpos a ha) (hpos b hb)
      field_simp
      linear_combination -(w a * w b) * he
    _ = ∑ k ∈ D, ∑ a ∈ D, ∑ b ∈ D, if k ∣ Nat.gcd a b then
        (k.totient : ℝ) * (w a / a) * (w b / b) else 0 := by
      rw [eq_comm, sum_comm, sum_congr rfl fun _ _ => sum_comm]
    _ = _ := by
      simp_rw [sq, sum_mul, mul_sum, sum_filter, ite_sum_zero, ← ite_and, Nat.dvd_gcd_iff, mul_assoc]

/-- The quadratic form of the normalized Selberg weights equals exactly the reciprocal Gram sum. -/
theorem quadratic_eq (D : Finset ℕ) (h1 : 1 ∈ D)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k) :
    (∑ a ∈ D, ∑ b ∈ D, weight D a * weight D b / (Nat.lcm a b : ℝ)) = 1 / gram D := by
  rw [quadratic_diagonal D hclosed (fun k hk => (hsq k hk).ne_zero)]
  have hG := (gram_pos D h1).ne'
  calc
    _ = ∑ k ∈ D, (1 / (k.totient : ℝ)) / (gram D) ^ 2 := by
      refine sum_congr rfl fun k hk => ?_
      rw [weight_transform D hclosed hsq hk, dual]
      have hφ : (k.totient : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (hsq k hk).ne_zero)).ne'
      have hμ : (μ k : ℝ) ^ 2 = 1 := by
        exact_mod_cast moebius_sq_eq_one_of_squarefree (hsq k hk)
      rw [div_pow, mul_pow, hμ]
      field_simp
    _ = 1 / gram D := by
      rw [← sum_div, ← gram]
      field_simp

end Legendre.P2.Selberg

