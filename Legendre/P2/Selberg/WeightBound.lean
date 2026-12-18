-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Selberg/WeightBound.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.

import Legendre.P2.Selberg.Basic

/-!
# Absolute value of the optimal Selberg coefficient

This is the individual coefficient bound in §3 of V3's R3 audit.  For each
multiple `k` of `d` the proof charges `d / φ(k)` to the divisors
`k / a`, where `a ∣ d`. Squarefreeness makes these charges disjoint.
-/

section

namespace Legendre.P2.Selberg

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private theorem lcm_quotient_eq {d k a : ℕ} (hk : Squarefree k)
    (had : a ∣ d) (hdk : d ∣ k) : d.lcm (k / a) = k := by
  have hak := had.trans hdk
  have hprod := Nat.mul_div_cancel' hak
  have hc : a.Coprime (k / a) := Nat.coprime_of_squarefree_mul (by rwa [hprod])
  apply Nat.dvd_antisymm (Nat.lcm_dvd hdk (Nat.div_dvd_of_dvd hak))
  calc
    k = a.lcm (k / a) := hprod.symm.trans hc.lcm_eq_mul.symm
    _ ∣ d.lcm (k / a) :=
      Nat.lcm_dvd (had.trans (Nat.dvd_lcm_left _ _)) (Nat.dvd_lcm_right _ _)

private theorem split_totient_mass {d k : ℕ} (hk : Squarefree k) (hdk : d ∣ k) :
    (d : ℝ) * (1 / (k.totient : ℝ)) =
      ∑ a ∈ d.divisors, 1 / ((k / a).totient : ℝ) := by
  have hsum : (∑ a ∈ d.divisors, (a.totient : ℝ)) = d := by
    exact_mod_cast Nat.sum_totient d
  rw [← hsum, sum_mul]
  apply sum_congr rfl
  intro a ha
  have hak := (Nat.dvd_of_mem_divisors ha).trans hdk
  have hprod := Nat.mul_div_cancel' hak
  have hc : a.Coprime (k / a) := Nat.coprime_of_squarefree_mul (by rwa [hprod])
  have hphi : k.totient = a.totient * (k / a).totient :=
    (congrArg Nat.totient hprod).symm.trans (Nat.totient_mul hc)
  have ha0 : (a.totient : ℝ) ≠ 0 := by
    have ha' := ((hk.squarefree_of_dvd hak).ne_zero)
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero ha')).ne'
  rw [hphi, Nat.cast_mul]
  rw [one_div, one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ ha0, one_mul]

private theorem multiples_mass_le (D : Finset ℕ)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D)
    (hsq : ∀ k ∈ D, Squarefree k) (d : ℕ) :
    (d : ℝ) * (∑ k ∈ D with d ∣ k, 1 / (k.totient : ℝ)) ≤
      ∑ j ∈ D, 1 / (j.totient : ℝ) := by
  let S := D.filter (d ∣ ·)
  let pairs := S ×ˢ d.divisors
  let q (x : ℕ × ℕ) := x.1 / x.2
  have details {x : ℕ × ℕ} (hx : x ∈ pairs) :
      x.1 ∈ D ∧ d ∣ x.1 ∧ x.2 ∣ d := by
    obtain ⟨hxk, hxa⟩ := mem_product.mp hx
    exact ⟨(mem_filter.mp hxk).1, (mem_filter.mp hxk).2, Nat.dvd_of_mem_divisors hxa⟩
  have hsub : pairs.image q ⊆ D := by
    intro j hj
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
    obtain ⟨hk, hdk, had⟩ := details hx
    exact hclosed _ hk _ (Nat.div_dvd_of_dvd (had.trans hdk))
  have recover {x : ℕ × ℕ} (hx : x ∈ pairs) : d.lcm (q x) = x.1 ∧ x.1 / q x = x.2 := by
    obtain ⟨hk, hdk, had⟩ := details hx
    exact ⟨lcm_quotient_eq (hsq _ hk) had hdk,
      Nat.div_div_self (had.trans hdk) (hsq _ hk).ne_zero⟩
  have hinj : Set.InjOn q ↑pairs := by
    intro x hx y hy hxy
    obtain ⟨hxk, hxa⟩ := recover hx
    obtain ⟨hyk, hya⟩ := recover hy
    have hk : x.1 = y.1 := by rw [← hxk, ← hyk, hxy]
    exact Prod.ext hk (by rw [← hxa, ← hya, hk, hxy])
  calc
    (d : ℝ) * (∑ k ∈ S, 1 / (k.totient : ℝ)) =
        ∑ k ∈ S, ∑ a ∈ d.divisors, 1 / ((k / a).totient : ℝ) := by
          rw [mul_sum]
          exact sum_congr rfl fun k hk ↦
            split_totient_mass (hsq _ (mem_filter.mp hk).1) (mem_filter.mp hk).2
    _ = ∑ j ∈ pairs.image q, 1 / (j.totient : ℝ) := by
      rw [sum_image hinj]
      exact (sum_product S d.divisors (fun x ↦ 1 / ((q x).totient : ℝ))).symm
    _ ≤ ∑ j ∈ D, 1 / (j.totient : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ by positivity)

/-- Each individual coefficient of the normalized square has absolute value at most one. -/
theorem abs_weight_le_one (D : Finset ℕ) (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D)
    (hsq : ∀ k ∈ D, Squarefree k) {d : ℕ} (hd : d ∈ D) : |weight D d| ≤ 1 := by
  have hG := gram_pos D (hclosed _ hd _ (one_dvd d))
  have habs {n : ℕ} (hn : Squarefree n) : |(μ n : ℝ)| = 1 := by
    rw [← Int.cast_abs, abs_moebius_eq_one_of_squarefree hn, Int.cast_one]
  let S := D.filter (d ∣ ·)
  have hterm (k : ℕ) (hk : k ∈ S) :
      |(μ (k / d) : ℝ) * dual D k| * gram D = 1 / (k.totient : ℝ) := by
    obtain ⟨hD, hdk⟩ := mem_filter.mp hk
    have hsf := hsq k hD
    have hp : 0 < (k.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hsf.ne_zero)
    rw [dual, abs_mul, habs (hsf.squarefree_of_dvd (Nat.div_dvd_of_dvd hdk)),
      abs_div, habs hsf, abs_of_pos (mul_pos hG hp), one_mul]
    rw [one_div, one_div, mul_inv, mul_right_comm, inv_mul_cancel₀ hG.ne', one_mul]
  apply le_of_mul_le_mul_right _ hG
  calc
    |weight D d| * gram D =
        ((d : ℝ) * |∑ k ∈ S, (μ (k / d) : ℝ) * dual D k|) * gram D := by
          rw [weight, abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
    _ ≤ ((d : ℝ) * ∑ k ∈ S, |(μ (k / d) : ℝ) * dual D k|) * gram D :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg d)) hG.le
    _ = (d : ℝ) * (∑ k ∈ S, 1 / (k.totient : ℝ)) := by
      rw [mul_assoc, sum_mul, sum_congr rfl hterm]
    _ ≤ 1 * gram D := by simpa [gram, S] using multiples_mass_le D hclosed hsq d

end Legendre.P2.Selberg
