-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Vaaler/Symmetry.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Vaaler.Basic

/-! # Symmetry and differentiation of the Fourier modes
These are the real-valuedness, reflection, and period reductions used in R4's
pointwise-error argument. -/

noncomputable section
open Complex
namespace Legendre.P2.Vaaler

theorem coeff_neg (K : ℕ) (k : ℤ) : coeff K (-k) = -coeff K k := by
  simp [coeff, neg_div, div_neg]

theorem coeff_conj (K : ℕ) (k : ℤ) : (starRingEnd ℂ) (coeff K k) = -coeff K k := by
  simp [coeff, map_ofNat, neg_div, div_neg]

theorem poly_real (K : ℕ) (t : ℝ) : ((poly K t).re : ℂ) = poly K t := by
  apply Complex.ext
  · simp
  · suffices h : (starRingEnd ℂ) (poly K t) = poly K t by
      have hh := congrArg Complex.im h
      simp at hh ⊢
      linarith
    unfold poly
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [neg_mul, character_neg, coeff_neg, map_add, map_mul, map_neg,
      coeff_conj, starRingEnd_self_apply, neg_neg]
    ring

theorem poly_neg (K : ℕ) (t : ℝ) : poly K (-t) = -poly K t := by
  unfold poly
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [coeff_neg, neg_mul, mul_neg, neg_neg]
  ring

@[simp] theorem poly_zero (K : ℕ) : poly K 0 = 0 := by
  simp only [poly, mul_zero, character_zero, mul_one, coeff_neg, add_neg_cancel, Finset.sum_const_zero]

theorem fejer_neg (K : ℕ) (t : ℝ) : fejer K (-t) = fejer K t := by
  unfold fejer
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [neg_mul, mul_neg, neg_neg, add_comm]

private theorem mode_shift (k m : ℤ) (x : ℝ) :
    character ((k:ℝ) * (x + m)) = character ((k:ℝ) * x) := by
  rw [mul_add, character_add, ← Int.cast_mul, character_intCast, mul_one]

theorem poly_add_int (K : ℕ) (t : ℝ) (m : ℤ) : poly K (t + m) = poly K t := by
  unfold poly
  apply Finset.sum_congr rfl
  intro j _
  have hp := mode_shift (↑(j+1:ℕ)) m t
  have hm := mode_shift (-(↑(j+1:ℕ))) m t
  push_cast at hp hm ⊢
  rw [hp, hm]

theorem fejer_add_int (K : ℕ) (t : ℝ) (m : ℤ) : fejer K (t + m) = fejer K t := by
  unfold fejer
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hp := mode_shift (↑(j+1:ℕ)) m t
  have hm := mode_shift (-(↑(j+1:ℕ))) m t
  push_cast at hp hm ⊢
  rw [hp, hm]

theorem character_nat_mul (m : ℕ) (t : ℝ) : character (m*t) = character t ^ m := by
  induction m with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, add_mul, one_mul, character_add, ih, pow_succ]

theorem character_ne_zero (x : ℝ) : character x ≠ 0 := Complex.exp_ne_zero _

theorem character_mode_deriv (u t : ℝ) :
    HasDerivAt (fun x => character (u*x))
      (character (u*t) * (2 * (Real.pi:ℂ) * I * (u:ℂ))) t := by
  let c : ℂ := 2 * Real.pi * I * u
  have hd := ((Complex.hasDerivAt_exp (c*(t:ℂ))).comp (t:ℂ)
    ((hasDerivAt_id (t:ℂ)).const_mul c)).comp_ofReal
  convert hd using 1
  · funext x
    unfold character
    push_cast
    congr 1
    dsimp [c]
    ring
  · unfold character
    push_cast
    dsimp [c]
    ring_nf

theorem character_injOn : Set.InjOn character (Set.Ioo (0:ℝ) 1) := by
  intro x hx y hy heq
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp heq
  have hi := congrArg Complex.im hm
  simp at hi
  have he : x = y + (m:ℝ) := by nlinarith [Real.pi_pos]
  have hm0 : m = 0 := by
    obtain ⟨hx₁,hx₂⟩ := hx
    obtain ⟨hy₁,hy₂⟩ := hy
    have a : (-1:ℝ) < m := by linarith
    have b : (m:ℝ) < 1 := by linarith
    have a' : (-1:ℤ) < m := by exact_mod_cast a
    have b' : m < 1 := by exact_mod_cast b
    omega
  simpa [hm0] using he

end Legendre.P2.Vaaler
