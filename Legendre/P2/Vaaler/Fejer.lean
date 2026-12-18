-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Vaaler/Fejer.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Vaaler.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# The Fejér kernel

This proves the square formula and the node data of the kernel from the
statement and finite trigonometric interpolation section of R4, VAALER_PROOF.
-/

noncomputable section
open Finset Complex
open scoped ComplexConjugate
namespace Legendre.P2.Vaaler

/-- The geometric sum with frequencies from zero to `n - 1`. -/
def geom (n : ℕ) (t : ℝ) : ℂ := ∑ j ∈ range n, character ((j : ℝ) * t)

private def pair (j : ℕ) (t : ℝ) : ℂ :=
  character (((j+1:ℕ):ℝ) * t) + character (-((j+1:ℕ):ℝ) * t)

private theorem char_mul_conj (x y : ℝ) :
    character x * conj (character y) = character (x-y) := by
  rw [← character_neg, ← character_add, sub_eq_add_neg]

private theorem square_sum_edge (n : ℕ) (t : ℝ) :
    character ((n:ℝ)*t) * conj (geom n t) + geom n t * conj (character ((n:ℝ)*t)) =
      ∑ j ∈ range n, pair j t := by
  rw [geom, map_sum, mul_sum, sum_mul, ← sum_add_distrib,
    ← sum_range_reflect (fun j => pair j t) n]
  refine sum_congr rfl fun j hj => ?_
  have hjn := mem_range.mp hj
  have hn : 1 ≤ n := by omega
  have hsub : j ≤ n - 1 := by omega
  simp only [pair, char_mul_conj, Nat.cast_add, Nat.cast_one, Nat.cast_sub hsub,
    Nat.cast_sub hn]
  congr 1 <;> congr 1 <;> ring

private theorem square_geom (n : ℕ) (t : ℝ) :
    geom n t * conj (geom n t) =
      (n:ℂ) + ∑ j ∈ range n, ((n:ℂ) - (j+1 : ℕ)) * pair j t := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    have hg : geom (n+1) t = geom n t + character ((n:ℝ)*t) := sum_range_succ _ _
    rw [hg, map_add]
    have hdiag : character ((n:ℝ)*t) * conj (character ((n:ℝ)*t)) = 1 := by
      simp [char_mul_conj]
    calc
      _ = geom n t * conj (geom n t) +
          (character ((n:ℝ)*t) * conj (geom n t) +
          geom n t * conj (character ((n:ℝ)*t))) +
          character ((n:ℝ)*t) * conj (character ((n:ℝ)*t)) := by ring
      _ = _ := by
        rw [ih, square_sum_edge, hdiag, sum_range_succ]
        simp only [Nat.cast_succ, sub_self, zero_mul, add_zero]
        have hsplit : ∀ j : ℕ, ((n:ℂ)+1 - (j+1 : ℕ)) * pair j t =
            ((n:ℂ) - (j+1 : ℕ)) * pair j t + pair j t := by intro j; ring
        simp only [Nat.cast_add, Nat.cast_one] at hsplit
        simp_rw [hsplit]
        rw [sum_add_distrib]
        ring

/-- Equality in ℂ, so the formula also records that the Fourier series is real. -/
theorem fejer_eq_norm_sq (K : ℕ) (t : ℝ) :
    fejer K t = ((‖geom (K+1) t‖ ^ 2 / ((K:ℝ)+1) : ℝ) : ℂ) := by
  have hN : (K:ℂ)+1 ≠ 0 := by exact_mod_cast (show (K:ℝ)+1 ≠ 0 by positivity)
  rw [Complex.ofReal_div, Complex.ofReal_pow, ← Complex.mul_conj', square_geom,
    sum_range_succ]
  simp only [Nat.cast_add, Nat.cast_one, sub_self, zero_mul, add_zero, Complex.ofReal_add,
    Complex.ofReal_natCast, Complex.ofReal_one]
  rw [eq_div_iff hN, fejer, add_mul, one_mul, sum_mul]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  simp only [pair, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_natCast, Nat.cast_add, Nat.cast_one]
  field_simp

theorem fejer_nonneg (K : ℕ) (t : ℝ) : 0 ≤ (fejer K t).re := by
  rw [fejer_eq_norm_sq, Complex.ofReal_re]
  positivity

theorem fejer_real (K : ℕ) (t : ℝ) : ((fejer K t).re : ℂ) = fejer K t := by
  rw [fejer_eq_norm_sq, Complex.ofReal_re]

theorem fejer_int (K : ℕ) (m : ℤ) : fejer K (m:ℝ) = (K:ℂ)+1 := by
  rw [fejer_eq_norm_sq]
  have hg : geom (K+1) (m:ℝ) = (K:ℂ)+1 := by
    have hone (j : ℕ) : character ((j:ℝ)*m) = 1 := by
      simpa only [Int.cast_mul, Int.cast_natCast] using character_intCast ((j : ℤ) * m)
    simp [geom, hone]
  rw [hg]
  have hN : 0 ≤ (K:ℝ)+1 := by positivity
  have hn : ‖(K:ℂ)+1‖ = (K:ℝ)+1 := by
    simpa using (Complex.norm_of_nonneg hN)
  rw [hn]
  have h : ((K:ℝ)+1)^2 / ((K:ℝ)+1) = (K:ℝ)+1 := by
    field_simp
  rw [h]
  push_cast
  rfl

private theorem geom_character_nat_mul (n : ℕ) (x : ℝ) : character ((n:ℝ)*x) = character x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_succ, add_mul, character_add, ih, pow_succ]

theorem geom_grid_zero (K j : ℕ) (hj : 0 < j) (hjK : j ≤ K) :
    geom (K+1) ((j:ℝ)/((K:ℝ)+1)) = 0 := by
  let x : ℝ := (j:ℝ)/((K:ℝ)+1)
  have hne : character x ≠ 1 := by
    intro he
    have hn : ¬ K+1 ∣ j := by
      intro hd
      have := Nat.le_of_dvd hj hd
      omega
    apply hn
    apply (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := j) (N := K+1) (by omega)).mp
    convert he using 2
    dsimp [x, character]
    push_cast
    ring
  have hp : character x ^ (K+1) = 1 := by
    rw [← geom_character_nat_mul]
    have hx : ((K+1:ℕ):ℝ)*x = j := by
      dsimp [x]
      push_cast
      field_simp
    rw [hx]
    exact_mod_cast character_intCast (j:ℤ)
  change geom (K+1) x = 0
  simp only [geom, geom_character_nat_mul]
  rw [geom_sum_eq hne, hp]
  simp

theorem fejer_grid_zero (K j : ℕ) (hj : 0 < j) (hjK : j ≤ K) :
    fejer K ((j:ℝ)/((K:ℝ)+1)) = 0 := by
  simp [fejer_eq_norm_sq, geom_grid_zero K j hj hjK]

theorem deriv_fejer_grid_zero (K j : ℕ) (hj : 0 < j) (hjK : j ≤ K) :
    deriv (fun t => (fejer K t).re) ((j:ℝ)/((K:ℝ)+1)) = 0 := by
  apply IsLocalMin.deriv_eq_zero
  apply Filter.Eventually.of_forall
  intro t
  change (fejer K _).re ≤ (fejer K t).re
  rw [fejer_grid_zero K j hj hjK]
  exact fejer_nonneg K t

end Legendre.P2.Vaaler
