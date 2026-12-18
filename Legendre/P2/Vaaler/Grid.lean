-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Vaaler/Grid.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Vaaler.Aliasing
import Legendre.P2.Vaaler.Symmetry
import Legendre.P2.Vaaler.Fejer

/-!
# Values and derivatives at the interpolation nodes

We use the discrete Fourier calculation in the section “Vaaler 误差核，包括跳点” of
`audit_lemma_b.md`. At a grid point, positive frequencies can be paired with their
translates by minus the number of nodes. Taking a forward difference of the values
cancels the denominator in the resulting cotangent coefficient.
-/

noncomputable section
open Complex Finset
namespace Legendre.P2.Vaaler

private abbrev node (K j : ℕ) : ℝ := (j : ℝ) / ((K : ℝ) + 1)

private theorem char_grid_reflect (K j r : ℕ) (hr : r < K) :
    character (-((K - 1 - r + 1 : ℕ) : ℝ) * node K j) =
      character (((r + 1 : ℕ) : ℝ) * node K j) := by
  have he : ((K - 1 - r + 1 : ℕ) : ℝ) = (K : ℝ) - r := by
    rw [show K - 1 - r + 1 = K - r by omega, Nat.cast_sub (by omega)]
  rw [he, show -((K : ℝ) - r) * node K j =
    (((r + 1 : ℕ) : ℝ) * node K j) + ((-(j : ℤ) : ℤ) : ℝ) by
      unfold node
      push_cast
      field_simp
      ring, character_add, character_intCast, mul_one]

private theorem grid_fold (K j : ℕ) (c : ℤ → ℂ) :
    (∑ r ∈ range K, (c (r+1 : ℕ) * character (((r+1:ℕ):ℝ) * node K j) +
      c (-(↑(r+1:ℕ))) * character (-((r+1:ℕ):ℝ) * node K j))) =
    ∑ r ∈ range K, (c (r+1 : ℕ) + c ((r:ℤ) - K)) *
      character (((r+1:ℕ):ℝ) * node K j) := by
  rw [sum_add_distrib, ← sum_range_reflect (fun r : ℕ =>
    c (-(↑(r+1:ℕ))) * character (-((r+1:ℕ):ℝ) * node K j)), ← sum_add_distrib]
  refine sum_congr rfl fun r hr => ?_
  have hlt := mem_range.mp hr
  rw [char_grid_reflect K j r hlt]
  have hc : -(↑(K - 1 - r + 1 : ℕ) : ℤ) = (r:ℤ) - K := by omega
  rw [hc, add_mul]

private theorem grid_sum (K j : ℕ) (hj : 0 < j) (hjK : j ≤ K) :
    (∑ r ∈ range K, character (((r+1:ℕ):ℝ) * node K j)) = -1 := by
  have h := geom_grid_zero K j hj hjK
  rw [geom, sum_range_succ'] at h
  simpa [node] using eq_neg_of_add_eq_zero_left h

def dcoeff (K : ℕ) (k : ℤ) : ℂ := coeff K k * (2 * Real.pi * I * (k:ℂ))

private theorem dcoeff_eq (K : ℕ) (k : ℤ) (hk : k ≠ 0) :
    dcoeff K k = -(weight (|(k:ℝ)| / ((K:ℝ)+1)) : ℂ) := by
  unfold dcoeff coeff
  exact div_mul_cancel₀ _ (by simp [Real.pi_ne_zero, hk])

private theorem alias_deriv (K r : ℕ) (hr : r < K) :
    dcoeff K (r+1:ℕ) + dcoeff K ((r:ℤ)-K) = -1 := by
  rw [dcoeff_eq _ _ (by omega), dcoeff_eq _ _ (by omega)]
  simp only [Int.cast_natCast, Int.cast_sub]
  rw [alias_weight K r hr]
  push_cast
  ring

theorem hasDerivAt_poly_fourier (K : ℕ) (t : ℝ) :
    HasDerivAt (poly K)
      (∑ r ∈ range K, (dcoeff K (r+1:ℕ) * character (((r+1:ℕ):ℝ)*t) +
        dcoeff K (-(↑(r+1:ℕ))) * character (-((r+1:ℕ):ℝ)*t))) t := by
  unfold poly
  apply HasDerivAt.fun_sum
  intro r _
  unfold dcoeff
  simp only [Int.cast_neg, Int.cast_natCast, ← mul_assoc]
  convert ((character_mode_deriv ((r+1:ℕ):ℝ) t).const_mul (coeff K (r+1:ℕ))).add
    ((character_mode_deriv (-((r+1:ℕ):ℝ)) t).const_mul (coeff K (-(↑(r+1:ℕ))))) using 1
  push_cast
  ring

theorem poly_grid_hasDerivAt (K j : ℕ) (hj : 0 < j) (hjK : j ≤ K) :
    HasDerivAt (poly K) (1:ℂ) ((j:ℝ) / ((K:ℝ)+1)) := by
  have h := hasDerivAt_poly_fourier K (node K j)
  rw [grid_fold] at h
  have he : (∑ r ∈ range K, (dcoeff K (r+1:ℕ) + dcoeff K ((r:ℤ)-K)) *
      character (((r+1:ℕ):ℝ) * node K j)) =
      ∑ r ∈ range K, -character (((r+1:ℕ):ℝ) * node K j) :=
    sum_congr rfl (fun r hr => by rw [alias_deriv K r (mem_range.mp hr), neg_one_mul])
  simpa only [he, sum_neg_distrib, grid_sum K j hj hjK, neg_neg] using h

private theorem phase_step (K r j : ℕ) :
    character (((r+1:ℕ):ℝ) * node K (j+1)) =
      character (node K (r+1)) * character (((r+1:ℕ):ℝ) * node K j) := by
  rw [← character_add]
  congr 1
  unfold node
  push_cast
  ring

private theorem value_difference (K j : ℕ) :
    poly K (node K (j+1)) - poly K (node K j) =
    -((∑ r ∈ range K, character (((r+1:ℕ):ℝ)*node K (j+1))) +
      ∑ r ∈ range K, character (((r+1:ℕ):ℝ)*node K j)) / (2 * ((K:ℂ)+1)) := by
  unfold poly
  rw [grid_fold, grid_fold, ← sum_sub_distrib, ← sum_add_distrib, ← sum_neg_distrib,
    sum_div]
  refine sum_congr rfl fun r hr => ?_
  rw [phase_step, ← mul_sub, ← sub_one_mul, ← mul_assoc, alias_difference K r (mem_range.mp hr)]
  ring

theorem poly_grid_value (K j : ℕ) (hj : 0 < j) (hjK : j ≤ K) :
    poly K ((j:ℝ) / ((K:ℝ)+1)) = (((j:ℝ) / ((K:ℝ)+1) - 1/2 : ℝ) : ℂ) := by
  have hN : (K:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero K
  induction j with
  | zero => omega
  | succ j ih =>
    have h := value_difference K j
    rw [grid_sum K (j+1) (by omega) hjK] at h
    by_cases hj' : j = 0
    · subst j
      have hp0 : poly K (node K 0) = 0 := by simp [node]
      rw [hp0] at h
      simp only [node, Nat.cast_zero, zero_div, mul_zero, character_zero, sum_const,
        card_range, nsmul_eq_mul, mul_one, sub_zero] at h
      rw [h]
      push_cast
      field_simp
      ring
    · have hj0 : j > 0 := by omega
      rw [grid_sum K j hj0 (by omega), show poly K (node K j) = _ from ih hj0 (by omega)] at h
      rw [sub_eq_iff_eq_add.mp h]
      push_cast
      field_simp [hN]
      ring

end Legendre.P2.Vaaler
