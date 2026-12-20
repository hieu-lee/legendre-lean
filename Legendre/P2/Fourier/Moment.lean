-- Adapted from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G19/Weighted.lean
-- at commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- https://github.com/bernkastel299792458/legendre-almost-primes
import Legendre.P2.Vaaler.Basic

/-! The second moment on an enlarged outer support. -/

namespace Legendre.P2.Fourier

open Vaaler (character character_add character_neg)
open scoped BigOperators ComplexConjugate
noncomputable section

def singleSum (I J : Finset ℕ) (a b : ℕ → ℂ) (Y : ℝ) : ℂ :=
  ∑ u ∈ I, ∑ v ∈ J, a u * b v * character (Y/((u : ℝ)*v))

private theorem fourier_pair (t s : ℝ) :
    character t * conj (character s) = character (t-s) := by
  rw [sub_eq_add_neg, character_add, character_neg]

private theorem moment_identity (T J : Finset ℕ) (b : ℕ → ℂ) (Y : ℝ) :
    ((∑ u ∈ T, ‖∑ v ∈ J, b v * character (Y/((u : ℝ)*v))‖^2 : ℝ) : ℂ) =
      ∑ v ∈ J, ∑ w ∈ J, (b v * conj (b w)) *
        ∑ u ∈ T, character (Y*((v : ℝ)⁻¹-(w : ℝ)⁻¹)/u) := by
  calc
    _ = ∑ u ∈ T, ∑ v ∈ J, ∑ w ∈ J, (b v * conj (b w)) *
          character (Y*((v : ℝ)⁻¹-(w : ℝ)⁻¹)/u) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro u _
      simp only [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, map_mul,
        Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      apply Finset.sum_congr rfl
      intro w _
      calc
        _ = (b v * conj (b w)) *
            (character (Y/((u : ℝ)*v)) * conj (character (Y/((u : ℝ)*w)))) := by ring
        _ = _ := by
          rw [fourier_pair]
          apply congrArg ((b v * conj (b w)) * ·)
          apply congrArg character
          simp only [div_eq_mul_inv, mul_inv_rev]
          ring
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

/-- Cauchy on the outer support followed by the full-lattice pair bounds. -/
theorem singleSum_sq_le (I J T : Finset ℕ) (a b : ℕ → ℂ) (Y : ℝ)
    (K : ℕ → ℕ → ℝ) (hI : I ⊆ T)
    (hpair : ∀ v ∈ J, ∀ w ∈ J,
      ‖∑ u ∈ T, character (Y*((v : ℝ)⁻¹-(w : ℝ)⁻¹)/u)‖ ≤ K v w) :
    ‖singleSum I J a b Y‖^2 ≤
      (∑ u ∈ I, ‖a u‖^2) * ∑ v ∈ J, ∑ w ∈ J, ‖b v‖ * ‖b w‖ * K v w := by
  let S (u : ℕ) := ∑ v ∈ J, b v * character (Y/((u : ℝ)*v))
  have hmass : 0 ≤ ∑ u ∈ I, ‖a u‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hS : singleSum I J a b Y = ∑ u ∈ I, a u * S u := by
    simp only [singleSum, S, Finset.mul_sum, mul_assoc]
  rw [hS]
  calc
    _ ≤ (∑ u ∈ I, ‖a u‖ * ‖S u‖)^2 := by
      simpa only [norm_mul] using
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I (fun u => a u * S u)) 2
    _ ≤ (∑ u ∈ I, ‖a u‖^2) * ∑ u ∈ I, ‖S u‖^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq I (fun u => ‖a u‖) (fun u => ‖S u‖)
    _ ≤ (∑ u ∈ I, ‖a u‖^2) * ∑ u ∈ T, ‖S u‖^2 :=
      mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => sq_nonneg _)) hmass
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hmass
      rw [← Complex.norm_of_nonneg (Finset.sum_nonneg (s := T) (f := fun u => ‖S u‖^2)
        (fun _ _ => sq_nonneg _)), moment_identity T J b Y]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w hw => ?_)
      simp only [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hpair v hv w hw)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))


/-- A symmetric nonnegative pair estimate can be charged by its maximum row sum. -/
theorem singleSum_sq_le_row (I J T : Finset ℕ) (a b : ℕ → ℂ) (Y : ℝ)
    (K : ℕ → ℕ → ℝ) (R : ℝ) (hI : I ⊆ T)
    (hpair : ∀ v ∈ J, ∀ w ∈ J,
      ‖∑ u ∈ T, character (Y*((v : ℝ)⁻¹-(w : ℝ)⁻¹)/u)‖ ≤ K v w)
    (hsym : ∀ v ∈ J, ∀ w ∈ J, K v w = K w v)
    (hrow : ∀ v ∈ J, ∑ w ∈ J, K v w ≤ R) :
    ‖singleSum I J a b Y‖^2 ≤
      (∑ u ∈ I, ‖a u‖^2) * ((∑ v ∈ J, ‖b v‖^2) * R) := by
  have hmass : 0 ≤ ∑ u ∈ I, ‖a u‖^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  refine (singleSum_sq_le I J T a b Y K hI hpair).trans
    (mul_le_mul_of_nonneg_left ?_ hmass)
  have hswap : (∑ v ∈ J, ∑ w ∈ J, ‖b w‖^2*K v w) =
      ∑ v ∈ J, ∑ w ∈ J, ‖b v‖^2*K v w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w hw => by
      rw [hsym w hw v hv]
  calc
    _ ≤ ∑ v ∈ J, ∑ w ∈ J, ((‖b v‖^2+‖b w‖^2)*K v w)/2 := by
      apply Finset.sum_le_sum fun v hv => Finset.sum_le_sum fun w hw => ?_
      have h := mul_le_mul_of_nonneg_right (sq_nonneg (‖b v‖-‖b w‖))
        ((norm_nonneg _).trans (hpair v hv w hw))
      nlinarith only [h]
    _ = ∑ v ∈ J, ∑ w ∈ J, ‖b v‖^2*K v w := by
      simp only [add_mul, ← Finset.sum_div, Finset.sum_add_distrib, hswap]
      ring
    _ = ∑ v ∈ J, ‖b v‖^2 * ∑ w ∈ J, K v w := by simp only [Finset.mul_sum]
    _ ≤ ∑ v ∈ J, ‖b v‖^2 * R :=
      Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (hrow v hv) (sq_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

end
end Legendre.P2.Fourier
