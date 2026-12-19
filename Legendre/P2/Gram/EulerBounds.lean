-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G13/EulerBounds.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Gram.EulerCenter
import Legendre.P2.Gram.EulerProduct
import Legendre.P2.Gram.EulerTail
import Legendre.P2.Gram.EulerGamma
import Legendre.P2.Gram.G2a

/-! S1 SINGLETON (1). The cutoff 8000 = 20³ gives a uniform numerical
enclosure of the centers and error moments for all larger finite sieves. -/
noncomputable section
open Real
namespace Legendre.P2.Gram
open Euler

private theorem center_remainder : crem 8000 ≤ 0.0014 := by
  have hp : log 8192 = 13 * log 2 := by
    convert log_pow (2 : ℝ) 13 using 1
    norm_num
  have hl := log_le_log (by norm_num : (0 : ℝ) < 8000+1)
    (by norm_num : (8000 : ℝ)+1 ≤ 8192)
  rw [hp] at hl
  rw [show (8000 : ℝ)+1 = 8001 by norm_num] at hl
  unfold crem
  norm_num only [Nat.cast_ofNat]
  linarith only [hl, log_two_lt_d9]

private theorem moment_remainder : exp (mrem 8000) ≤ 5/4 := by
  have hr : root 8000 = 20 := calc
    root 8000 = root ((20:ℝ)^3) := by norm_num
    _ = _ := by
      rw [root, ← rpow_natCast, ← rpow_mul (by norm_num : 0 ≤ (20:ℝ))]
      norm_num
  have he := add_one_le_exp (-(1/5 : ℝ))
  rw [exp_neg] at he
  have hp := (le_inv_comm₀ (by norm_num : 0 < -(1/5 : ℝ) + 1) (exp_pos (1/5))).mp he
  simpa only [mrem, Nat.cast_ofNat, hr, show (4/20 : ℝ) = 1/5 by norm_num,
    show (-(1/5 : ℝ)+1)⁻¹ = 5/4 by norm_num] using hp

theorem euler_bounds (N : ℕ) (hN : 8000 ≤ N) :
    1.332 ≤ eulerCenter N ∧ eulerCenter N ≤ 1.334 ∧ eulerError N ≤ 12 := by
  change 1.332 ≤ eulerMascheroniConstant + primeSum N ∧
    eulerMascheroniConstant + primeSum N ≤ 1.334 ∧
    (3 / exp 1) * primeProd N ≤ 12
  obtain ⟨hγ₁,hγ₂⟩ := euler_gamma_bounds
  obtain ⟨hs₁,hs₂⟩ := center_prefix
  have h₁ := sum_mono hN
  have h₂ := center_tail (by norm_num : 1 ≤ 8000) hN
  refine ⟨by linarith, by linarith [center_remainder], ?_⟩
  have hprod := (moment_tail (le_refl 8000) hN).trans
    (mul_le_mul moment_prefix moment_remainder (exp_pos _).le (by norm_num))
  rw [div_mul_eq_mul_div, div_le_iff₀ (exp_pos _)]
  linarith only [hprod, exp_one_gt_d9]

end Legendre.P2.Gram
