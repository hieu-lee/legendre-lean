-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G13/EulerGamma.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Primes.ProductGamma

/-! S1 SINGLETON (1). Take logarithms of F8's certified enclosure for
exp(γ), using the finite rational logarithm checker at both endpoints. -/
namespace Legendre.P2.Gram
open Real Legendre.P2.Primes

theorem euler_gamma_bounds :
    (0.57709 : ℝ) ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ 0.57734 := by
  have lo := (logBaseBounds_correct (178104/100000) (by norm_num) 8).1
  have hi := (logBaseBounds_correct (178110/100000) (by norm_num) 8).2
  have c₁ : (57709/100000 : ℚ) ≤ (logBaseBounds (178104/100000) 8).1 := by decide +kernel
  have c₂ : (logBaseBounds (178110/100000) 8).2 ≤ (57734/100000 : ℚ) := by decide +kernel
  have lo' := (Rat.cast_le (K := ℝ)).2 c₁
  have hi' := (Rat.cast_le (K := ℝ)).2 c₂
  push_cast at lo hi lo' hi'
  have ⟨hl, hu⟩ := exp_euler_bounds
  rw [← log_le_log_iff (by norm_num) (exp_pos _), log_exp] at hl
  rw [← log_le_log_iff (exp_pos _) (by norm_num), log_exp] at hu
  exact ⟨by linarith, by linarith⟩

end Legendre.P2.Gram
