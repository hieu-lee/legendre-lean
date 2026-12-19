-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Primes/ProductGamma.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Primes.FiniteLog

/-! F8 / P2. Enclose exp(γ) using a balanced integer sum for H_32768,
the two defining harmonic sequences and rational logarithm bounds. -/
namespace Legendre.P2.Primes

/-- Sum of the lower fixed-point approximations to q / j for
j = a + 1,...,a + 2^k. -/
def harmonicGrid (q a : ℕ) : ℕ → ℕ
  | 0 => q / (a+1)
  | k+1 => harmonicGrid q a k + harmonicGrid q (a+2^k) k

private theorem harmonicGrid_correct (q a k : ℕ) :
    (harmonicGrid q a k : ℝ) ≤ (q : ℝ) * ((harmonic (a+2^k) : ℝ) - (harmonic a : ℝ)) ∧
    (q : ℝ) * ((harmonic (a+2^k) : ℝ) - (harmonic a : ℝ)) ≤ harmonicGrid q a k + (2:ℝ)^k := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero, harmonicGrid, harmonic_succ, Rat.cast_add, Rat.cast_inv,
      Rat.cast_natCast, add_sub_cancel_left, ← div_eq_mul_inv]
    have hd : (0 : ℝ) < (a+1:ℕ) := by positivity
    constructor
    · apply (le_div_iff₀ hd).mpr
      exact_mod_cast Nat.div_mul_le_self q (a+1)
    · apply (div_le_iff₀ hd).mpr
      have hm := Nat.mod_lt q (by omega : 0 < a+1)
      have he := Nat.div_add_mod q (a+1)
      have hnat : q ≤ (q/(a+1) + 1)*(a+1) := by
        rw [add_mul, one_mul, Nat.mul_comm (q/(a+1))]
        omega
      exact_mod_cast hnat
  | succ k ih =>
    obtain ⟨hl₁,hu₁⟩ := ih a
    obtain ⟨hl₂,hu₂⟩ := ih (a+2^k)
    rw [show a + 2^(k+1) = (a+2^k)+2^k by rw [pow_succ]; omega]
    simp only [harmonicGrid, Nat.cast_add, pow_succ]
    constructor <;> linarith

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem harmonicGrid_32768 : harmonicGrid 4398046511104 0 15 = 48266091520849 := by
  decide

theorem exp_euler_bounds :
    (178104 / 100000 : ℝ) ≤ Real.exp Real.eulerMascheroniConstant ∧
    Real.exp Real.eulerMascheroniConstant ≤ 178110 / 100000 := by
  have grid := harmonicGrid_correct 4398046511104 0 15
  rw [harmonicGrid_32768] at grid
  norm_num only [Nat.reducePow, Nat.zero_add, harmonic_zero, Rat.cast_zero, sub_zero,
    Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one, Nat.reduceAdd, Nat.reduceMul, Nat.cast_add,
    Nat.reduceSub] at grid
  have gammaLo := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 32768
  have gammaHi := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 32768
  change (harmonic 32768 : ℝ) - Real.log (32768+1) < Real.eulerMascheroniConstant at gammaLo
  change Real.eulerMascheroniConstant < (harmonic 32768 : ℝ) - Real.log 32768 at gammaHi
  have hlog0 := (scaledLogBounds_correct 15 10 1 (by norm_num)).1
  have hlog1 := (scaledLogBounds_correct 15 10 (32769/32768) (by norm_num)).2
  have hlow := (logBaseBounds_correct (178104/100000) (by norm_num) 10).2
  have hhigh := (logBaseBounds_correct (178110/100000) (by norm_num) 10).1
  norm_num only [Rat.cast_one, mul_one, Nat.cast_ofNat, Rat.cast_div, Rat.cast_ofNat] at *
  have numericLo : (logBaseBounds (178104/100000) 10).2 +
      (scaledLogBounds 15 10 (32769/32768)).2 ≤ 48266091520849 / 4398046511104 := by decide +kernel
  have numericHi : (48266091520849 + 32768) / 4398046511104 ≤
      (logBaseBounds (178110/100000) 10).1 + (scaledLogBounds 15 10 1).1 := by decide +kernel
  have low' := Rat.cast_le (K := ℝ) |>.mpr numericLo
  have high' := Rat.cast_le (K := ℝ) |>.mpr numericHi
  push_cast at low' high'
  constructor
  · apply (Real.log_le_iff_le_exp (by norm_num)).mp
    linarith [grid.1]
  · apply (Real.le_log_iff_exp_le (by norm_num)).mp
    linarith [grid.2]

end Legendre.P2.Primes
