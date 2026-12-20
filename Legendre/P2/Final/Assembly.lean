import Legendre.P2.Final.Ranges
import Legendre.Million
import Legendre.P2.Ledger.SlabsExtended
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Legendre.P2.Final

private theorem log_square_gt_55 {n : ℕ} (hn : 877199251318 < n) :
    55 < Real.log ((n : ℝ)^2) := by
  have hnNat : 877199251319 ≤ n := Nat.succ_le_of_lt hn
  have hn' : (877199251319 : ℝ) ≤ n := by exact_mod_cast hnNat
  have he : Real.exp 1 ≤ 2.71828182845905 :=
    (sub_le_iff_le_add.mp (abs_le.mp Real.exp_one_near_20).2).trans (by norm_num)
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) hn'
  apply (Real.lt_log_iff_exp_lt (pow_pos hn0 2)).mpr
  calc
    Real.exp 55 = Real.exp 1 ^ (55 : ℕ) := by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 55
    _ ≤ (2.71828182845905 : ℝ)^55 := pow_le_pow_left₀ (Real.exp_pos _).le he _
    _ < (877199251319 : ℝ)^2 := by norm_num
    _ ≤ (n : ℝ)^2 := pow_le_pow_left₀ (by positivity) hn' _

/-- The finite certificates, seven logarithmic ranges and the final ray cover
every positive square window. -/
theorem p2_of_ranges
    (hS : ExplicitMertens.SchoenfeldPsi) (hI : Primes.IntegratedPsiBound)
    (h55 : P2Range 55 70) (h70 : P2Range 70 95) (h95 : P2Range 95 135)
    (h135 : P2Range 135 204) (h204 : P2Range 204 287) (h287 : P2Range 287 345)
    (h345 : P2Range 345 395) (h395 : P2Ray 395) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ ArithmeticFunction.cardFactors m ≤ 2 := by
  intro n hn
  by_cases hsmall : n ≤ 1048576
  · obtain ⟨p, hp, hlo, hhi⟩ := holdsAt_up_to_1048576 n hn hsmall
    refine ⟨p, hlo, hhi, ?_⟩
    norm_num [ArithmeticFunction.cardFactors_apply_prime hp]
  by_cases hslabs : n ≤ 877199251318
  · have hlo : 2^20 ≤ n := calc
      2^20 = 1048576 := by decide
      _ ≤ n := (lt_of_not_ge hsmall).le
    exact Ledger.p2_slabs_extended hS hI hlo hslabs
  by_cases hlog : Real.log ((n : ℝ)^2) ≤ 395
  · have hmiddle : P2Range 55 395 :=
      (((((h55.join h70).join h95).join h135).join h204).join h287).join h345
    exact hmiddle n hn (log_square_gt_55 (lt_of_not_ge hslabs)).le hlog
  · exact h395 n hn (le_of_lt (lt_of_not_ge hlog))

end Legendre.P2.Final
