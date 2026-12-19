-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Primes/FiniteLog.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Gram.Inputs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Rational log enclosure for finite bridge endpoints in L0b §3. The
certificate carries a reduced argument y in [1,2], with x = 2^k*y. -/
namespace Legendre.P2.Primes

def logPoly (t : ℚ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, t ^ (2*i+1) / (2*(i : ℚ)+1)

def logBaseBounds (y : ℚ) (n : ℕ) : ℚ × ℚ :=
  let t := (y-1)/(y+1)
  let a := 2 * logPoly t n
  (a, a + 2 * t^(2*n+1)/(1-t^2))

theorem logBaseBounds_correct (y : ℚ) (hy : 1 ≤ y) (n : ℕ) :
    ((logBaseBounds y n).1 : ℝ) ≤ Real.log (y : ℝ) ∧
    Real.log (y : ℝ) ≤ ((logBaseBounds y n).2 : ℝ) := by
  let z : ℝ := ((y : ℝ)-1)/((y : ℝ)+1)
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hz : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz' : z < 1 := (div_lt_one (by linarith : (0:ℝ) < y+1)).2 (by linarith)
  have hr : (1+z)/(1-z) = (y : ℝ) := by
    apply (div_eq_iff (by linarith : 1-z ≠ 0)).2
    dsimp [z]
    field_simp
    ring
  have hlo := Real.sum_range_le_log_div hz hz' n
  have hhi := Real.log_div_le_sum_range_add hz hz' n
  rw [hr] at hlo hhi
  dsimp [logBaseBounds, logPoly]
  push_cast
  change 2 * _ ≤ Real.log (y:ℝ) ∧ Real.log (y:ℝ) ≤ 2 * _ + 2 * z^(2*n+1)/(1-z^2)
  dsimp [z] at *
  constructor
  · linarith
  · rw [mul_div_assoc]
    linarith

def scaledLogBounds (k n : ℕ) (y : ℚ) : ℚ × ℚ :=
  let l := logBaseBounds 2 n
  let r := logBaseBounds y n
  (k*l.1+r.1, k*l.2+r.2)

theorem scaledLogBounds_correct (k n : ℕ) (y : ℚ) (hy : 1 ≤ y) :
    ((scaledLogBounds k n y).1 : ℝ) ≤ Real.log (2^k * (y:ℝ)) ∧
    Real.log (2^k * (y:ℝ)) ≤ ((scaledLogBounds k n y).2 : ℝ) := by
  have hy' : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have h2 := logBaseBounds_correct 2 (by norm_num) n
  have hr := logBaseBounds_correct y hy n
  rw [Real.log_mul (by positivity) (by linarith), Real.log_pow]
  dsimp only [scaledLogBounds]
  push_cast
  norm_num at h2
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left h2.1 (by positivity)) hr.1,
    add_le_add (mul_le_mul_of_nonneg_left h2.2 (by positivity)) hr.2⟩

end Legendre.P2.Primes
