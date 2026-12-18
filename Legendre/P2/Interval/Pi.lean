-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Interval/Pi.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Interval.Root
import Legendre.P2.Interval.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Rational enclosures of π

Blueprint §2, C1. Iterate the nested square roots for an inscribed regular
polygon. Mathlib's upper error is 4⁻ⁿ. Extra working bits resolve the
subtraction from 2 before the final square root. -/

namespace Legendre.P2.Interval

private def radicals (bits : ℕ) : ℕ → Box
  | 0 => Box.point 0
  | n + 1 => sqrtBox bits ((Box.point 2).add (radicals bits n))

private theorem radicals_sound (bits n : ℕ) : Real.sqrtTwoAddSeries 0 n ∈ radicals bits n := by
  induction n with
  | zero => simpa [radicals] using Box.point_sound 0
  | succ n ih =>
    simpa only [Real.sqrtTwoAddSeries, radicals, Rat.cast_ofNat] using
      sqrtBox_sound bits (Box.add_sound (Box.point_sound 2) ih)

/-- With depth `n` the analytic remainder is at most `1 / 4^n`.
Working precision also increases with depth. -/
def piBox (n : ℕ) : Box :=
  let bits := 4 * n + 12
  let r := sqrtBox bits ((Box.point 2).sub (radicals bits n))
  let b := (Box.point ((2 : ℚ) ^ (n + 1))).mul r
  ⟨b.lo, b.hi + 1 / (4 : ℚ) ^ n⟩

theorem piBox_sound (n : ℕ) : Real.pi ∈ piBox n := by
  let bits := 4 * n + 12
  have hr := sqrtBox_sound bits (Box.sub_sound (Box.point_sound 2) (radicals_sound bits n))
  have hb := Box.mul_sound (Box.point_sound ((2 : ℚ) ^ (n + 1))) hr
  simp only [Rat.cast_pow, Rat.cast_ofNat] at hb
  refine ⟨hb.1.trans (Real.pi_gt_sqrtTwoAddSeries n).le, (Real.pi_lt_sqrtTwoAddSeries n).le.trans ?_⟩
  unfold piBox
  push_cast
  exact add_le_add hb.2 le_rfl

end Legendre.P2.Interval
