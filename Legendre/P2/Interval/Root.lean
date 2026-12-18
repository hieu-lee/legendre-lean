-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Interval/Root.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Interval.Box
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # Square roots on a dyadic grid

Blueprint §2, C1. An integer square root isolates the real square root of
a positive rational to one grid cell. Nonpositive inputs use Lean's real
square root convention. -/

namespace Legendre.P2.Interval

def sqrtPoint (bits : ℕ) (q : ℚ) : Box :=
  if q ≤ 0 then Box.point 0 else
    let s := (2 : ℚ) ^ bits
    let k := Nat.sqrt ⌊q * s ^ 2⌋₊
    ⟨k / s, (k + 1) / s⟩

theorem sqrtPoint_sound (bits : ℕ) (q : ℚ) : Real.sqrt (q : ℝ) ∈ sqrtPoint bits q := by
  unfold sqrtPoint
  split_ifs with h
  · simpa [Real.sqrt_eq_zero_of_nonpos (Rat.cast_nonpos.mpr h)] using Box.point_sound 0
  let s := (2 : ℚ) ^ bits
  let m := ⌊q * s ^ 2⌋₊
  let k := Nat.sqrt m
  have hs : 0 < s := by dsimp [s]; positivity
  have hq := lt_of_not_ge h
  have ha : (k : ℚ) ^ 2 ≤ (m : ℚ) := by exact_mod_cast Nat.sqrt_le' m
  have hb : (m : ℚ) + 1 ≤ ((k : ℚ) + 1) ^ 2 := by
    exact_mod_cast Nat.lt_succ_sqrt' m
  have hl := ha.trans (Nat.floor_le (show 0 ≤ q * s ^ 2 by positivity))
  have hu := (Nat.lt_floor_add_one (q * s ^ 2)).le.trans hb
  change ((k / s : ℚ) : ℝ) ≤ _ ∧ _ ≤ (((k + 1) / s : ℚ) : ℝ)
  constructor
  · apply Real.le_sqrt_of_sq_le
    exact_mod_cast (show ((k : ℚ) / s) ^ 2 ≤ q by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hs)]; exact hl)
  · apply (Real.sqrt_le_left (by positivity)).mpr
    exact_mod_cast (show q ≤ (((k : ℚ) + 1) / s) ^ 2 by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hs)]; exact hu)

def sqrtBox (bits : ℕ) (I : Box) : Box :=
  ⟨(sqrtPoint bits I.lo).lo, (sqrtPoint bits I.hi).hi⟩

theorem sqrtBox_sound (bits : ℕ) {I : Box} {x : ℝ} (hx : x ∈ I) :
    Real.sqrt x ∈ sqrtBox bits I :=
  ⟨(sqrtPoint_sound bits I.lo).1.trans (Real.sqrt_le_sqrt hx.1),
   (Real.sqrt_le_sqrt hx.2).trans (sqrtPoint_sound bits I.hi).2⟩

end Legendre.P2.Interval
