-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Interval/Power.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Interval.Basic
import Legendre.P2.Interval.Log
import Legendre.P2.Interval.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Powers with a positive base

Blueprint §2, C1. Enclose an interval exponent through exp(y log x).
A singleton exponent gives rational powers. -/

namespace Legendre.P2.Interval

def rpowBox (terms : ℕ) (I E : Box) : Option Box := do
  let L ← logBox terms I
  return expBox terms (Box.round (4 * terms + 16) (L.mul E))

theorem rpowBox_sound {terms : ℕ} {I E J : Box} {x y : ℝ} (hx : x ∈ I) (hy : y ∈ E)
    (h : rpowBox terms I E = some J) : x ^ y ∈ J := by
  cases hl : logBox terms I with
  | none => simp [rpowBox, hl] at h
  | some L =>
    simp [rpowBox, hl] at h
    subst J
    have hp : 0 < x := (Rat.cast_pos.mpr (logBox_pos hl)).trans_le hx.1
    rw [Real.rpow_def_of_pos hp]
    exact expBox_sound terms (Box.round_sound _ (Box.mul_sound (logBox_sound hx hl) hy))

end Legendre.P2.Interval
