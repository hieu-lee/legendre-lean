import Legendre.P2.Interval.Expr

namespace Legendre.P2.Smooth.Wheel

open _root_.Legendre.P2.Interval

/-- Directed thresholds for the raw wheel envelope, the layer envelope,
and the integer block count scan. The exponential is checked once. -/
structure Threshold where
  j : ℕ
  rawFloor : ℕ
  layerFloor : ℕ
  upper : ℕ

def Threshold.check (r : Threshold) : Bool :=
  decide (r.rawFloor*10000 ≤ r.layerFloor) &&
    Expr.checkCell 96 24 (fun _ => Box.point 0)
      (.exp (.lit ((r.j : ℚ)/64))) ((r.layerFloor : ℚ)/10^12) r.upper

theorem threshold_sound {r : Threshold} (h : r.check = true) :
    (r.rawFloor : ℝ)/10^8 ≤ (r.layerFloor : ℝ)/10^12 ∧
    (r.layerFloor : ℝ)/10^12 < Real.exp ((r.j : ℝ)/64) ∧
    Real.exp ((r.j : ℝ)/64) < r.upper := by
  simp only [Threshold.check, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, ?_⟩
  · have h' : (r.rawFloor : ℝ)*10000 ≤ r.layerFloor := by exact_mod_cast h.1
    apply (div_le_div_iff₀ (by norm_num) (by norm_num)).mpr
    linarith only [h']
  · simpa only [Expr.denote, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat, Rat.cast_pow]
      using Expr.checkCell_sound 96 24 (v := fun _ => 0)
        (fun _ => by simpa using Box.point_sound 0) _ _ _ h.2

end Legendre.P2.Smooth.Wheel
