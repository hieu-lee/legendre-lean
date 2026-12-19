import Legendre.P2.Tree.Interpolation
import Mathlib.Data.Rat.Floor

namespace Legendre.P2.Tree

/-- Exact profile evaluation for rational ledger inputs. -/
def rationalProfile (row : Array (ℕ × ℕ)) (first last : ℕ) (s : ℚ) : ℚ :=
  let a : ℕ → ℚ := fun i => entry row i / (scale : ℚ)
  if 8 ≤ s then a last / (2 : ℚ)^⌊s - 8⌋₊
  else
    let x := max 0 (64 * s - first)
    let i := ⌊x⌋₊
    let t := x - i
    (1 - t) * a i + t * a (i + 1)

private theorem floor_cast_rat (q : ℚ) : ⌊(q : ℝ)⌋₊ = ⌊q⌋₊ := by
  simp only [← Int.floor_toNat, Rat.floor_cast]

theorem rationalProfile_cast (row : Array (ℕ × ℕ)) (first last : ℕ) (s : ℚ) :
    (rationalProfile row first last s : ℝ) = gridProfile row first last s := by
  by_cases h : 8 ≤ s
  · have hr : (8 : ℝ) ≤ s := by exact_mod_cast h
    have hx : ((s - 8 : ℚ) : ℝ) = (s : ℝ) - 8 := by simp
    have hf : ⌊(s : ℝ) - 8⌋₊ = ⌊s - 8⌋₊ := by rw [← hx, floor_cast_rat]
    simp [rationalProfile, gridProfile, h, hr, height, hf]
  · have hr : ¬ (8 : ℝ) ≤ s := by exact_mod_cast h
    let x : ℚ := max 0 (64 * s - first)
    have hx : (x : ℝ) = max 0 (64 * (s : ℝ) - first) := by simp [x, Rat.cast_max]
    simp only [rationalProfile, gridProfile, ite_eq_right h, ite_eq_right hr]
    rw [← hx]
    rw [floor_cast_rat]
    change (↑((1 - (x - (⌊x⌋₊ : ℕ))) * (entry row ⌊x⌋₊ / (scale : ℚ)) +
        (x - (⌊x⌋₊ : ℕ)) * (entry row (⌊x⌋₊ + 1) / (scale : ℚ))) : ℝ) = _
    simp [chord, height]

end Legendre.P2.Tree
