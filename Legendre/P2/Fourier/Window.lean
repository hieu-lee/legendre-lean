import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! `residueError` is a local copy of `Legendre.P2.Smooth.Window.residueError`,
which keeps the Fourier tree off the Smooth window theory's imports. The window
lengths use design A's `δ = 0.27` (`Fourier.delta`), not Smooth's `δ = 11/50`. -/

namespace Legendre.P2.Fourier

open MeasureTheory
noncomputable section

/-- Difference between averaged counts and the uniform length prediction for one progression.
The floor convention counts the right endpoint and omits the left endpoint. -/
def residueError (X A B m r : ℝ) : ℝ :=
  (∫ x in X..X+B, Int.fract ((x-r)/m) - Int.fract ((x+A-r)/m)) / B

def shortLength (n : ℕ) : ℝ := (1 - 0.27) * (2 * (n : ℝ))
def shiftLength (n : ℕ) : ℝ := 0.27 * (2 * (n : ℝ))

end
end Legendre.P2.Fourier
