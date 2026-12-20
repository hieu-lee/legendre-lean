import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc

namespace Legendre.P2.Final

/-- Every positive square window with log of its lower endpoint in `[lo, hi]`
contains an integer with at most two prime factors counted with multiplicity. -/
def P2Range (lo hi : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → lo ≤ Real.log ((n : ℝ)^2) → Real.log ((n : ℝ)^2) ≤ hi →
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ ArithmeticFunction.cardFactors m ≤ 2

/-- The same square-window conclusion on the closed logarithmic ray from `lo`. -/
def P2Ray (lo : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → lo ≤ Real.log ((n : ℝ)^2) →
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ ArithmeticFunction.cardFactors m ≤ 2

theorem P2Range.join {lo mid hi : ℝ} (left : P2Range lo mid) (right : P2Range mid hi) :
    P2Range lo hi := by
  intro n hn hlo hhi
  by_cases h : Real.log ((n : ℝ)^2) ≤ mid
  · exact left n hn hlo h
  · exact right n hn (le_of_lt (lt_of_not_ge h)) hhi

end Legendre.P2.Final
