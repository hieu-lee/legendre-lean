import Mathlib.Data.Nat.Prime.Basic

/-! # Legendre's conjecture

The propositions defined here are statements, not assumed facts.
-/

namespace Legendre

/-- A prime lies strictly between the squares of `n` and `n + 1`. -/
def HoldsAt (n : ℕ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

/-- Legendre's conjecture on primes between consecutive positive squares. -/
def Conjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → HoldsAt n

end Legendre
