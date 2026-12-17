import Legendre.Rough

/-!
# Weighted quotient counts

A single cofactor mask is applied simultaneously to a whole family
of quotients. The signed remainder is aggregated over the outer
labels before any absolute value is taken.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough

/-- Count with cofactor divisor d and prime mask S. -/
def B (n : ℕ) (P : Finset ℕ) (w : ℕ → ℚ) (d : ℕ) (S : Finset ℕ) : ℚ :=
  ∑ p ∈ P, w p * (sift S (n^2/(p*d)) ((n^2+2*n)/(p*d))).card

/-- Expected unrestricted mass. -/
def X (n : ℕ) (P : Finset ℕ) (w : ℕ → ℚ) : ℚ :=
  2 * n * ∑ p ∈ P, w p / p

end Legendre.LinearSieve
