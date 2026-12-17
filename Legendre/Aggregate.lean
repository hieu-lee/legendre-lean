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
def B (a x : ℕ) (P : Finset ℕ) (w : ℕ → ℚ) (d : ℕ) (S : Finset ℕ) : ℚ :=
  ∑ p ∈ P, w p * (sift S (a/(p*d)) ((a+x)/(p*d))).card

/-- Expected unrestricted mass. -/
def X (x : ℕ) (P : Finset ℕ) (w : ℕ → ℚ) : ℚ :=
  x * ∑ p ∈ P, w p / p

/-- A subinterval of a square window, with a binary width debit `r`.
The inequality `deep` reserves the extra frequency margin needed to
work at that width while keeping the same cofactor weights. -/
structure Segment (k n a x r : ℕ) : Prop where
  pos : 0 < n
  left : n^2 ≤ a
  right : a+x ≤ n^2+2*n
  width : n ≤ x*2^r
  deep : 20000*k+3*r ≤ 2*Nat.log 2 n
  top : Nat.log 2 n ≤ 11000*k

namespace Segment

theorem low {k n a x r : ℕ} (seg : Segment k n a x r) : 2^(10000*k+r) ≤ n :=
  Nat.pow_le_of_le_log seg.pos.ne' (by have := seg.deep; omega)

theorem wide {k n a x r : ℕ} (seg : Segment k n a x r) : 2^(10000*k) ≤ x := by
  refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2^r)
  rw [← pow_add]
  exact seg.low.trans seg.width

end Segment

end Legendre.LinearSieve
