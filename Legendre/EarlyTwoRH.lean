import Legendre.EarlyTwo
import Legendre.Schoenfeld

/-!
# Squarefree P₂s in every square window from n = 2^1413

[`EarlyTwo`](EarlyTwo.lean) proves the counts under Schoenfeld's bound for ψ.
[`Schoenfeld`](Schoenfeld.lean) proves that bound from the pinned Lean proof
of the Riemann hypothesis, so the counts below hold unconditionally.
-/

namespace Legendre.Two
open Finset

/-- On every segment of length x ≥ n inside the strict square interval,
at least x/(2106 ⌊log₂ n⌋) labels are squarefree P₂s with least prime
factor greater than n^(2/9). -/
theorem early_segment_P2 {n a x : ℕ} (ht : 1413 ≤ Nat.log 2 n)
    (ha : n^2 ≤ a) (hb : a+x ≤ n^2+2*n) (hx : n ≤ x) :
    x ≤ 2106 * Nat.log 2 n * (shortGood n a x 2 9).card :=
  Early.segment_P2 ExplicitMertens.schoenfeld ht ha hb hx

/-- Full-window count with strict endpoints and the factor bound explicit. -/
theorem early_squarefree_P2 (n : ℕ) (hn : 1413 ≤ Nat.log 2 n) :
    n ≤ 1053 * Nat.log 2 n * ((Ioo (n^2) ((n+1)^2)).filter fun m =>
      Squarefree m ∧ m.primeFactorsList.length ≤ 2 ∧ n^2 < m.minFac^9).card :=
  Early.squarefree_P2 ExplicitMertens.schoenfeld n hn

end Legendre.Two
