import Legendre.P2.Greaves.Ledger

/-!
# Assembling the ledger over translates

Summed over S translates (a+s, b+s] of an interval inside a square window, the
ledger identity `Legendre.P2.Greaves.sum_hstar` splits the weight into the root
count, the marked counts, the outer charges and the bad-square penalties. Lower
bounds for the first two and upper bounds for the last two with a positive
balance give a P₂ in the window (`p2_of_ledger`).
-/

open Finset
namespace Legendre.P2.Ledger
open Legendre.P2.Greaves

/-- **A P₂ from the ledger.** If R ≤ W·(root counts), Mk ≤ Σ_p w(p)·(marked counts),
the outer charges are at most O, the penalties at most E, all summed over the S
translates, and R + Mk − O − E > 0, then the window holds a P₂. -/
theorem p2_of_ledger (P : Params) (h : P.Admissible) {n a b S : ℕ}
    (hlo : n ^ 2 ≤ a) (hhi : b + S ≤ (n + 1) ^ 2) (hend : ((b + S : ℕ) : ℝ) ≤ P.D ^ P.g)
    {R Mk O E : ℝ}
    (hR : R ≤ P.W * ∑ s ∈ range S,
      ((Legendre.Rough.sift (primesBelow P.Z) (a + s) (b + s)).card : ℝ))
    (hM : Mk ≤ ∑ p ∈ primesIn P.z P.Z, P.w p * ∑ s ∈ range S,
      ((Legendre.Rough.sift (primesBelow P.Z) ((a + s) / p) ((b + s) / p)).card : ℝ))
    (hO : ∑ q ∈ primesIn P.Z P.y, ∑ s ∈ range S,
      ∑ r ∈ Ioc ((a + s) / q) ((b + s) / q), P.charge r q ≤ O)
    (hE : ∑ s ∈ range S, ∑ m ∈ Ioc (a + s) (b + s), P.penalty m ≤ E)
    (hpos : 0 < R + Mk - O - E) :
    ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ ArithmeticFunction.cardFactors m ≤ 2 := by
  refine exists_of_shifts P h hlo hhi hend ?_
  simp only [sum_hstar, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  rw [sum_comm (s := range S) (t := primesIn P.z P.Z), sum_comm (s := range S) (t := primesIn P.Z P.y)]
  simp only [← mul_sum]
  linarith

end Legendre.P2.Ledger
