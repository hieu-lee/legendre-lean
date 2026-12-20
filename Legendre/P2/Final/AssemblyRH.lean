import Legendre.P2.Final.Assembly
import Legendre.Schoenfeld
import Legendre.P2.Primes.IntegratedPsi

namespace Legendre.P2.Final

/-- Assemble the range proofs using the project's proved Chebyshev bounds. -/
theorem p2_of_ranges_rh
    (h55 : P2Range 55 70) (h70 : P2Range 70 95) (h95 : P2Range 95 135)
    (h135 : P2Range 135 204) (h204 : P2Range 204 287) (h287 : P2Range 287 345)
    (h345 : P2Range 345 395) (h395 : P2Ray 395) :
    ∀ n : ℕ, 1 ≤ n →
      ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ ArithmeticFunction.cardFactors m ≤ 2 :=
  p2_of_ranges ExplicitMertens.schoenfeld Primes.integratedPsiBound
    h55 h70 h95 h135 h204 h287 h345 h395

end Legendre.P2.Final
