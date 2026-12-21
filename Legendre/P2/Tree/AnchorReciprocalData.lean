import Legendre.P2.Tree.AnchorBandData

/-!
# Numeric layer of the centered reciprocal receipts

Fixed scales, directed logarithm bounds and the per-cell error check.
-/

namespace Legendre.P2.Tree.Anchor

def reciprocalScale : Nat := 2^50
def reciprocalLogScale : Nat := 10^9

/-- A reduced rational argument N/D and a dyadic exponent k give directed
integer-scaled log bounds for 2^k * N/D. -/
def reciprocalLogBounds (k N D : Nat) : Nat × Nat :=
  let x := N - D
  let y := N + D
  let q := reciprocalLogScale
  let lo := fun j : Nat => q * x^j / (j * y^j)
  let hi := fun j : Nat => bandCeilDiv (q * x^j) (j * y^j)
  (k * 693147180 + 2 * (lo 1 + lo 3 + lo 5 + lo 7 + lo 9 + lo 11),
   k * 693147181 + 2 * (hi 1 + hi 3 + hi 5 + hi 7 + hi 9 + hi 11) +
      bandCeilDiv (2*q*x^13) (y^11 * (y^2 - x^2)))

def reciprocalCellCheck (k j a c f g cap : Nat) : Bool :=
  let q := reciprocalLogScale
  let Q := reciprocalScale
  let b := c + 1
  let left := reciprocalLogBounds k a (2^k)
  let right := reciprocalLogBounds k b (2^k)
  let base := 2^j * q
  let lo := (reciprocalLogBounds j left.1 base).1
  let hi := (reciprocalLogBounds j right.2 base).2
  let u := right.2
  let negError := (hi + 261513600) * Q - f * q
  let posError := (g+c+1) * q - (lo + 261471800) * Q
  decide (base ≤ left.1) && decide (base ≤ right.2) &&
    decide (100 * negError * u^3 ≤ cap * Q * q^4) &&
    decide (100 * posError * u^3 ≤ cap * Q * q^4)

end Legendre.P2.Tree.Anchor
