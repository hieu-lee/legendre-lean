import Legendre.P2.Tree.AnchorWitnessData

namespace Legendre.P2.Tree.Anchor

def bandCeilDiv (u v : Nat) : Nat := (u + (v - 1)) / v

/-- An upper logarithm quote at scale 10^9, using six terms of the
atanh expansion on the dyadic interval with left endpoint 2^k. -/
def bandLogUpper (k b : Nat) : Nat :=
  let x := b - 2^k
  let y := b + 2^k
  let q := 10^9
  let term := fun j : Nat => bandCeilDiv (q * x^j) (j * y^j)
  k * 693147181 + 2 * (term 1 + term 3 + term 5 + term 7 + term 9 + term 11) +
    bandCeilDiv (2*q*x^13) (y^11 * (y^2 - x^2))

/-- Each witness list describes the odd integers of one cell. -/
def checkProductBand (k mask : Nat) : Nat → (Nat × Nat) → List (List Nat) → (Nat × Nat) × Bool
  | _, seed, [] => (seed, true)
  | a, seed, ws :: rows =>
    let b := a + 2 * ws.length
    let receipt := checkWitnesses a mask seed.1 seed.2 ws
    let next := checkProductBand k mask b receipt.1 rows
    (next.1, receipt.2 &&
      decide (bandLogUpper k b * seed.2 * 10^4 ≤ 11266 * 10^9 * 10^15) && next.2)

end Legendre.P2.Tree.Anchor

namespace Legendre.P2.Tree.Anchor

def productBandEnd (a : Nat) (rows : List (List Nat)) : Nat :=
  a + 2 * (rows.map List.length).sum

end Legendre.P2.Tree.Anchor
