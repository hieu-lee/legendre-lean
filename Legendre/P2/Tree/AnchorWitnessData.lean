/-!
# Odd-prime block witnesses

Each odd integer carries either a proper divisor or a zero marker. The
zero markers are multiplied within one short block, so one gcd verifies
all their small-prime exclusions. The product bounds round in opposite
directions at every zero marker.
-/

namespace Legendre.P2.Tree.Anchor

structure WitnessScan where
  primeProduct : Nat
  lower : Nat
  upper : Nat
  divisorsValid : Bool

def scanWitnesses (p : Nat) : List Nat → WitnessScan → WitnessScan
  | [], v => v
  | w :: ws, v =>
    let next :=
      if w = 0 then
        { v with primeProduct := v.primeProduct * p
                 lower := v.lower * (p - 1) / p
                 upper := (v.upper * (p - 1) + (p - 1)) / p }
      else
        { v with divisorsValid :=
            v.divisorsValid && decide (1 < w ∧ w < p) && (p % w == 0) }
    scanWitnesses (p + 2) ws next

def checkWitnesses (a mask lo hi : Nat) (ws : List Nat) : (Nat × Nat) × Bool :=
  let result := scanWitnesses (a + 1) ws ⟨1, lo, hi, true⟩
  ((result.lower, result.upper), result.divisorsValid && (result.primeProduct.gcd mask == 1))

end Legendre.P2.Tree.Anchor
