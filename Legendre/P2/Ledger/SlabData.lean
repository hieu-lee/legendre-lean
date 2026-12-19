import Legendre.P2.Capacity.SieveData
import Mathlib.Data.Rat.Init

/-! # Rational slab certificates

The arithmetic part of a slab can be compiled without importing the real
analysis or the sieve proofs. The soundness theorem checks the price tables,
the logarithms, the prime sums and the geometry of the window separately.
-/

namespace Legendre.P2.Ledger
open Legendre.P2.Capacity

structure Mark where
  p : ℕ
  t : ℚ
  k : ℕ

def credit (ms : List Mark) (H : ℕ) (u w : ℚ) (v : Array SieveEntry) : ℚ :=
  (ms.map fun m => (m.t - (u - w)) * (H * (v[m.k]!).lo / sieveScale / m.p)).sum

inductive Method where
  | capacity (k : ℕ)
  | wheel30
  | wheel30030
  | square64

structure Cell where
  stop : ℕ
  method : Method
  t : ℚ
  mass : ℚ

def Cell.price (c : Cell) (H : ℕ) (v : Array SieveEntry) : ℚ :=
  match c.method with
  | .capacity k => H * (v[k]!).hi / (sieveScale : ℚ)
  | .wheel30 => (8 * (H : ℚ) + 56 * c.stop) / 30
  | .wheel30030 => (5760 * (H : ℚ) + 213060 * c.stop) / 30030
  | .square64 => H / (54506/10000 : ℚ) + (c.stop : ℚ)^2 * 3192136 /
      (H * (54506/10000 : ℚ)^2)

def Cell.cost (c : Cell) (u : ℚ) (H : ℕ) (v : Array SieveEntry) : ℚ :=
  (u - c.t) * c.price H v * c.mass

def rowCost (u : ℚ) (H : ℕ) (v : Array SieveEntry) (cs : List Cell) :=
  (cs.map fun c => c.cost u H v).sum

def squareCost (small : ℚ) (T H N : ℕ) : ℚ :=
  H * (small / 2 + 1 / 1023) + (5760 * (T : ℚ) + 207300) / 30030 +
    (((N+1)^2 / T^2 : ℕ) : ℚ)

def balance (u w small : ℚ) (H T N k : ℕ) (v V : Array SieveEntry) (ms : List Mark) (cs : List Cell) : ℚ :=
  w * (H * (V[k]!).lo / (sieveScale : ℚ)) + credit ms H u w V -
    rowCost u H v cs - w * squareCost small T H N

end Legendre.P2.Ledger
