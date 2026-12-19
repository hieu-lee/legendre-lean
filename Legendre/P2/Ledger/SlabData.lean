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

inductive SquareRadius where
  | r64 | r96 | r128 | r192 | r256 | r384

def SquareRadius.data : SquareRadius → ℕ × ℚ × ℕ
  | .r64 => (64, 54506/10000, 3192136)
  | .r96 => (96, 59001/10000, 18562408)
  | .r128 => (128, 61720/10000, 53535741)
  | .r192 => (192, 65839/10000, 278182664)
  | .r256 => (256, 68786/10000, 900067988)
  | .r384 => (384, 72672/10000, 4302986486)

inductive Method where
  | capacity (k : ℕ)
  | wheel6
  | wheel30
  | wheel210
  | wheel2310
  | wheel30030
  | wheel510510
  | square (r : SquareRadius)

def Method.square64 : Method := .square .r64

structure Cell where
  stop : ℕ
  method : Method
  t : ℚ
  mass : ℚ

def Cell.price (c : Cell) (H : ℕ) (v : Array SieveEntry) : ℚ :=
  match c.method with
  | .capacity k => H * (v[k]!).hi / (sieveScale : ℚ)
  | .wheel6 => (2 * (H : ℚ) + 8 * c.stop) / 6
  | .wheel30 => (8 * (H : ℚ) + 56 * c.stop) / 30
  | .wheel210 => (48 * (H : ℚ) + 636 * c.stop) / 210
  | .wheel2310 => (480 * (H : ℚ) + 11640 * c.stop) / 2310
  | .wheel30030 => (5760 * (H : ℚ) + 213060 * c.stop) / 30030
  | .wheel510510 => (92160 * (H : ℚ) + 5553120 * c.stop) / 510510
  | .square r => H / r.data.2.1 + (c.stop : ℚ)^2 * r.data.2.2 /
      (H * r.data.2.1^2)

def Cell.height (c : Cell) (u : ℚ) (H : ℕ) (v : Array SieveEntry) : ℚ :=
  (u - c.t) * c.price H v

def Cell.cost (c : Cell) (u : ℚ) (H : ℕ) (v : Array SieveEntry) : ℚ :=
  c.height u H v * c.mass

def rowCost (u : ℚ) (H : ℕ) (v : Array SieveEntry) (cs : List Cell) :=
  (cs.map fun c => c.cost u H v).sum

/-- Above the prime table, write each cell mass as a difference of suffix
masses. Charge the resulting height changes at the shared endpoints. -/
def centeredCost (u : ℚ) (H : ℕ) (v : Array SieveEntry) (a : ℕ) (cs : List Cell)
    (prev : ℚ := 0) : ℚ :=
  match cs with
  | [] => 0
  | c :: cs =>
    let k := c.height u H v
    if 65536 ≤ a then (k - prev) * c.mass + centeredCost u H v c.stop cs k
    else c.cost u H v + centeredCost u H v c.stop cs 0

def squareCost (small : ℚ) (T H N : ℕ) : ℚ :=
  H * (small / 2 + 1 / 7250) + (5760 * (T : ℚ) + 207300) / 30030 +
    (((N+1)^2 / T^2 : ℕ) : ℚ)

def balance (u w small : ℚ) (H T N k : ℕ) (v V : Array SieveEntry) (ms : List Mark)
    (cs : List Cell) (centeredStart : Option ℕ := none) : ℚ :=
  w * (H * (V[k]!).lo / (sieveScale : ℚ)) + credit ms H u w V -
    (match centeredStart with
    | none => rowCost u H v cs
    | some a => centeredCost u H v a cs) - w * squareCost small T H N

end Legendre.P2.Ledger
