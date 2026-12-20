import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Ring.Abs

namespace Legendre.P2.Smooth

abbrev scale : Nat := 10^12

def scaled (v : Nat) : ℚ := (v : ℚ) / scale

def tau : ℚ := 259/500
def a : ℚ := 3/20
def b : ℚ := 6/25
def delta : ℚ := 11/50
def degree : ℚ := (1 + 1/(10:ℚ)^8) / tau
def top : ℚ := (2 * degree - 1) / 3

structure Cell where
  lo : ℚ
  hi : ℚ
  height : Nat
  error : Nat
  fee : Nat

def logUpper (lo hi : ℚ) : ℚ := (hi * hi - lo * lo) / (2 * lo * hi)

def Cell.check (lo : ℚ) (prev : Nat) (c : Cell) : Bool :=
  decide (lo = c.lo ∧ 0 < lo ∧ lo < c.hi ∧
    |scaled c.height - scaled prev| * scaled c.error +
      scaled c.height * logUpper lo c.hi ≤ scaled c.fee)

structure Slice where
  lo : ℚ
  hi : ℚ
  prev : Nat
  last : Nat
  bill : Nat
  cells : List Cell

def scan (hi : ℚ) (last : Nat) : ℚ → Nat → Nat → List Cell → Bool
  | lo, prev, budget, [] => decide (lo = hi ∧ prev = last ∧ budget = 0)
  | lo, prev, budget, c :: cs =>
      c.check lo prev && decide (c.fee ≤ budget) &&
        scan hi last c.hi c.height (budget - c.fee) cs

def Slice.check (s : Slice) : Bool :=
  scan s.hi s.last s.lo s.prev s.bill s.cells

def splice (hi : ℚ) (last : Nat) : ℚ → Nat → List Slice → Bool
  | lo, prev, [] => decide (lo = hi ∧ prev = last)
  | lo, prev, s :: ss =>
      decide (lo = s.lo ∧ prev = s.prev) && splice hi last s.hi s.last ss

end Legendre.P2.Smooth
