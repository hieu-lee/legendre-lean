import Init

/-! Executable receipts for the [55,70] ray. All moving cuts use the same
denominator. The numerical witnesses come from rays2, whose outer pricer
adapts legendre-almost-primes (Apache-2.0), commit
712e9027e019827c8dfe6b7d5d3948885681399d. See the third-party attribution. -/

namespace Legendre.P2.Smooth.Ray55

abbrev unitScale : Nat := 10^12

structure Header where
  den : Nat
  start : Nat
  finish : Nat
  stride : Nat
  count : Nat
  deriving DecidableEq

def geometry (H : Header) : Bool :=
  decide (0 < H.den ∧ 0 < H.start ∧ 0 < H.stride ∧
    H.start + H.count*H.stride = H.finish ∧
    200*H.start = 47*H.den ∧
    77700000000*H.finish = 74100001000*H.den)

def edge (H : Header) (i : Nat) : Nat := H.start + i*H.stride

structure Heights where
  main : Nat
  diagonal : Nat
  cross : Nat
  signed : Nat
  mixed : Nat
  wheel : Nat
  deriving DecidableEq

def Heights.zero : Heights := ⟨0,0,0,0,0,0⟩
def Heights.base (h : Heights) : Nat := h.main+h.diagonal+h.cross+h.wheel
def Heights.damped (h : Heights) : Nat := h.signed+h.mixed

def distance (a b : Nat) : Nat := (a-b)+(b-a)

def Heights.jump (p h : Heights) : Nat :=
  distance p.main h.main + distance p.diagonal h.diagonal +
    distance p.cross h.cross + distance p.wheel h.wheel

inductive Method where
  | wheel (lo hi : Nat)
  | tilt (share : Nat)
  | ordinary
  deriving DecidableEq

structure Correction where
  bin : Nat
  amplitude : Nat
  gram : Nat
  ratio : Nat
  moment : Nat
  deriving DecidableEq

structure Price where
  gram : Nat
  smallGram : Nat
  phase : Nat
  moment : Nat
  auxiliary : Nat
  deriving DecidableEq

structure Row where
  method : Method
  atoms : Price
  heights : Heights
  loss : Nat
  debit : Nat
  corrections : List Correction
  deriving DecidableEq

def ceilDiv (n d : Nat) : Nat := (n+d-1)/d
def mulUp (x y : Nat) : Nat := ceilDiv (x*y) unitScale
def divUp (x y : Nat) : Nat := ceilDiv (x*unitScale) y

/-- Upper bound for max(exp(4j)/l,exp(4jh/l)/h)/(16δ(1−δ)).
This common atom is checked against a closed expression outside the stream. -/
def phaseFactor : Nat := 17942399689

def checkCorrection (lower : Nat) (left : Correction) : Bool :=
  decide (lower ≤ left.bin ∧ left.bin < 95 ∧ 0 < left.amplitude ∧ 0 < left.gram ∧
    left.amplitude*unitScale ≤ left.ratio*left.gram)

def checkCorrections : Nat → List Correction → Bool
  | _, [] => true
  | lower, c :: cs => checkCorrection lower c && checkCorrections (c.bin+1) cs

/-- Rational price assembly. Gram, periodic cap, absolute moment and auxiliary
norm are directed atoms. The repair and wheel shape guards are independent
of the Abel budget. -/
def checkPrice (r : Row) : Bool :=
  let p := r.atoms
  let h := r.heights
  match r.method with
  | .wheel lo hi =>
      decide (0 < lo ∧ lo < hi ∧ r.corrections = [] ∧
        h.main = 0 ∧ h.diagonal = 0 ∧ h.cross = 0 ∧ h.signed = 0 ∧ h.mixed = 0 ∧
        h.wheel = p.gram)
  | .ordinary =>
      let inv := divUp unitScale p.gram
      let pm := mulUp p.moment inv
      let signed := mulUp (mulUp phaseFactor p.phase) (mulUp inv inv)
      let mixed := mulUp phaseFactor (mulUp p.auxiliary (2*pm+p.auxiliary))
      decide (0 < p.gram ∧ inv ≤ h.main ∧ signed ≤ h.signed ∧ mixed ≤ h.mixed ∧ h.wheel = 0) &&
        checkCorrections 0 r.corrections
  | .tilt k =>
      let base := ceilDiv ((256^2-k^2)*divUp unitScale p.gram) (256^2)
      let small := if k = 0 then 0 else ceilDiv (k^2*divUp unitScale p.smallGram) (256^2)
      let inv := ceilDiv ((256-k)*divUp unitScale p.gram) 256
      let pm := mulUp p.moment inv
      let signed := mulUp (mulUp phaseFactor p.phase) (mulUp inv inv)
      let mixed := mulUp phaseFactor (mulUp p.auxiliary (2*pm+p.auxiliary))
      decide (k ≤ 191 ∧ 0 < p.gram ∧ (k ≠ 0 → 0 < p.smallGram) ∧
        base+small ≤ h.main ∧ signed ≤ h.signed ∧ mixed ≤ h.mixed ∧
        h.diagonal = 0 ∧ h.cross = 0 ∧ h.wheel = 0 ∧ r.corrections = [])

/-- Numerator and denominator of the upper mean of exp(-2l(v−x)).
The polynomial 1−z/2+z²/6 is evaluated by exact integer products. -/
def flat (H : Header) : Nat × Nat :=
  let n := 2 * 14245 * H.stride
  let d := 500 * H.den
  (6*d*d - 3*n*d + n*n, 6*d*d)

/-- Cubic endpoint tiers are checked here. The six smallest cuts use a
finite anchored table, whose physical interpretation is an anchor input. -/
def checkLoss (H : Header) (t loss : Nat) : Bool :=
  let u := 14245*t
  let v := 500*H.den
  if u < 7*v then decide (0 < loss)
  else
    let a := if 23*v ≤ u then 21 else if 11*v ≤ u then 100 else 250
    decide (2*a*v^3*(H.finish-t)*unitScale ≤ loss*100*u^3*H.den)

/-- A single upper row pays four continuous Abel heights and two fresh
damped discrepancies, at a common exact grid. -/
def checkAbel (H : Header) (i : Nat) (prev : Heights) (r : Row) : Bool :=
  let t := edge H i
  let v := t+H.stride
  let z := 2*t*v
  let d := z*H.den
  let a := H.finish*(v*v-t*t)
  let m := (v-t)*z
  let x := r.heights.base
  let y := r.heights.damped
  let j := prev.jump r.heights
  let f := flat H
  decide (0 < t ∧ v ≤ H.finish ∧ m ≤ a ∧
    3*(2*14245*H.stride)*(500*H.den) ≤ 6*(500*H.den)^2 ∧
    (a-m)*(x*f.2+y*f.1)*unitScale + r.loss*(j+y)*d*f.2 ≤ r.debit*d*f.2*unitScale) &&
    checkLoss H t r.loss

structure Port where
  index : Nat
  heights : Heights
  deriving DecidableEq

structure Chunk where
  enter : Port
  exit : Port
  debit : Nat
  rows : List Row

def scan (H : Header) (exit : Port) : Port → Nat → List Row → Bool
  | p, budget, [] => decide (p = exit ∧ budget = 0)
  | p, budget, row :: rows =>
      checkPrice row && checkAbel H p.index p.heights row && decide (row.debit ≤ budget) &&
      scan H exit ⟨p.index+1,row.heights⟩ (budget-row.debit) rows

def Chunk.check (H : Header) (c : Chunk) : Bool :=
  scan H c.exit c.enter c.debit c.rows

def splice (exit : Port) : Port → List Chunk → Bool
  | p, [] => decide (p = exit)
  | p, c :: cs => decide (p = c.enter) && splice exit c.exit cs

end Legendre.P2.Smooth.Ray55
