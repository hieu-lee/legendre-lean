import Legendre.P2.Smooth.Ray55Receipt

/-! Integer receipt rules shared by the rays with wheel, tilt, and ordinary
repair prices. The certified applications supply the parameters of each ray
and interpret its directed atoms against the analytic estimates. -/

namespace Legendre.P2.Smooth.RayReceipt

open Ray55

/-- The exact endpoint ratios, lower log level, directed phase factor, and
number of correction bins for one ray. -/
structure Parameters where
  startNum : Nat
  startDen : Nat
  finishNum : Nat
  finishDen : Nat
  levelNum : Nat
  levelDen : Nat
  phase : Nat
  bins : Nat

def geometry (P : Parameters) (H : Header) : Bool :=
  decide (0 < H.den ∧ 0 < H.start ∧ 0 < H.stride ∧ 0 < H.count ∧
    0 < P.startDen ∧ 0 < P.finishDen ∧ 0 < P.levelNum ∧ 0 < P.levelDen ∧
    0 < P.phase ∧ 0 < P.bins ∧
    H.start + H.count*H.stride = H.finish ∧
    P.startDen*H.start = P.startNum*H.den ∧
    P.finishDen*H.finish = P.finishNum*H.den)

def checkCorrections (bins : Nat) : Nat → List Correction → Bool
  | _, [] => true
  | lower, c :: cs =>
      decide (lower ≤ c.bin ∧ c.bin < bins ∧ 0 < c.amplitude ∧ 0 < c.gram ∧
        c.amplitude*unitScale ≤ c.ratio*c.gram) &&
      checkCorrections bins (c.bin+1) cs

private def checkMoments (P : Parameters) (r : Row) (inv : Nat) : Bool :=
  let p := r.atoms
  let pm := mulUp p.moment inv
  let signed := mulUp (mulUp P.phase p.phase) (mulUp inv inv)
  let mixed := mulUp P.phase (mulUp p.auxiliary (2*pm+p.auxiliary))
  decide (signed ≤ r.heights.signed ∧ mixed ≤ r.heights.mixed)

def checkPrice (P : Parameters) (r : Row) : Bool :=
  let p := r.atoms
  let h := r.heights
  match r.method with
  | .wheel _ _ => Ray55.checkPrice r
  | .ordinary =>
      let inv := divUp unitScale p.gram
      decide (0 < p.gram ∧ inv ≤ h.main ∧ h.wheel = 0) &&
        checkMoments P r inv && checkCorrections P.bins 0 r.corrections
  | .tilt k =>
      let base := ceilDiv ((256^2-k^2)*divUp unitScale p.gram) (256^2)
      let small := if k = 0 then 0 else ceilDiv (k^2*divUp unitScale p.smallGram) (256^2)
      let inv := ceilDiv ((256-k)*divUp unitScale p.gram) 256
      decide (k ≤ 191 ∧ 0 < p.gram ∧ (k ≠ 0 → 0 < p.smallGram) ∧
        base+small ≤ h.main ∧ h.diagonal = 0 ∧ h.cross = 0 ∧ h.wheel = 0 ∧
        r.corrections = []) &&
      checkMoments P r inv

/-- The quadratic upper mean, evaluated on the exact scaled stride. -/
def flat (P : Parameters) (H : Header) : Nat × Nat :=
  let n := 2*P.levelNum*H.stride
  let d := P.levelDen*H.den
  (6*d*d - 3*n*d + n*n, 6*d*d)

/-- The anchor supplies the loss below log 7. At higher cuts the reciprocal
error uses the cubic tiers 2.5, 1, and 0.21. -/
def checkLoss (P : Parameters) (H : Header) (t loss : Nat) : Bool :=
  let u := P.levelNum*t
  let v := P.levelDen*H.den
  if u < 7*v then decide (0 < loss)
  else
    let a := if 23*v ≤ u then 21 else if 11*v ≤ u then 100 else 250
    decide (2*a*v^3*(H.finish-t)*unitScale ≤ loss*100*u^3*H.den)

def checkAbel (P : Parameters) (H : Header) (i : Nat) (prev : Heights) (r : Row) : Bool :=
  let t := edge H i
  let v := t+H.stride
  let z := 2*t*v
  let d := z*H.den
  let a := H.finish*(v*v-t*t)
  let m := (v-t)*z
  let x := r.heights.base
  let y := r.heights.damped
  let j := prev.jump r.heights
  let f := flat P H
  let levelDen := P.levelDen*H.den
  decide (0 < t ∧ v ≤ H.finish ∧ m ≤ a ∧
    3*(2*P.levelNum*H.stride)*levelDen ≤ 6*levelDen^2 ∧
    (a-m)*(x*f.2+y*f.1)*unitScale + r.loss*(j+y)*d*f.2 ≤ r.debit*d*f.2*unitScale) &&
    checkLoss P H t r.loss

def scan (P : Parameters) (H : Header) (exit : Port) : Port → Nat → List Row → Bool
  | p, budget, [] => decide (p = exit ∧ budget = 0)
  | p, budget, row :: rows =>
      checkPrice P row && checkAbel P H p.index p.heights row && decide (row.debit ≤ budget) &&
      scan P H exit ⟨p.index+1,row.heights⟩ (budget-row.debit) rows

def check (P : Parameters) (H : Header) (c : Chunk) : Bool :=
  scan P H c.exit c.enter c.debit c.rows

end Legendre.P2.Smooth.RayReceipt
