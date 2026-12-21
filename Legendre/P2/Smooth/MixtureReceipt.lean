import Legendre.P2.Smooth.RayReceipt

/-! Executable four-radius prices for the final rays2 pieces. The older
receipt supplies the common Abel scan, ports and correction-bin checks. -/

namespace Legendre.P2.Smooth.MixtureReceipt

open Ray55

structure Axis where
  gram : Nat
  moment : Nat

structure Atoms where
  wide : Axis
  midWide : Axis
  midNarrow : Axis
  narrow : Axis
  periodic : Nat
  auxiliary : Nat

structure MixtureRow where
  atoms : Atoms
  heights : Heights
  loss : Nat
  debit : Nat
  corrections : List Correction

inductive Row where
  | legacy (row : Ray55.Row)
  | mixture (row : MixtureRow)

/-- Only the heights, loss, debit and ports enter Abel. The ordinary
carrier also checks the common correction bins, using a zero moment
and the weakest inverse among the four Gram atoms. -/
def Row.carrier : Row → Ray55.Row
  | .legacy r => r
  | .mixture r =>
    let a := r.atoms
    let g := max (max a.wide.gram a.midWide.gram) (max a.midNarrow.gram a.narrow.gram)
    ⟨.ordinary, ⟨g,0,0,0,0⟩, r.heights, r.loss, r.debit, r.corrections⟩

def inverse (a : Axis) : Nat := divUp unitScale a.gram

def main (share : Nat) (a : Axis) : Nat := ceilDiv (share * inverse a) 10000

def coefficient (share decay : Nat) (a : Axis) : Nat :=
  ceilDiv (share * mulUp decay (inverse a)) 100

def beta (a : Atoms) : Nat :=
  coefficient 42 unitScale a.wide + coefficient 32 527292424044 a.midWide +
    coefficient 18 246596963942 a.midNarrow + coefficient 8 82084998624 a.narrow

def weightedMoment (a : Atoms) : Nat :=
  mulUp (coefficient 42 unitScale a.wide) a.wide.moment +
    mulUp (coefficient 32 527292424044 a.midWide) a.midWide.moment +
    mulUp (coefficient 18 246596963942 a.midNarrow) a.midNarrow.moment +
    mulUp (coefficient 8 82084998624 a.narrow) a.narrow.moment

/-- Ordered pairs with a given widest support have each been grouped into
one exact rational coefficient in the nominal price. -/
def checkPrice (phase : Nat) (r : MixtureRow) : Bool :=
  let a := r.atoms
  decide (0 < a.wide.gram ∧ 0 < a.midWide.gram ∧ 0 < a.midNarrow.gram ∧ 0 < a.narrow.gram ∧
    main 6636 a.wide + main 2688 a.midWide + main 612 a.midNarrow + main 64 a.narrow ≤ r.heights.main ∧
    mulUp (mulUp phase a.periodic) (mulUp (beta a) (beta a)) ≤ r.heights.signed ∧
    mulUp phase (mulUp a.auxiliary (2*weightedMoment a+a.auxiliary)) ≤ r.heights.mixed)

def Row.checkPrice (phase : Nat) : Row → Bool
  | .legacy _ => true
  | .mixture r => MixtureReceipt.checkPrice phase r

structure Chunk where
  enter : Port
  exit : Port
  debit : Nat
  rows : List Row

def Chunk.carrier (c : Chunk) : Ray55.Chunk :=
  ⟨c.enter, c.exit, c.debit, c.rows.map Row.carrier⟩

def Chunk.check (P : RayReceipt.Parameters) (H : Header) (phase : Nat) (c : Chunk) : Bool :=
  RayReceipt.check P H c.carrier && c.rows.all (Row.checkPrice phase)

theorem carrier_checked {P : RayReceipt.Parameters} {H : Header} {phase : Nat} {chunks : List Chunk}
    (h : chunks.all (Chunk.check P H phase) = true) :
    (chunks.map Chunk.carrier).all (RayReceipt.check P H) = true := by
  apply List.all_eq_true.mpr
  intro c hc
  obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hc
  have hcheck := List.all_eq_true.mp h c hmem
  simp only [Chunk.check, Bool.and_eq_true] at hcheck
  exact hcheck.1

end Legendre.P2.Smooth.MixtureReceipt
