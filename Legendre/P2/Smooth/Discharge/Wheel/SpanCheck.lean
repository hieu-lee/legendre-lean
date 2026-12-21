import Legendre.P2.Smooth.Discharge.Wheel.CountAtom
import Legendre.P2.Smooth.Discharge.Wheel.Sweep

/-! Packed span checks. Kept apart from `CompactWheel` so that the generated
span tables, the costliest data modules, do not rebuild when the LP or square
checkers change. -/

namespace Legendre.P2.Smooth.Wheel

open PackedScan

def CountAtom.checkAuto (a : CountAtom) : Bool := a.check (a.width.log2+1)

theorem CountAtom.soundAuto {a : CountAtom} (h : a.checkAuto = true) : a.Sound :=
  CountAtom.sound h

def checkSpans (A : Array ℕ) (large lower : Bool) (start len : ℕ) : Bool :=
  (List.range' start len).all fun i => CountAtom.checkAuto ⟨large,lower,arrayAt A i,i⟩

theorem checkSpans_sound {A : Array ℕ} {large lower : Bool} {start len : ℕ}
    (h : checkSpans A large lower start len = true) {i : ℕ} (h₁ : start ≤ i) (h₂ : i < start+len) :
    (CountAtom.mk large lower (arrayAt A i) i).Sound := by
  have hi : i ∈ List.range' start len := by
    apply List.mem_range'.mpr
    exact ⟨i-start, by omega, by omega⟩
  exact CountAtom.soundAuto (List.all_eq_true.mp h i hi)

theorem checkSpans_append {A : Array ℕ} {large lower : Bool} {start a b : ℕ}
    (h₁ : checkSpans A large lower start a = true)
    (h₂ : checkSpans A large lower (start+a) b = true) :
    checkSpans A large lower start (a+b) = true := by
  unfold checkSpans at *
  rw [← List.range'_append_1, List.all_append, h₁, h₂]
  rfl

end Legendre.P2.Smooth.Wheel
