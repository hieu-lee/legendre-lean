import Legendre.P2.Smooth.Discharge.Wheel.SquareMergeCheck
import Legendre.P2.Smooth.Discharge.Wheel.CapSweep

namespace Legendre.P2.Smooth.Wheel

open Finset PackedScan

structure SpanTable where
  maxWidths : Array ℕ
  minWidths : Array ℕ

structure SpanTable.Sound (T : SpanTable) : Prop where
  upper : ∀ i < T.maxWidths.size, ∀ u, wheelCount modulus19 u (arrayAt T.maxWidths i) ≤ i
  lower : ∀ i < T.minWidths.size, ∀ u, i ≤ wheelCount modulus19 u (arrayAt T.minWidths i)

/-- For a small quotient width, use one verified span index. For a
large width, the uniform affine estimate alone supplies the count. -/
structure SpanPick where
  upper : Option ℕ
  lower : Option ℕ

abbrev affineSquareError : ℕ := 211018560

theorem affine19_square : UniformAffine modulus19 1658880 affineSquareError := by
  intro u k
  exact (affine19 u k).trans (by decide)

def SpanPick.check (T : SpanTable) (posWidth negWidth : ℕ) (p : SpanPick) : Bool :=
  (match p.upper with
    | none => true
    | some j => decide (j < T.maxWidths.size ∧ posWidth ≤ arrayAt T.maxWidths j)) &&
  (match p.lower with
    | none => true
    | some j => decide (j < T.minWidths.size ∧ arrayAt T.minWidths j ≤ negWidth))

def SpanPick.top (k : ℕ) (p : SpanPick) : ℕ :=
  let A := affineUpper modulus19 1658880 affineSquareError k
  match p.upper with
  | none => A
  | some j => min A j

def SpanPick.bottom (k : ℕ) (p : SpanPick) : ℕ :=
  max (affineLower modulus19 1658880 affineSquareError k) (p.lower.getD 0)

theorem SpanPick.sound {T : SpanTable} (S : T.Sound) {p : SpanPick} {posWidth negWidth : ℕ}
    (h : p.check T posWidth negWidth = true) (u : ℕ) :
    wheelCount modulus19 u posWidth ≤ p.top posWidth ∧
    p.bottom negWidth ≤ wheelCount modulus19 u negWidth := by
  simp only [check,Bool.and_eq_true] at h
  have hu := (affineBounds (by decide) affine19_square u posWidth).2
  have hl := (affineBounds (by decide) affine19_square u negWidth).1
  constructor
  · unfold top
    cases hj : p.upper with
    | none => simpa [hj] using hu
    | some j =>
      have hj' : j < T.maxWidths.size ∧ posWidth ≤ arrayAt T.maxWidths j := by
        simpa only [hj,decide_eq_true_eq] using h.1
      show wheelCount modulus19 u posWidth ≤
        min (affineUpper modulus19 1658880 affineSquareError posWidth) j
      exact le_min hu ((wc_mono _ _ hj'.2).trans (S.upper j hj'.1 u))
  · unfold bottom
    apply max_le hl
    cases hj : p.lower with
    | none => simp
    | some j =>
      have hj' : j < T.minWidths.size ∧ arrayAt T.minWidths j ≤ negWidth := by
        simpa only [hj,decide_eq_true_eq] using h.2
      simpa only [hj,Option.getD_some] using
        (S.lower j hj'.1 u).trans (wc_mono _ _ hj'.2)

end Legendre.P2.Smooth.Wheel
