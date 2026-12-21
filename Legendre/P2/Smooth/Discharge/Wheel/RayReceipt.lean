import Legendre.P2.Smooth.Discharge.Wheel.BinReceipt
import Legendre.P2.Smooth.Discharge.Wheel.Transfer

namespace Legendre.P2.Smooth.Ray

open Ray55

def wheelBinRow (H : Header) (i : ℕ) (r : Row) (lo hi : ℕ) : Wheel.BinRow :=
  ⟨i, (edge H (i+1) : ℚ)/H.den, lo, hi, r.heights.wheel⟩

def checkWheelRows (P : Wheel.BinParameters) (A : Array ℕ) (H : Header) :
    ℕ → List Row → Bool
  | _, [] => true
  | i, r :: rs =>
    (match r.method with
      | .wheel lo hi => (wheelBinRow H i r lo hi).check P A
      | _ => true) && checkWheelRows P A H (i+1) rs

def checkWheelChunk (P : Wheel.BinParameters) (A : Array ℕ)
    (H : Header) (c : Chunk) : Bool :=
  checkWheelRows P A H c.enter.index c.rows

private theorem checkWheelRows_get {P : Wheel.BinParameters} {A : Array ℕ}
    {H : Header} {rows : List Row} {i j : ℕ} {r : Row} {lo hi : ℕ}
    (hc : checkWheelRows P A H i rows = true)
    (hr : rows[j]? = some r) (hm : r.method = .wheel lo hi) :
    (wheelBinRow H (i+j) r lo hi).check P A = true := by
  induction rows generalizing i j with
  | nil => simp at hr
  | cons r₀ rs ih =>
    simp only [checkWheelRows, Bool.and_eq_true] at hc
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      subst r₀
      simpa only [Nat.add_zero, hm] using hc.1
    | succ j =>
      rw [List.getElem?_cons_succ] at hr
      have h := ih hc.2 hr
      simpa only [Nat.add_succ, Nat.succ_add] using h

open Wheel

/-- Read checked wheel prices directly from the actual receipt chunks. -/
theorem wheelRowPrices_of_chunks {R : Ray} {P : BinParameters} {A : Array ℕ}
    (hlo : P.lo = R.lo) (hhi : P.hi = R.hi) (ht : P.tau = R.tau) (hd : P.delta = R.delta)
    (hδ : P.delta < 1) (hOffset : P.checkOffset = true)
    (hChunks : ∀ c ∈ R.chunks, checkWheelChunk P A R.header c = true) :
    R.WheelRowPrices (fun j => (quote A j : ℝ)) := by
  intro i r lo hi hr hm
  obtain ⟨c,hc,j,hj,rfl⟩ := hr
  have h := BinRow.check_sound (checkWheelRows_get (hChunks c hc) hj hm)
  dsimp only [wheelBinRow, BinRow.slope] at h
  rw [hlo,hhi,ht] at h
  obtain ⟨hs,hL,hLeft,hRight,hPrice⟩ := h
  obtain ⟨hOffLo,hOffHi⟩ := BinParameters.offset_bounds hOffset hδ
  rw [hd] at hOffLo hOffHi
  let s := R.wheelSlope (c.enter.index+j)
  have hsEq : (((1/2-R.tau*((edge R.header (c.enter.index+j+1) : ℚ)/R.header.den)) : ℚ) : ℝ) = s := by
    simp only [s, wheelSlope, edgeAt, Rat.cast_sub, Rat.cast_div, Rat.cast_mul,
      Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]
  have hsR : 0 < s := by rw [← hsEq]; exact_mod_cast hs
  have hLeft' : (lo : ℝ) ≤ 64*((P.offsetLo : ℝ)+s*R.lo) := by
    rw [← hsEq]
    exact_mod_cast hLeft
  have hRight' : 64*((P.offsetHi : ℝ)+s*R.hi) < (hi : ℝ) := by
    rw [← hsEq]
    exact_mod_cast hRight
  refine ⟨hsR,hL,?_,?_,?_⟩
  · exact hLeft'.trans (mul_le_mul_of_nonneg_left
      (add_le_add_left hOffLo _) (by norm_num))
  · exact (mul_le_mul_of_nonneg_left (add_le_add_left hOffHi _) (by norm_num)).trans_lt hRight'
  · rcases hPrice with hSimple | ⟨hBins,hTail⟩
    · left
      unfold upperEll scaled
      have h' := (Rat.cast_le (K := ℝ)).mpr hSimple
      push_cast [unitScale] at h' ⊢
      rw [show (1000000000000 : ℝ) = 10^12 by norm_num]
      exact h'
    · right
      refine ⟨(P.offsetLo : ℝ),hOffLo,?_,?_⟩
      · intro k hk hk' hk''
        have h := hBins k hk hk' hk''
        rw [show R.wheelSlope (c.enter.index+j) = s from rfl, ← hsEq]
        have h' := (Rat.cast_le (K := ℝ)).mpr h
        unfold scaled
        push_cast [unitScale] at h' ⊢
        rw [show (1000000000000 : ℝ) = 10^12 by norm_num]
        exact h'
      · intro hk
        unfold upperEll scaled
        have h' := (Rat.cast_le (K := ℝ)).mpr (hTail hk)
        push_cast [unitScale] at h' ⊢
        rw [show (1000000000000 : ℝ) = 10^12 by norm_num]
        exact h'

end Legendre.P2.Smooth.Ray
