import Legendre.P2.Smooth.RayEndpoints
import Legendre.P2.Smooth.RayInterfaces
import Legendre.P2.Smooth.Ray55.Interfaces

namespace Legendre.P2.Smooth.Ray55

private def parameters : RayReceipt.Parameters :=
  ⟨47, 200, 74100001, 77700000, 14245, 500, phaseFactor, 95⟩

/-- The fixed first receipt viewed through the shared ray model. -/
def sharedRay : Ray where
  lo := 55
  hi := 70
  tau := tau55
  a := a55
  b := b55
  delta := delta55
  radiusOffset := 1/10
  repairOffset := 2
  binPitch := 1/500
  degreeSlack := 1/(10:ℚ)^8
  rootGrant := 2.165110104557
  markGrant := 0.148373650277
  badCap := 0.022211610242
  parameters := parameters
  header := rayHeader
  chunks := rayChunks
  stop := rayStop
  supplyFloor := supplyFloor
  debitTotal := debitTotal

private theorem correction_check (lower : ℕ) (cs : List Correction) :
    RayReceipt.checkCorrections 95 lower cs = checkCorrections lower cs := by
  induction cs generalizing lower with
  | nil => rfl
  | cons c cs ih => simp only [RayReceipt.checkCorrections, checkCorrections, checkCorrection, ih]

private theorem price_check (r : Row) (h : checkPrice r = true) :
    RayReceipt.checkPrice parameters r = true := by
  cases hm : r.method with
  | wheel lo hi => simpa only [RayReceipt.checkPrice, hm] using h
  | ordinary =>
    simp only [checkPrice, hm, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,hC⟩ := h
    simp only [RayReceipt.checkPrice, hm, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨h₁,h₂,h₅⟩,?_⟩,?_⟩
    · exact decide_eq_true ⟨h₃,h₄⟩
    · rw [show parameters.bins = 95 from rfl, correction_check]
      exact hC
  | tilt k =>
    simp only [checkPrice, hm, decide_eq_true_eq] at h
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ := h
    simp only [RayReceipt.checkPrice, hm, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨h₁,h₂,h₃,h₄,h₇,h₈,h₉,h₁₀⟩,decide_eq_true ⟨h₅,h₆⟩⟩

private theorem scan_check {exit p : Port} {rows : List Row} {budget : ℕ}
    (h : scan rayHeader exit p budget rows = true) :
    RayReceipt.scan parameters rayHeader exit p budget rows = true := by
  induction rows generalizing p budget with
  | nil => exact h
  | cons r rs ih =>
    simp only [scan, Bool.and_eq_true] at h
    simp only [RayReceipt.scan, Bool.and_eq_true]
    exact ⟨⟨⟨price_check r h.1.1.1, h.1.1.2⟩,h.1.2⟩,ih h.2⟩

theorem sharedRay_certificate : sharedRay.Certificate where
  geometry := by decide +kernel
  lo_pos := by decide +kernel
  tau_pos := by decide +kernel
  delta_pos := by decide +kernel
  delta_lt_one := by decide +kernel
  start_eq := by decide +kernel
  finish_eq := by decide +kernel
  lowerLevel_eq := by decide +kernel
  flat_lt := by decide +kernel
  phase_lo_lt := by decide +kernel
  phase_hi_lt := by decide +kernel
  chunks := List.all_eq_true.mpr fun c hc =>
    scan_check (List.all_eq_true.mp rayChunks_checked c hc)
  splice := raySplice_checked
  terminal := by decide +kernel
  debit := rayDebit_checked
  balance := rayBalance_checked
  supply := by decide +kernel

/-- Converts the shared-ray anchor input into the `Ray55Range` one, for the
Anchor lane to discharge `Ray55Range` once it proves `sharedRay.AnchorAbelInputs`. -/
theorem anchorAbel_of_shared (h : sharedRay.AnchorAbelInputs) : AnchorAbelInputs := by
  intro hC n i r hn hr
  have hw := h hC n i r hn hr
  have hFlat : sharedRay.delayFlat = delayFlat := by
    norm_num [Ray.delayFlat, Ray.flatArgument, delayFlat, sharedRay, lowerEll, edgeAt, edge,
      tau55, rayHeader, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
  rw [hFlat] at hw
  exact hw

end Legendre.P2.Smooth.Ray55
