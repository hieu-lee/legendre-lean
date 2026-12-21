import Legendre.P2.Smooth.MixtureInterfaces
import Legendre.P2.Smooth.RayWindow

namespace Legendre.P2.Smooth.MixtureRay

open Ray55 Ray _root_.Legendre.P2.Interval
noncomputable section

variable {E : MixtureRay}

/-- The two checked endpoint prices bound the common mixture fee. -/
theorem fee_checked (C : E.Certificate) : E.fee ≤ Ray.scaled E.phase := by
  have hl := (Expr.closedLT 96 24 E.phaseExprLo (.lit E.phaseBound) C.phase_lo_lt).le
  have hh := (Expr.closedLT 96 24 E.phaseExprHi (.lit E.phaseBound) C.phase_hi_lt).le
  have hd : 0 < (E.carrier.delta : ℝ) := Rat.cast_pos.mpr C.rayChecked.delta_pos
  have hd' : 0 < 1-(E.carrier.delta : ℝ) := sub_pos.mpr (by exact_mod_cast C.rayChecked.delta_lt_one)
  unfold fee
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) hd) hd')).mpr
  simpa only [phaseExprLo, phaseExprHi, phaseBound, Expr.denote, Ray.scaled, Ray.lowerEll, Ray.upperEll,
    Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]
    using max_le hl hh

private theorem row_of_carrier (C : E.Certificate) {i : Nat} {r : Ray55.Row}
    (h : E.carrier.InRow i r) :
    ∃ row, E.InRow i row ∧ row.carrier = r := by
  obtain ⟨c,hc,j,hj,he⟩ := h
  rw [C.carrier_eq] at hc
  obtain ⟨chunk,hchunk,rfl⟩ := List.mem_map.mp hc
  change (chunk.rows.map MixtureReceipt.Row.carrier)[j]? = some r at hj
  rw [List.getElem?_map] at hj
  cases hrow : chunk.rows[j]? with
  | none => simp [hrow] at hj
  | some row =>
    refine ⟨row, ⟨chunk,hchunk,j,hrow,he⟩, ?_⟩
    simpa only [hrow, Option.map_some, Option.some.injEq] using hj

private theorem price_checked (C : E.Certificate) {i : Nat} {r : MixtureReceipt.MixtureRow}
    (h : E.InRow i (.mixture r)) : MixtureReceipt.checkPrice E.phase r = true := by
  obtain ⟨c,hc,j,hj,_⟩ := h
  have hchunk := List.all_eq_true.mp C.chunks c hc
  simp only [MixtureReceipt.Chunk.check, Bool.and_eq_true] at hchunk
  exact List.all_eq_true.mp hchunk.2 (.mixture r) (List.mem_of_getElem? hj)

private theorem scaled_add (a b : Nat) : Ray.scaled (a+b) = Ray.scaled a + Ray.scaled b := by
  unfold Ray.scaled
  push_cast
  ring

/-- Dispatch on the actual receipt tag before entering the common Abel
stream. The Abel carrier's ordinary tag is used only for its integer
index and common columns. -/
theorem outerPrice (C : E.Certificate) (hL : E.carrier.LinearGreavesInputs)
    (hG : E.LegacyCorrectionGramShellInputs) (hM : E.LegacySignedPeriodicInputs)
    (hX : E.LegacyMixedMomentInputs) (hW : E.carrier.WheelLayerInputs)
    (hMix : E.MixtureQuoteInputs) : E.carrier.OuterPriceTransfer := by
  intro n i q r hn hr hq
  obtain ⟨row,hrow,rfl⟩ := row_of_carrier C hr
  let R := E.carrier
  have hS := Ray.averageSquare C.rayChecked
  cases row with
  | legacy row =>
    exact Ray.outerPrice_of_legacy_row C.rayChecked hn hr hq hL (hG n i q row hn hrow hq)
      (hM n i q row hn hrow hq) (hX n i q row hn hrow hq) hW hS
  | mixture row =>
    obtain ⟨hpt,hsupport,hgram,hsigned,hmixed⟩ := hMix n i q row hn hrow hq
    obtain ⟨hmain,hSgn,hMixd⟩ := MixtureReceipt.price_sound (price_checked C hrow)
    have hnom : R.ell n * Ray.nominalSquare (E.support n i) (E.polynomial n i row) ≤
        Ray.scaled (row.heights.main+row.heights.diagonal+row.heights.cross) := by
      rw [scaled_add, scaled_add]
      exact hgram.trans (add_le_add_left (add_le_add_left hmain _) _)
    have hat : 0 ≤ R.attenuation n i q := (Real.exp_pos _).le
    have hclass : 0 ≤ Ray.scaled row.atoms.periodic := by unfold Ray.scaled; positivity
    have haux : 0 ≤ Ray.scaled row.atoms.auxiliary := by unfold Ray.scaled; positivity
    have hmom : 0 ≤ MixtureReceipt.realMoment row.atoms := by
      unfold MixtureReceipt.realMoment MixtureReceipt.realCoefficient Ray.scaled
      positivity
    have hfee := fee_checked C
    have hsigned' : R.priceRatio n q * E.primaryError n i q ≤
        R.attenuation n i q * Ray.scaled row.heights.signed :=
      hsigned.trans (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hfee (mul_nonneg hclass (sq_nonneg _))).trans hSgn) hat)
    have hmixed' : |R.priceRatio n q * (E.totalError n i q row-E.primaryError n i q)| ≤
        R.attenuation n i q * Ray.scaled row.heights.mixed :=
      hmixed.trans (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hfee
          (mul_nonneg haux (add_nonneg (mul_nonneg (by norm_num) hmom) haux))).trans hMixd) hat)
    exact Ray.squarePrice_of_row C.rayChecked (r := MixtureReceipt.Row.carrier (.mixture row))
      (D := E.support n i) (f := E.polynomial n i row) (primary := E.primaryError n i q)
      hn hq (Ray.rayIndex C.rayChecked hr) hS hpt hsupport hnom hsigned' hmixed'

/-- The common square-window transfer for a ray with four-radius mixture rows. -/
theorem p2Range (C : E.Certificate) (hL : E.carrier.LinearGreavesInputs)
    (hG : E.LegacyCorrectionGramShellInputs) (hM : E.LegacySignedPeriodicInputs)
    (hX : E.LegacyMixedMomentInputs) (hW : E.carrier.WheelLayerInputs)
    (hC : Ray.CenteredPrimeInputs) (hA : E.carrier.AnchorAbelInputs) (hGrant : E.carrier.PositiveRayInputs)
    (hMix : E.MixtureQuoteInputs) : Final.P2Range E.carrier.lo E.carrier.hi :=
  fun n _ hlo hhi =>
    Ray.p2_of_outerPrice C.rayChecked hL (outerPrice C hL hG hM hX hW hMix) hC hA hGrant n ⟨hlo,hhi⟩

end
end Legendre.P2.Smooth.MixtureRay
