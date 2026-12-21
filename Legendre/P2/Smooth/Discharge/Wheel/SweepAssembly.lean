import Legendre.P2.Smooth.Discharge.Wheel.SweepReadout
import Legendre.P2.Smooth.Discharge.Wheel.TierCut

namespace Legendre.P2.Smooth.Ray

open Wheel

theorem wheelLayer_of_checked_sweep {R : Ray} (Cr : R.Certificate) (hδ : R.delta ≤ 1/2)
    (ha : 0 ≤ R.a) {tier : ℕ} (hTier : R.checkWheelTier tier = true)
    {N : ℕ} (hN : 0 < N) {M P W L : Array ℕ} (hCap : CapChecks N W M P)
    {κ : ℚ} (hκ : κ = R.delta/(1-R.delta))
    {cs : List SweepChunk} {enter exit : SweepPort}
    (hc : ∀ c ∈ cs, c.check N M P κ = true) (hs : spliceSweep exit enter cs = true)
    {tail : ℕ} (htail : checkTail W exit tail = true)
    (hPick : ∀ j, 0 < j → j ≤ lastBin → ∃ p, checkPick W L cs j p = true)
    (hPrices : R.WheelRowPrices (fun j => (quote L j : ℝ)))
    (hRaw : RawWidthQuotes ((tier+1 : ℕ) : ℝ) W) : R.WheelLayerInputs := by
  have A := capChecks_sound hCap
  have hNonneg (j : ℕ) : (0 : ℝ) ≤ (quote L j : ℝ) := by unfold quote; positivity
  exact wheelLayer_of_quotes Cr hδ A.monotone hNonneg
    (wheelBlockCaps_of_tier Cr ha hTier (blockArray_sound hN hCap hRaw))
    (layerDensity_of_sweep Cr hδ hκ A hc hs htail hPick
      (fun n hn => rawWidth_mono (wheelTier_le_cut Cr ha hTier hn) hRaw)) hPrices

end Legendre.P2.Smooth.Ray
