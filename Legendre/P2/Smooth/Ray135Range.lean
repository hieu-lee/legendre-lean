import Legendre.P2.Smooth.RayWindow
import Legendre.P2.Smooth.Ray135Data

namespace Legendre.P2.Smooth

namespace Ray135

/-- Parameters and directed supply columns for the [135,204] ray. -/
def ray : Ray where
  lo := 135
  hi := 204
  tau := 64/125
  a := 9/125
  b := 1/5
  delta := 8/25
  radiusOffset := 29/100
  repairOffset := 2
  binPitch := 1/500
  degreeSlack := 1/1000000000000000000000000
  rootGrant := 1333578843321/500000000000
  markGrant := 151572646281/500000000000
  badCap := 2768332167/500000000000
  parameters := rayParameters
  header := rayHeader
  chunks := rayChunks
  stop := rayStop
  supplyFloor := Ray135.supplyFloor
  debitTotal := Ray135.debitTotal

private theorem certificate : ray.Certificate where
  geometry := rayGeometry_checked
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
  chunks := rayChunks_checked
  splice := raySplice_checked
  terminal := by decide +kernel
  debit := rayDebit_checked
  balance := rayBalance_checked
  supply := by decide +kernel

/-- Square-window coverage on the [135,204] logarithmic slab under its analytic inputs. -/
theorem p2Range_135_204 (hL : ray.LinearGreavesInputs) (hG : ray.CorrectionGramShellInputs)
    (hM : ray.SignedPeriodicInputs) (hX : ray.MixedMomentInputs) (hW : ray.WheelLayerInputs)
    (hC : Ray.CenteredPrimeInputs) (hA : ray.AnchorAbelInputs) (hGrant : ray.PositiveRayInputs) :
    Final.P2Range 135 204 :=
  Ray.p2Range certificate hL hG hM hX hW hC hA hGrant

end Ray135

end Legendre.P2.Smooth
