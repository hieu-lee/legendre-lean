import Legendre.P2.Smooth.RayWindow
import Legendre.P2.Smooth.Ray70Data

namespace Legendre.P2.Smooth

namespace Ray70

/-- Parameters and directed supply columns for the [70,95] ray. -/
def ray : Ray where
  lo := 70
  hi := 95
  tau := 259/500
  a := 29/250
  b := 109/500
  delta := 27/100
  radiusOffset := 9/50
  repairOffset := 2
  binPitch := 1/500
  degreeSlack := 1/100000000
  rootGrant := 2367133189631/1000000000000
  markGrant := 196559887603/1000000000000
  badCap := 6742124991/500000000000
  parameters := rayParameters
  header := rayHeader
  chunks := rayChunks
  stop := rayStop
  supplyFloor := Ray70.supplyFloor
  debitTotal := Ray70.debitTotal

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

/-- Square-window coverage on the [70,95] logarithmic slab under its analytic inputs. -/
theorem p2Range_70_95 (hL : ray.LinearGreavesInputs) (hG : ray.CorrectionGramShellInputs)
    (hM : ray.SignedPeriodicInputs) (hX : ray.MixedMomentInputs) (hW : ray.WheelLayerInputs)
    (hC : Ray.CenteredPrimeInputs) (hA : ray.AnchorAbelInputs) (hGrant : ray.PositiveRayInputs) :
    Final.P2Range 70 95 :=
  Ray.p2Range certificate hL hG hM hX hW hC hA hGrant

end Ray70

end Legendre.P2.Smooth
