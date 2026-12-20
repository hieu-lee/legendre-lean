import Legendre.P2.Smooth.RayWindow
import Legendre.P2.Smooth.Ray95Data

namespace Legendre.P2.Smooth

namespace Ray95

/-- Parameters and directed supply columns for the [95,135] ray. -/
def ray : Ray where
  lo := 95
  hi := 135
  tau := 259/500
  a := 17/200
  b := 41/200
  delta := 29/100
  radiusOffset := 23/100
  repairOffset := 2
  binPitch := 1/500
  degreeSlack := 1/100000000
  rootGrant := 316564876841/125000000000
  markGrant := 253353581937/1000000000000
  badCap := 11552826963/1000000000000
  parameters := rayParameters
  header := rayHeader
  chunks := rayChunks
  stop := rayStop
  supplyFloor := Ray95.supplyFloor
  debitTotal := Ray95.debitTotal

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

/-- Square-window coverage on the [95,135] logarithmic slab under its analytic inputs. -/
theorem p2Range_95_135 (hL : ray.LinearGreavesInputs) (hG : ray.CorrectionGramShellInputs)
    (hM : ray.SignedPeriodicInputs) (hX : ray.MixedMomentInputs) (hW : ray.WheelLayerInputs)
    (hC : Ray.CenteredPrimeInputs) (hA : ray.AnchorAbelInputs) (hGrant : ray.PositiveRayInputs) :
    Final.P2Range 95 135 :=
  Ray.p2Range certificate hL hG hM hX hW hC hA hGrant

end Ray95

end Legendre.P2.Smooth
