import Legendre.P2.Smooth.Ray55.Window
import Legendre.P2.Final.Ranges

namespace Legendre.P2.Smooth.Ray55

/-- Square-window coverage on the [55,70] logarithmic slab in the shared range form. -/
theorem p2Range_55_70 (hL : LinearGreavesInputs) (hG : CorrectionGramShellInputs)
    (hM : SignedPeriodicInputs) (hX : MixedMomentInputs) (hW : WheelLayerInputs)
    (hC : CenteredPrimeInputs) (hA : AnchorAbelInputs) (hGrant : PositiveRayInputs) :
    Final.P2Range 55 70 :=
  fun n _ hlo hhi => p2_smooth5570 hL hG hM hX hW hC hA hGrant n ⟨hlo,hhi⟩

end Legendre.P2.Smooth.Ray55
