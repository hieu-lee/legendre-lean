import Legendre.P2.Smooth.Discharge.Wheel.SweepAssembly
import Legendre.P2.Smooth.Discharge.Wheel.SweepData.LayerChecks55
import Legendre.P2.Smooth.Discharge.Wheel.LandedTierCuts
import Legendre.P2.Smooth.Discharge.Wheel.FirstRay

namespace Legendre.P2.Smooth.Ray55

open Wheel

theorem wheelLayer55_of_raw (hRaw : RawWidthQuotes 62 rawQuote61) :
    WheelLayerInputs :=
  Ray.wheelLayer_of_checked_sweep sharedRay_certificate (by decide +kernel) (by decide +kernel)
    tierCut55_checked (by decide +kernel) capChecks61 (by decide +kernel)
    (List.all_eq_true.mp sweepChecks55) sweepSplice55 sweepTail55 sweepPicks55_all
    wheelPrices55 hRaw

end Legendre.P2.Smooth.Ray55
