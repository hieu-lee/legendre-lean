import Legendre.P2.Smooth.Discharge.Wheel.SweepAssembly
import Legendre.P2.Smooth.Discharge.Wheel.SweepData.LayerChecks95
import Legendre.P2.Smooth.Discharge.Wheel.LandedTierCuts
import Legendre.P2.Smooth.Discharge.Wheel.Data.Bins95

namespace Legendre.P2.Smooth.Ray95

open Wheel

theorem wheelLayer95_of_raw (C : ray.Certificate) (hRaw : RawWidthQuotes 62 rawQuote61) :
    ray.WheelLayerInputs :=
  Ray.wheelLayer_of_checked_sweep C (by decide +kernel) (by decide +kernel)
    tierCut95_checked (by decide +kernel) capChecks61 (by decide +kernel)
    (List.all_eq_true.mp sweepChecks95) sweepSplice95 sweepTail95 sweepPicks95_all
    Wheel.wheelPrices95 hRaw

end Legendre.P2.Smooth.Ray95
