import Legendre.P2.Smooth.Discharge.Wheel.SweepAssembly
import Legendre.P2.Smooth.Discharge.Wheel.SweepData.LayerChecks135
import Legendre.P2.Smooth.Discharge.Wheel.LandedTierCuts
import Legendre.P2.Smooth.Discharge.Wheel.Data.Bins135

namespace Legendre.P2.Smooth.Ray135

open Wheel

theorem wheelLayer135_of_raw (C : ray.Certificate) (hRaw : RawWidthQuotes 140 rawQuote139) :
    ray.WheelLayerInputs :=
  Ray.wheelLayer_of_checked_sweep C (by decide +kernel) (by decide +kernel)
    tierCut135_checked (by decide +kernel) capChecks139 (by decide +kernel)
    (List.all_eq_true.mp sweepChecks135) sweepSplice135 sweepTail135 sweepPicks135_all
    Wheel.wheelPrices135 hRaw

end Legendre.P2.Smooth.Ray135
