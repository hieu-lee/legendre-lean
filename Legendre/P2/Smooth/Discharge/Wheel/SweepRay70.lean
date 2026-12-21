import Legendre.P2.Smooth.Discharge.Wheel.SweepAssembly
import Legendre.P2.Smooth.Discharge.Wheel.SweepData.LayerChecks70
import Legendre.P2.Smooth.Discharge.Wheel.LandedTierCuts
import Legendre.P2.Smooth.Discharge.Wheel.Data.Bins70

namespace Legendre.P2.Smooth.Ray70

open Wheel

theorem wheelLayer70_of_raw (C : ray.Certificate) (hRaw : RawWidthQuotes 62 rawQuote61) :
    ray.WheelLayerInputs :=
  Ray.wheelLayer_of_checked_sweep C (by decide +kernel) (by decide +kernel)
    tierCut70_checked (by decide +kernel) capChecks61 (by decide +kernel)
    (List.all_eq_true.mp sweepChecks70) sweepSplice70 sweepTail70 sweepPicks70_all
    Wheel.wheelPrices70 hRaw

end Legendre.P2.Smooth.Ray70
