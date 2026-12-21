import Legendre.P2.Smooth.Discharge.Ray55Adapter
import Legendre.P2.Smooth.Discharge.Wheel.Data.Bins55

namespace Legendre.P2.Smooth.Ray55

open Wheel

theorem wheelPrices55 : sharedRay.WheelRowPrices (fun j => (quote layerQuote55 j : ℝ)) :=
  Ray.wheelRowPrices_of_chunks rfl rfl rfl rfl (by decide +kernel)
    binParameters55_checked (List.all_eq_true.mp binChunks55_checked)

end Legendre.P2.Smooth.Ray55
