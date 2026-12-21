import Legendre.P2.Smooth.Discharge.RayCertificates
import Legendre.P2.Smooth.Discharge.Wheel.SweepRay55
import Legendre.P2.Smooth.Discharge.Wheel.SweepRay70
import Legendre.P2.Smooth.Discharge.Wheel.SweepRay95
import Legendre.P2.Smooth.Discharge.Wheel.SweepRay135
import Legendre.P2.Smooth.Discharge.Wheel.CompactData.RawQuotes61
import Legendre.P2.Smooth.Discharge.Wheel.CompactData.RawQuotes139

namespace Legendre.P2.Smooth.Ray55

theorem wheelLayer55 : WheelLayerInputs :=
  wheelLayer55_of_raw Wheel.rawQuotes61_sound

end Legendre.P2.Smooth.Ray55


namespace Legendre.P2.Smooth.Ray70

theorem wheelLayer70 : ray.WheelLayerInputs :=
  wheelLayer70_of_raw checkedRayCertificate Wheel.rawQuotes61_sound

end Legendre.P2.Smooth.Ray70


namespace Legendre.P2.Smooth.Ray95

theorem wheelLayer95 : ray.WheelLayerInputs :=
  wheelLayer95_of_raw checkedRayCertificate Wheel.rawQuotes61_sound

end Legendre.P2.Smooth.Ray95


namespace Legendre.P2.Smooth.Ray135

theorem wheelLayer135 : ray.WheelLayerInputs :=
  wheelLayer135_of_raw checkedRayCertificate Wheel.rawQuotes139_sound

end Legendre.P2.Smooth.Ray135
