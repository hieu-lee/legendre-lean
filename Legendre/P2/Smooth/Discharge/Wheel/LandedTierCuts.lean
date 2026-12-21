import Legendre.P2.Smooth.Discharge.Ray55Adapter
import Legendre.P2.Smooth.Discharge.Wheel.TierCut
import Legendre.P2.Smooth.Ray70Range
import Legendre.P2.Smooth.Ray95Range
import Legendre.P2.Smooth.Ray135Range

namespace Legendre.P2.Smooth.Wheel

theorem tierCut55_checked : Ray55.sharedRay.checkWheelTier 61 = true := by decide +kernel
theorem tierCut70_checked : Ray70.ray.checkWheelTier 61 = true := by decide +kernel
theorem tierCut95_checked : Ray95.ray.checkWheelTier 61 = true := by decide +kernel
theorem tierCut135_checked : Ray135.ray.checkWheelTier 139 = true := by decide +kernel

end Legendre.P2.Smooth.Wheel
