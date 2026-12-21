import Legendre.P2.Smooth.Ray70Range
import Legendre.P2.Smooth.Ray95Range
import Legendre.P2.Smooth.Ray135Range

namespace Legendre.P2.Smooth.Ray70

theorem checkedRayCertificate : ray.Certificate where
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

end Legendre.P2.Smooth.Ray70

namespace Legendre.P2.Smooth.Ray95

theorem checkedRayCertificate : ray.Certificate where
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

end Legendre.P2.Smooth.Ray95

namespace Legendre.P2.Smooth.Ray135

theorem checkedRayCertificate : ray.Certificate where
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

end Legendre.P2.Smooth.Ray135
