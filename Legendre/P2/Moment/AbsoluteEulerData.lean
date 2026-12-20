import Legendre.P2.Moment.EulerTable.Absolute00
import Legendre.P2.Moment.EulerTable.Absolute01
import Legendre.P2.Moment.EulerTable.Absolute02
import Legendre.P2.Moment.EulerTable.Absolute03
import Legendre.P2.Moment.EulerTable.Absolute04
import Legendre.P2.Moment.EulerTable.Absolute05
import Legendre.P2.Moment.EulerTable.Absolute06
import Legendre.P2.Moment.EulerTable.Absolute07
import Legendre.P2.Moment.EulerTable.Absolute08

/-! Join the checked Euler prefix carries and the tail. -/

namespace Legendre.P2.Moment

theorem absoluteEulerOneCertified :
    eulerPrefix 1 4096 false * (Interval.expPoint 16 (eulerTailArg 1 4096)).hi ≤
      (2.412 : ℚ) := by
  have h₀ : eulerBefore 1 0 false ≤ eulerQuote 1000000000000 := by
    norm_num [eulerBefore, eulerQuote, eulerReceiptScale]
  have h1 := eulerAbsolute00One h₀
  have h2 := eulerAbsolute01One h1
  have h3 := eulerAbsolute02One h2
  have h4 := eulerAbsolute03One h3
  have h5 := eulerAbsolute04One h4
  have h6 := eulerAbsolute05One h5
  have h7 := eulerAbsolute06One h6
  have h8 := eulerAbsolute07One h7
  have h9 := eulerAbsolute08One h8
  have htail : 0 ≤ (Interval.expPoint 16 (eulerTailArg 1 4096)).hi := by
    exact_mod_cast (Real.exp_pos _).le.trans (Interval.expPoint_sound 16 (eulerTailArg 1 4096)).2
  exact (mul_le_mul_of_nonneg_right h9 htail).trans (by decide +kernel)

theorem absoluteEulerHalfCertified :
    eulerPrefix 2 4096 false * (Interval.expPoint 16 (eulerTailArg 2 4096)).hi ≤
      (4.25 : ℚ) := by
  have h₀ : eulerBefore 2 0 false ≤ eulerQuote 1000000000000 := by
    norm_num [eulerBefore, eulerQuote, eulerReceiptScale]
  have h1 := eulerAbsolute00Half h₀
  have h2 := eulerAbsolute01Half h1
  have h3 := eulerAbsolute02Half h2
  have h4 := eulerAbsolute03Half h3
  have h5 := eulerAbsolute04Half h4
  have h6 := eulerAbsolute05Half h5
  have h7 := eulerAbsolute06Half h6
  have h8 := eulerAbsolute07Half h7
  have h9 := eulerAbsolute08Half h8
  have htail : 0 ≤ (Interval.expPoint 16 (eulerTailArg 2 4096)).hi := by
    exact_mod_cast (Real.exp_pos _).le.trans (Interval.expPoint_sound 16 (eulerTailArg 2 4096)).2
  exact (mul_le_mul_of_nonneg_right h9 htail).trans (by decide +kernel)

end Legendre.P2.Moment
