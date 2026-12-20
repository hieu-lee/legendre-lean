import Legendre.P2.Moment.EulerTable.Class00
import Legendre.P2.Moment.EulerTable.Class01
import Legendre.P2.Moment.EulerTable.Class02
import Legendre.P2.Moment.EulerTable.Class03
import Legendre.P2.Moment.EulerTable.Class04
import Legendre.P2.Moment.EulerTable.Class05
import Legendre.P2.Moment.EulerTable.Class06
import Legendre.P2.Moment.EulerTable.Class07
import Legendre.P2.Moment.EulerTable.Class08
import Legendre.P2.Moment.EulerTable.Class09
import Legendre.P2.Moment.EulerTable.Class10
import Legendre.P2.Moment.EulerTable.Class11
import Legendre.P2.Moment.EulerTable.Class12
import Legendre.P2.Moment.EulerTable.Class13
import Legendre.P2.Moment.EulerTable.Class14
import Legendre.P2.Moment.EulerTable.Class15
import Legendre.P2.Moment.EulerTable.Class16
import Legendre.P2.Moment.EulerTable.Class17
import Legendre.P2.Moment.EulerTable.Class18
import Legendre.P2.Moment.EulerTable.Class19

/-! Join the checked Euler prefix carries and the tail. -/

namespace Legendre.P2.Moment

theorem classEulerOneCertified :
    eulerPrefix 1 10080 true * (Interval.expPoint 16 (eulerTailArg 1 10080)).hi ≤
      (1.035240 : ℚ) := by
  have h₀ : eulerBefore 1 0 true ≤ eulerQuote 1000000000000 := by
    norm_num [eulerBefore, eulerQuote, eulerReceiptScale]
  have h1 := eulerClass00One h₀
  have h2 := eulerClass01One h1
  have h3 := eulerClass02One h2
  have h4 := eulerClass03One h3
  have h5 := eulerClass04One h4
  have h6 := eulerClass05One h5
  have h7 := eulerClass06One h6
  have h8 := eulerClass07One h7
  have h9 := eulerClass08One h8
  have h10 := eulerClass09One h9
  have h11 := eulerClass10One h10
  have h12 := eulerClass11One h11
  have h13 := eulerClass12One h12
  have h14 := eulerClass13One h13
  have h15 := eulerClass14One h14
  have h16 := eulerClass15One h15
  have h17 := eulerClass16One h16
  have h18 := eulerClass17One h17
  have h19 := eulerClass18One h18
  have h20 := eulerClass19One h19
  have htail : 0 ≤ (Interval.expPoint 16 (eulerTailArg 1 10080)).hi := by
    exact_mod_cast (Real.exp_pos _).le.trans (Interval.expPoint_sound 16 (eulerTailArg 1 10080)).2
  exact (mul_le_mul_of_nonneg_right h20 htail).trans (by decide +kernel)

theorem classEulerQuarterCertified :
    eulerPrefix 4 10080 true * (Interval.expPoint 16 (eulerTailArg 4 10080)).hi ≤
      (2.320974 : ℚ) := by
  have h₀ : eulerBefore 4 0 true ≤ eulerQuote 1000000000000 := by
    norm_num [eulerBefore, eulerQuote, eulerReceiptScale]
  have h1 := eulerClass00Quarter h₀
  have h2 := eulerClass01Quarter h1
  have h3 := eulerClass02Quarter h2
  have h4 := eulerClass03Quarter h3
  have h5 := eulerClass04Quarter h4
  have h6 := eulerClass05Quarter h5
  have h7 := eulerClass06Quarter h6
  have h8 := eulerClass07Quarter h7
  have h9 := eulerClass08Quarter h8
  have h10 := eulerClass09Quarter h9
  have h11 := eulerClass10Quarter h10
  have h12 := eulerClass11Quarter h11
  have h13 := eulerClass12Quarter h12
  have h14 := eulerClass13Quarter h13
  have h15 := eulerClass14Quarter h14
  have h16 := eulerClass15Quarter h15
  have h17 := eulerClass16Quarter h16
  have h18 := eulerClass17Quarter h17
  have h19 := eulerClass18Quarter h18
  have h20 := eulerClass19Quarter h19
  have htail : 0 ≤ (Interval.expPoint 16 (eulerTailArg 4 10080)).hi := by
    exact_mod_cast (Real.exp_pos _).le.trans (Interval.expPoint_sound 16 (eulerTailArg 4 10080)).2
  exact (mul_le_mul_of_nonneg_right h20 htail).trans (by decide +kernel)

end Legendre.P2.Moment
