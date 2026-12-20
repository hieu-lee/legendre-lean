import Legendre.P2.Fourier.OddPrice
import Legendre.P2.Fourier.GePrice

/-! The bilinear Fourier price shared by the middle slabs and the Tail. -/

namespace Legendre.P2.Fourier

noncomputable section

/-- Design A §4 with a variable evaluation point. The Tail specializes this
price to `l = 395`. -/
theorem bilinearPrices (l : ℝ) : BilinearPrices l := by
  unfold BilinearPrices
  intro mode n t v H Δ
  dsimp only
  intro hl hL ht htv hv _hH hσ hw hdec hΔ hcount
  by_cases hm : mode = .ge
  · subst mode
    rw [ite_eq_left (show FourierMethod.ge = .ge from rfl)]
    intro c G J hc hct hG hJ
    exact gePrices n l t v H Δ c G J hl hL ht htv hv hdec hw hΔ hc hct hG hJ
  · rw [ite_eq_right hm]
    intro D coeff hD
    exact oddPrices mode hm n l t v H Δ hl hL ht htv hv hσ hw hdec hΔ hcount D coeff hD

end
end Legendre.P2.Fourier
