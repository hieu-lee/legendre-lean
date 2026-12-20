-- Adapted from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G20/SmoothFourier.lean
-- at commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- https://github.com/bernkastel299792458/legendre-almost-primes
import Legendre.P2.Fourier.SmoothBoxSeries
import Legendre.P2.Fourier.SmoothFrequency

/-! B6, the trapezoidal Fourier estimate in S8/CERT_S8.md §1.
The integrated box series and the summable single-frequency prices
are compared before dividing by the averaging length. -/

namespace Legendre.P2.Fourier
open Vaaler (saw)
open MeasureTheory
noncomputable section

def smoothPrice (r : FourierBox) (k : ℕ) (l s : ℝ) : ℝ :=
  min 1 (min (Real.pi*k*l/(r.u₀*r.v₀)) (r.u₁*r.v₁/(Real.pi*k*s))) / (Real.pi*k)
def SmoothBound : Prop := ∀ (r : FourierBox) (a b : ℕ → ℂ) (X l s θ : ℝ)
    (price : ℕ → ℝ), 0 < s → 0 ≤ l →
    FrequencyMajorant r.left r.right (fun u => ‖a u‖) (fun v => ‖b v‖) X (l+s) price →
    let term := fun i : ℕ => price (i+1) * smoothPrice r (i+1) l s
    Summable term →
    ‖(∫ t in (0 : ℝ)..s, sawSum r.left r.right a b (X+t) θ -
      sawSum r.left r.right a b (X+l+t) θ)‖ / s ≤ 2 * ∑' i, term i


theorem smoothFourier_bound : SmoothBound := by
  intro r a b X l s θ price hs hl hp term hsum
  have hseries := hasSum_sawBox_diff r a b X l s θ
  have hprice := hsum.hasSum.mul_left (2*s)
  have hbound := hseries.norm_le_of_bounded hprice (by
    intro i
    have hπ : 0 < Real.pi * ((i+1 : ℕ) : ℝ) := by positivity
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_of_nonneg hπ.le]
    calc
      _ ≤ _ := div_le_div_of_nonneg_right
        (smooth_sin_bound r a b X l s θ price hs hl hp (i+1) (by omega)) hπ.le
      _ = _ := by dsimp only [term, smoothPrice]; ring)
  apply (div_le_iff₀ hs).2
  calc
    _ ≤ _ := hbound
    _ = _ := by ring

end
end Legendre.P2.Fourier
