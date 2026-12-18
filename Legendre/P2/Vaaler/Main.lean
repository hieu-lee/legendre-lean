-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Vaaler/Main.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Vaaler.Coefficients
import Legendre.P2.Vaaler.Grid
import Legendre.P2.Vaaler.Envelope
import Legendre.P2.Vaaler.Rolle

/-! # Vaaler's pointwise approximation
R4, pointwise error, and R1, lower-envelope proof. The fractional-part
convention gives equality at every integer. -/
noncomputable section
open Complex
namespace Legendre.P2.Vaaler

private theorem poly_int (K : ℕ) (m : ℤ) : poly K (m:ℝ) = 0 := by
  simpa using poly_add_int K 0 m

theorem pointwise_integer_eq (K : ℕ) (m : ℤ) :
    ‖(saw (m:ℝ) : ℂ) - poly K (m:ℝ)‖ = (fejer K (m:ℝ)).re / (2 * ((K:ℝ)+1)) := by
  rw [poly_int, fejer_int]
  simp [saw]
  field_simp

theorem pointwise_bound (K : ℕ) (_hK : 1 ≤ K) (t : ℝ) :
    ‖(saw t : ℂ) - poly K t‖ ≤ (fejer K t).re / (2 * ((K:ℝ)+1)) := by
  apply pointwise_of_lower
  apply nonneg_of_grid_contacts K _ (lowerError_continuous K)
  · have h := fejer_int K 0
    simp only [Int.cast_zero] at h
    simp [lowerError, h]
    field_simp
    ring
  · have h := fejer_int K 1
    have p := poly_int K 1
    simp only [Int.cast_one] at h p
    simp [lowerError, h, p]
    positivity
  · intro j hj hjK
    rw [lowerError, poly_grid_value K j hj hjK, fejer_grid_zero K j hj hjK]
    simp only [Complex.ofReal_re, Complex.zero_re, zero_div, add_zero, sub_self]
  · intro j hj hjK
    let x : ℝ := j / ((K:ℝ)+1)
    have hp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (poly_grid_hasDerivAt K j hj hjK)
    have hf : DifferentiableAt ℝ (fun t => (fejer K t).re) x := by
      unfold fejer character
      fun_prop
    have hd : HasDerivAt (fun t => (fejer K t).re) 0 x := by
      simpa only [x, deriv_fejer_grid_zero K j hj hjK] using hf.hasDerivAt
    have hbase := (((hasDerivAt_id x).sub_const (1/2:ℝ)).sub hp).add
      (hd.div_const (2 * ((K:ℝ)+1)))
    change deriv (fun t : ℝ => t - 1/2 - (poly K t).re +
      (fejer K t).re / (2 * ((K:ℝ)+1))) x = 0
    simpa [Function.comp_def, Pi.add_def, Pi.sub_def] using hbase.deriv
  · exact lowerError_critical K

end Legendre.P2.Vaaler
