-- Adapted from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G20/SmoothSeries.lean
-- at commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- https://github.com/bernkastel299792458/legendre-almost-primes
import Legendre.P2.Fourier.Window
import Legendre.P2.Vaaler.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.NumberTheory.ZetaValues

/-! S8/CERT_S8 §1 and V7/window_notes. The second periodic Bernoulli
polynomial gives the integrated Fourier series at every pair of endpoints. -/

namespace Legendre.P2.Fourier
open Vaaler (saw)
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

private def primitive (x : ℝ) := (Int.fract x ^ 2 - Int.fract x + (6 : ℝ)⁻¹) / 2

private lemma saw_integrable_comp {g : ℝ → ℝ} (hg : Measurable g) (a b : ℝ) :
    IntervalIntegrable (fun t => saw (g t)) volume a b := by
  rw [intervalIntegrable_iff]
  apply Measure.integrableOn_of_bounded (M := 1) measure_Ioc_lt_top.ne
  · exact (hg.fract.sub measurable_const).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs, abs_le]
    have := Int.fract_nonneg (g t)
    have := Int.fract_lt_one (g t)
    unfold saw
    constructor <;> linarith

lemma intervalIntegrable_saw_shift (d X θ s : ℝ) :
    IntervalIntegrable (fun t => saw ((X+t)/d+θ)) volume 0 s := by
  apply saw_integrable_comp
  fun_prop

private lemma integral_saw (a b : ℝ) :
    (∫ x in a..b, saw x) = primitive b - primitive a := by
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right
  · have hc : Continuous (fun x : ℝ => (x ^ 2 - x + (6 : ℝ)⁻¹) / 2) := by fun_prop
    exact (hc.continuousOn.comp_fract'' (by norm_num)).continuousOn
  · intro x _
    let z := (⌊x⌋ : ℝ)
    have hf : (fun y : ℝ => ⌊y⌋) =ᶠ[𝓝[≥] x] (fun _ => ⌊x⌋) :=
      tendsto_pure.mp (tendsto_floor_right_pure_floor x)
    have he : primitive =ᶠ[𝓝[≥] x]
        (fun y => ((y-z)^2 - (y-z) + (6 : ℝ)⁻¹)/2) := by
      filter_upwards [hf] with y hy
      simp [primitive, Int.fract, hy, z]
    have h1 := (hasDerivAt_id x).sub_const z
    have h2 := ((((h1.pow 2).sub h1).add_const (6:ℝ)⁻¹).div_const 2).hasDerivWithinAt
        (s := Ici x)
    apply HasDerivWithinAt.mono _ (Ioi_subset_Ici_self)
    apply (h2.congr_of_eventuallyEq_of_mem he (by simp)).congr_deriv
    simp only [saw, Int.fract, z, id_eq]
    ring
  · exact saw_integrable_comp measurable_id _ _

private lemma primitive_series (x : ℝ) : HasSum
    (fun i : ℕ => Real.cos (2*Real.pi*(i+1:ℕ)*x) / (2*Real.pi^2*(i+1:ℕ)^2))
    (primitive x) := by
  have hx : Int.fract x ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have h := hasSum_one_div_nat_pow_mul_cos (k := 1) (by decide) hx
  have hB : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval (Int.fract x) =
      Int.fract x ^ 2 - Int.fract x + (6:ℝ)⁻¹ := bernoulliFun_two _
  norm_num [Nat.factorial, hB] at h
  have hc (n : ℕ) : Real.cos (2*Real.pi*n*Int.fract x) = Real.cos (2*Real.pi*n*x) := by
    convert Real.cos_sub_int_mul_two_pi (2*Real.pi*n*x) ((n:ℤ)*⌊x⌋) using 2
    push_cast
    unfold Int.fract
    ring
  simp_rw [hc] at h
  have hs : HasSum (fun n : ℕ => Real.cos (2*Real.pi*n*x)/(2*Real.pi^2*n^2))
      (primitive x) := by
    convert h.div_const (2*Real.pi^2) using 1
    · ext n
      ring
    · unfold primitive
      field_simp [Real.pi_ne_zero]
  simpa using (hasSum_nat_add_iff' 1).2 hs

theorem hasSum_saw_shift (d X θ s : ℝ) (hd : 0 < d) : HasSum
    (fun i : ℕ => -(∫ t in (0:ℝ)..s, Real.sin (2*Real.pi*(i+1:ℕ)*((X+t)/d+θ))) /
      (Real.pi*(i+1:ℕ)))
    (∫ t in (0:ℝ)..s, saw ((X+t)/d+θ)) := by
  let a := X/d+θ
  let b := (X+s)/d+θ
  have aff (f : ℝ → ℝ) : (∫ t in (0:ℝ)..s, f ((X+t)/d+θ)) = d * ∫ t in a..b, f t := by
    simp_rw [show ∀ t : ℝ, (X+t)/d+θ = t/d + a by intro; dsimp [a]; ring]
    rw [intervalIntegral.integral_comp_div_add _ hd.ne']
    simp only [zero_div, zero_add, smul_eq_mul]
    congr 2
    dsimp [a, b]
    ring
  rw [aff saw, integral_saw]
  convert ((primitive_series b).sub (primitive_series a)).mul_left d using 1
  ext i
  change -(∫ t in (0:ℝ)..s, (fun y => Real.sin (2*Real.pi*(i+1:ℕ)*y)) ((X+t)/d+θ)) / _ = _
  rw [aff (fun y => Real.sin (2*Real.pi*(i+1:ℕ)*y))]
  have hp : (2*Real.pi*(i+1:ℕ) : ℝ) ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left Real.sin hp, integral_sin]
  simp only [smul_eq_mul]
  field_simp [Real.pi_ne_zero]
  ring

end
end Legendre.P2.Fourier
