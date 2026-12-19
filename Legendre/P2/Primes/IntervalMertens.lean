import Legendre.P2.Ledger.Mertens
import Legendre.P2.Primes.IntegratedPsiBound
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Reciprocal sums on intervals above `2^25`

Abel summation against `ψ` isolates the endpoint error and an integral against
`ψ(t) - t`. Integration by parts with `integratedPsiError` bounds the latter by
a multiple of the integrable kernel `t^(-3/2)`. A second use of Abel summation,
now against `ψ - θ`, bounds the contribution from higher prime powers.
-/

namespace Legendre.P2.Primes.IntervalMertens

open Finset Real Chebyshev MeasureTheory Set
open ArithmeticFunction hiding log
open Legendre.ExplicitMertens (SchoenfeldPsi)
open intervalIntegral
open scoped Interval

/-- Endpoint error for the second partial summation of the Mangoldt sum. -/
noncomputable def B (t : ℝ) : ℝ := (log t ^ 2 / (8 * π) + 0.31) / (√t * log t)

private noncomputable def f (t : ℝ) : ℝ := 1 / (t * log t)
private noncomputable def g (t : ℝ) : ℝ := -(log t + 1) / (t * log t) ^ 2
private noncomputable def j (t : ℝ) : ℝ := (2 * log t ^ 2 + 3 * log t + 2) / (t ^ 3 * log t ^ 3)
private noncomputable def kernel (t : ℝ) : ℝ := t ^ (-(3 / 2) : ℝ)

private theorem f_deriv {t : ℝ} (ht : 1 < t) : HasDerivAt f (g t) t := by
  have ht0 : 0 < t := by linarith
  have hl := log_pos ht
  have hd := (hasDerivAt_id t).mul (hasDerivAt_log ht0.ne')
  convert hd.inv (mul_ne_zero ht0.ne' hl.ne') using 1
  · ext u
    simp [f, one_div]
  · simp [g, ht0.ne', id_eq]

private theorem g_deriv {t : ℝ} (ht : 1 < t) : HasDerivAt g (j t) t := by
  have ht0 : 0 < t := by linarith
  have hl := log_pos ht
  have hlog := hasDerivAt_log ht0.ne'
  have hd := ((hasDerivAt_id t).mul hlog).pow 2
  have hden : (id t * log t) ^ 2 ≠ 0 := pow_ne_zero _ (mul_ne_zero ht0.ne' hl.ne')
  convert ((hlog.add_const 1).neg.div hd hden) using 1
  · ext u
    rfl
  · unfold j
    simp only [id_eq, Pi.neg_apply, Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat]
    field_simp
    ring

private theorem j_cont {y x : ℝ} (hy : 1 < y) : ContinuousOn j (Set.Icc y x) := by
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hl := log_pos (hy.trans_le ht.1)
  have hlog := continuousAt_log ht0.ne'
  exact (((hlog.pow 2).const_mul 2 |>.add (hlog.const_mul 3)).add continuousAt_const).div
    ((continuousAt_id.pow 3).mul (hlog.pow 3))
    (mul_ne_zero (pow_ne_zero _ ht0.ne') (pow_ne_zero _ hl.ne')) |>.continuousWithinAt

private theorem log_ge {t : ℝ} (ht : (2 : ℝ) ^ 25 ≤ t) : 17 ≤ log t := by
  have h := log_le_log (by positivity : (0 : ℝ) < 2 ^ 25) ht
  rw [log_pow] at h
  norm_num at h
  linarith [log_two_gt_d9]

private theorem cutoff_pos {t : ℝ} (ht : (2 : ℝ) ^ 25 ≤ t) : 1 < t :=
  (by norm_num : (1 : ℝ) < 2 ^ 25).trans_le ht

private theorem pow_three_halves {t : ℝ} (ht : 0 < t) :
    t ^ (3 / 2 : ℝ) = t * √t := by
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, rpow_add ht, rpow_one, sqrt_eq_rpow]

private theorem kernel_eq {t : ℝ} (ht : 0 < t) : kernel t = 1 / (t * √t) := by
  rw [kernel, rpow_neg ht.le, pow_three_halves ht, one_div]

private theorem kernel_int {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    (∫ t in y..x, kernel t) = 2 * (1 / √y - 1 / √x) := by
  unfold kernel
  rw [integral_rpow (Or.inr ⟨by norm_num, by rw [uIcc_of_le hyx]; exact fun h => hy.not_ge h.1⟩)]
  rw [show (-(3 / 2) + 1 : ℝ) = -(1 / 2) by norm_num]
  rw [rpow_neg (hy.trans_le hyx).le, rpow_neg hy.le, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
  ring

private theorem kernel_integrable {y x : ℝ} (hy : 0 < y) (hyx : y ≤ x) :
    IntervalIntegrable kernel volume y x := by
  refine ContinuousOn.intervalIntegrable_of_Icc (u := kernel) hyx ?_
  intro t ht
  exact (continuousAt_rpow_const _ _ (Or.inl (hy.trans_le ht.1).ne')).continuousWithinAt

private theorem abel {y x : ℝ} (hy : 1 < y) (hyx : y ≤ x) (c : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊, f n * c n) =
      f x * (∑ n ∈ Finset.Icc 0 ⌊x⌋₊, c n) - f y * (∑ n ∈ Finset.Icc 0 ⌊y⌋₊, c n) -
        ∫ t in y..x, g t * (∑ n ∈ Finset.Icc 0 ⌊t⌋₊, c n) := by
  have hd : ∀ t ∈ Set.Icc y x, HasDerivAt f (g t) t := fun t ht => f_deriv (hy.trans_le ht.1)
  have hg : ContinuousOn g (Set.Icc y x) :=
    fun t ht => (g_deriv (hy.trans_le ht.1)).continuousAt.continuousWithinAt
  have hi : IntegrableOn (deriv f) (Set.Icc y x) :=
    hg.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
  rw [sum_mul_eq_sub_sub_integral_mul c (by linarith) hyx
    (fun t ht => (hd t ht).differentiableAt) hi]
  congr 1
  rw [integral_of_le hyx]
  exact setIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [(hd t ⟨ht.1.le, ht.2⟩).deriv]

private theorem error_integrable (a b : ℝ) :
    IntervalIntegrable (fun t => ψ t - t) volume a b :=
  psi_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable _ _)

private theorem error_right {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt integratedPsiError (ψ t - t) (Set.Ioi t) t := by
  have hp : ContinuousWithinAt ψ (Set.Ioi t) t := by
    refine (continuousWithinAt_const (b := ψ t)).congr_of_eventuallyEq ?_ rfl
    · filter_upwards [self_mem_nhdsWithin (s := Set.Ioi t),
        nhdsWithin_le_nhds (Iio_mem_nhds (Nat.lt_floor_add_one t))] with u hu hu'
      have hut : t < u := hu
      have he : ⌊u⌋₊ = ⌊t⌋₊ :=
        (Nat.floor_eq_iff (ht.trans hut.le)).mpr ⟨(Nat.floor_le ht).trans hut.le, hu'⟩
      simp only [psi_eq_sum_Icc, he]
  refine (integral_hasDerivWithinAt_right (s := Set.Ici t) (t := Set.Ioi t)
    (error_integrable 0 t)
    (psi_mono.measurable.sub continuous_id.measurable).stronglyMeasurable.stronglyMeasurableAtFilter
    (hp.sub continuousWithinAt_id)).mono Ioi_subset_Ici_self

private theorem error_cont : Continuous integratedPsiError :=
  continuous_primitive (fun a b => error_integrable a b) 0

private theorem twice_abel {y x : ℝ} (hy : 1 < y) (hyx : y ≤ x) :
    (∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊, f n * Λ n) - (log (log x) - log (log y)) =
      (f x * (ψ x - x) - f y * (ψ y - y)) -
      (g x * integratedPsiError x - g y * integratedPsiError y) +
      ∫ t in y..x, j t * integratedPsiError t := by
  have ht1 : ∀ t ∈ [[y, x]], 1 < t := by rw [uIcc_of_le hyx]; exact fun t ht => hy.trans_le ht.1
  have hgc : ContinuousOn g [[y, x]] :=
    fun t ht => (g_deriv (ht1 t ht)).continuousAt.continuousWithinAt
  have hf : IntervalIntegrable f volume y x :=
    (show ContinuousOn f [[y, x]] from
      fun t ht => (f_deriv (ht1 t ht)).continuousAt.continuousWithinAt).intervalIntegrable
  have hg : IntervalIntegrable g volume y x := hgc.intervalIntegrable
  have hgt : IntervalIntegrable (fun t => g t * t) volume y x :=
    hg.mul_continuousOn continuous_id.continuousOn
  have hab := abel hy hyx (fun n => (Λ n : ℝ))
  simp only [← psi_eq_sum_Icc] at hab
  have hll : (∫ t in y..x, f t) = log (log x) - log (log y) := by
    refine integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => log (log t)) (fun t ht => ?_) hf
    have ht0 : 0 < t := by linarith [ht1 t ht]
    have hl := log_pos (ht1 t ht)
    convert (hasDerivAt_log ht0.ne').log hl.ne' using 1
    unfold f
    field_simp
  have hlinear : (∫ t in y..x, g t * t) = x * f x - y * f y -
      (log (log x) - log (log y)) := by
    have h := integral_deriv_mul_eq_sub
      (fun t ht => f_deriv (ht1 t ht)) (fun t _ => hasDerivAt_id t)
      hg (continuous_const.intervalIntegrable _ _)
    simp only [id_eq, mul_one] at h
    rw [intervalIntegral.integral_add hgt hf, hll] at h
    linarith
  have hsplit :
      (∫ t in y..x, g t * ψ t) =
        (∫ t in y..x, g t * (ψ t - t)) + ∫ t in y..x, g t * t := by
    rw [← intervalIntegral.integral_add ((error_integrable y x).continuousOn_mul hgc) hgt]
    congr 1
    ext t
    ring
  have hparts := integral_mul_deriv_eq_deriv_mul_of_hasDeriv_right hgc error_cont.continuousOn
    (fun t ht => (g_deriv (ht1 t (Ioo_subset_Icc_self ht))).hasDerivWithinAt)
    (fun t ht => error_right (by linarith [ht1 t (Ioo_subset_Icc_self ht)]))
    ((j_cont hy).intervalIntegrable_of_Icc hyx) (error_integrable y x)
  rw [hab, hsplit, hlinear, hparts]
  ring

private theorem point_error (hS : SchoenfeldPsi) {t : ℝ} (ht : (2 : ℝ) ^ 25 ≤ t) :
    |f t * (ψ t - t)| ≤ log t / (8 * π * √t) := by
  have ht0 : 0 < t := by linarith [cutoff_pos ht]
  have hs := sqrt_pos.mpr ht0
  have hl := log_pos (cutoff_pos ht)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ f t by unfold f; positivity)]
  calc
    _ ≤ f t * (√t * log t ^ 2 / (8 * π)) :=
      mul_le_mul_of_nonneg_left (hS t ((by norm_num : (73.2 : ℝ) ≤ 2 ^ 25).trans ht)).le
        (by unfold f; positivity)
    _ = _ := by
      unfold f
      have hst := sq_sqrt ht0.le
      generalize log t = L at *
      generalize √t = s at *
      subst t
      field_simp

private theorem primitive_point_error (hR : IntegratedPsiBound) {t : ℝ}
    (ht : (2 : ℝ) ^ 25 ≤ t) :
    |g t * integratedPsiError t| ≤ 0.06 / (√t * log t) := by
  have ht0 : 0 < t := by linarith [cutoff_pos ht]
  have hl := log_pos (cutoff_pos ht)
  have hs := sqrt_pos.mpr ht0
  rw [abs_mul, show |g t| = (log t + 1) / (t * log t) ^ 2 by
    unfold g
    rw [neg_div, abs_neg, abs_of_nonneg (by positivity)] ]
  calc
    _ ≤ (log t + 1) / (t * log t) ^ 2 * (0.052 * (t * √t)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [pow_three_halves ht0] using hR t ht
    _ = (0.052 * (1 + 1 / log t)) / (√t * log t) := by
      have hst := sq_sqrt ht0.le
      generalize log t = L at *
      generalize √t = s at *
      subst t
      field_simp
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have h : 1 / log t ≤ 1 / 17 := one_div_le_one_div_of_le (by norm_num) (log_ge ht)
      linarith

private theorem primitive_integrand (hR : IntegratedPsiBound) {y t : ℝ}
    (hy : (2 : ℝ) ^ 25 ≤ y) (hyt : y ≤ t) :
    |j t * integratedPsiError t| ≤ (0.12 / log y) * kernel t := by
  have ht := hy.trans hyt
  have hy0 : 0 < y := by linarith [cutoff_pos hy]
  have ht0 := hy0.trans_le hyt
  have hl := log_pos (cutoff_pos ht)
  have hly := log_pos (cutoff_pos hy)
  have hs := sqrt_pos.mpr ht0
  rw [abs_mul, abs_of_nonneg (show 0 ≤ j t by unfold j; positivity)]
  calc
    _ ≤ j t * (0.052 * (t * √t)) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold j; positivity)
      simpa only [pow_three_halves ht0] using hR t ht
    _ = (0.052 * (2 + 3 / log t + 2 / log t ^ 2) / log t) * kernel t := by
      rw [kernel_eq ht0]
      unfold j
      have hst := sq_sqrt ht0.le
      generalize log t = L at *
      generalize √t = s at *
      subst t
      field_simp
    _ ≤ _ := by
      have h1 : 1 / log t ≤ 1 / 17 := one_div_le_one_div_of_le (by norm_num) (log_ge ht)
      have h2 : 2 / log t ^ 2 ≤ 2 / 17 ^ 2 := by
        gcongr
        exact log_ge ht
      have h3 : 3 / log t ≤ 3 / 17 := by gcongr; exact log_ge ht
      have h4 : 0.052 * (2 + 3 / log t + 2 / log t ^ 2) ≤ 0.12 := by linarith
      apply mul_le_mul_of_nonneg_right _ (by unfold kernel; positivity)
      exact (div_le_div_of_nonneg_right h4 hl.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hly (log_le_log hy0 hyt))

private theorem primitive_integral_error (hR : IntegratedPsiBound) {y x : ℝ}
    (hy : (2 : ℝ) ^ 25 ≤ y) (hyx : y ≤ x) :
    |∫ t in y..x, j t * integratedPsiError t| ≤ 0.24 / (√y * log y) := by
  have hy0 : 0 < y := by linarith [cutoff_pos hy]
  have hly := log_pos (cutoff_pos hy)
  have hi : IntervalIntegrable (fun t => j t * integratedPsiError t) volume y x :=
    ((j_cont (cutoff_pos hy)).mul error_cont.continuousOn).intervalIntegrable_of_Icc hyx
  calc
    _ ≤ ∫ t in y..x, |j t * integratedPsiError t| := abs_integral_le_integral_abs hyx
    _ ≤ ∫ t in y..x, (0.12 / log y) * kernel t :=
      integral_mono_on hyx hi.abs ((kernel_integrable hy0 hyx).const_mul _)
        (fun t ht => primitive_integrand hR hy ht.1)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul, kernel_int hy0 hyx, mul_sub, mul_sub,
        show (0.12 / log y) * (2 * (1 / √y)) = 0.24 / (√y * log y) by
          field_simp
          norm_num]
      exact sub_le_self _ (by positivity)

private theorem mangoldt_summand (n : ℕ) :
    (Λ n : ℝ) / (n * log n) = f n * Λ n := by
  simp only [f, div_eq_inv_mul, mul_one]

/-- Two-sided bound for the Mangoldt reciprocal sum over real endpoints. -/
theorem mangoldt_interval (hS : SchoenfeldPsi) (hR : IntegratedPsiBound) {y x : ℝ}
    (hy : 2 ^ 25 ≤ y) (hyx : y ≤ x) :
    |(∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊, (Λ n : ℝ) / (n * log n)) -
      (log (log x) - log (log y))| ≤ B y + B x := by
  have hs : ∀ t : ℝ, 2 ^ 25 ≤ t →
      log t / (8 * π * √t) + 0.30 / (√t * log t) ≤ B t := by
    intro t ht
    have ht0 : 0 < t := by linarith [cutoff_pos ht]
    have hl := log_pos (cutoff_pos ht)
    have hs := sqrt_pos.mpr ht0
    unfold B
    rw [show log t / (8 * π * √t) = (log t ^ 2 / (8 * π)) / (√t * log t) by field_simp]
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have hx := hy.trans hyx
  simp only [mangoldt_summand]
  rw [twice_abel (cutoff_pos hy) hyx]
  have h₁ := abs_add_le (f x * (ψ x - x) - f y * (ψ y - y) -
    (g x * integratedPsiError x - g y * integratedPsiError y))
    (∫ t in y..x, j t * integratedPsiError t)
  have h₂ := abs_sub (f x * (ψ x - x) - f y * (ψ y - y))
    (g x * integratedPsiError x - g y * integratedPsiError y)
  have h₃ := abs_sub (f x * (ψ x - x)) (f y * (ψ y - y))
  have h₄ := abs_sub (g x * integratedPsiError x) (g y * integratedPsiError y)
  have hsum (t : ℝ) :
      0.06 / (√t * log t) + 0.24 / (√t * log t) = 0.30 / (√t * log t) := by
    rw [← add_div]
    norm_num
  have hn : 0 ≤ 0.24 / (√x * log x) := by
    have := log_pos (cutoff_pos hx)
    positivity
  linarith only [h₁, h₂, h₃, h₄, hn, hsum y, hsum x, point_error hS hy, point_error hS hx,
    primitive_point_error hR hy, primitive_point_error hR hx, primitive_integral_error hR hy hyx,
    hs y hy, hs x hx]

private theorem psi_le_seven_sixths (hS : SchoenfeldPsi) {t : ℝ} (ht : 73.2 ≤ t) :
    ψ t ≤ (7 / 6) * t := by
  have ht0 : 0 < t := by linarith
  have hl : 0 ≤ log t := log_nonneg (by linarith)
  have hs := sqrt_pos.mpr ht0
  have hq := quadratic_le_exp_of_nonneg (show 0 ≤ log t / 4 by positivity)
  have he : log t / 2 ≤ exp (log t / 4) := by
    nlinarith [sq_nonneg (log t / 4 - 1)]
  have heq : exp (log t / 4) ^ 2 = √t := by
    rw [pow_two, ← exp_add, sqrt_eq_rpow, rpow_def_of_pos ht0]
    congr 1
    ring
  have hlog : log t ^ 2 ≤ 4 * √t := by
    have := (sq_le_sq₀ (show 0 ≤ log t / 2 by positivity) (exp_pos _).le).mpr he
    rw [heq] at this
    linarith
  have hbound : √t * log t ^ 2 / (8 * π) ≤ t / 6 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hmul : √t * log t ^ 2 ≤ 4 * t := calc
      _ ≤ √t * (4 * √t) := mul_le_mul_of_nonneg_left hlog hs.le
      _ = 4 * (√t * √t) := by ring
      _ = _ := by rw [mul_self_sqrt ht0.le]
    nlinarith [mul_nonneg (sub_nonneg.mpr pi_gt_three.le) ht0.le]
  linarith [(abs_lt.mp (hS t ht)).2]

private theorem psi_sub_theta_bound (hS : SchoenfeldPsi) {t : ℝ} (ht : (2 : ℝ) ^ 25 ≤ t) :
    ψ t - θ t ≤ (4 / 3) * √t := by
  have ht1 := cutoff_pos ht
  have ht0 := zero_lt_one.trans ht1
  have h24 : (2 : ℝ) ^ 24 ≤ t := (by norm_num : (2 : ℝ) ^ 24 ≤ 2 ^ 25).trans ht
  have root_lower (r : ℝ) (hr : (1 / 3 : ℝ) ≤ r) : (256 : ℝ) ≤ t ^ r := by
    calc
      _ = ((2 : ℝ) ^ 24) ^ (1 / 3 : ℝ) := by
        rw [← rpow_natCast (2 : ℝ) 24, ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          show ((24 : ℕ) : ℝ) * (1 / 3) = ((8 : ℕ) : ℝ) by norm_num, rpow_natCast]
        norm_num
      _ ≤ t ^ (1 / 3 : ℝ) := rpow_le_rpow (by positivity) h24 (by norm_num)
      _ ≤ _ := rpow_le_rpow_of_exponent_le ht1.le hr
  have h3 : t ^ (3 : ℝ)⁻¹ ≤ √t / 16 := by
    have h := rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 2 ^ 24) h24
      (by norm_num : -(1 / 6 : ℝ) ≤ 0)
    have e : ((2 : ℝ) ^ 24) ^ (-(1 / 6) : ℝ) = 1 / 16 := by
      rw [rpow_neg (by positivity), ← rpow_natCast (2 : ℝ) 24,
        ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((24 : ℕ) : ℝ) * (1 / 6) = ((4 : ℕ) : ℝ) by norm_num, rpow_natCast]
      norm_num
    rw [e] at h
    rw [show (3 : ℝ)⁻¹ = 1 / 2 + -(1 / 6) by norm_num, rpow_add ht0, ← sqrt_eq_rpow]
    simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left h (sqrt_nonneg _)
  have h5 : t ^ (5 : ℝ)⁻¹ ≤ √t / 128 := by
    have h := rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 2 ^ 24) h24
      (by norm_num : -(7 / 24 : ℝ) ≤ 0)
    have e : ((2 : ℝ) ^ 24) ^ (-(7 / 24) : ℝ) = 1 / 128 := by
      rw [rpow_neg (by positivity), ← rpow_natCast (2 : ℝ) 24,
        ← rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((24 : ℕ) : ℝ) * (7 / 24) = ((7 : ℕ) : ℝ) by norm_num, rpow_natCast]
      norm_num
    rw [e] at h
    calc
      _ ≤ t ^ (1 / 2 + -(7 / 24) : ℝ) := rpow_le_rpow_of_exponent_le ht1.le (by norm_num)
      _ ≤ _ := by
        rw [rpow_add ht0, ← sqrt_eq_rpow]
        simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left h (sqrt_nonneg _)
  have hψ2 := psi_le_seven_sixths hS ((by norm_num : (73.2 : ℝ) ≤ 256).trans
    (root_lower ((2 : ℝ)⁻¹) (by norm_num)))
  have hψ3 := psi_le_seven_sixths hS ((by norm_num : (73.2 : ℝ) ≤ 256).trans
    (root_lower ((3 : ℝ)⁻¹) (by norm_num)))
  have h4 : log (4 : ℝ) + 4 ≤ 6 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have hn : 0 ≤ t ^ (5 : ℝ)⁻¹ := by positivity
  have hψ5 := (psi_le_const_mul_self hn).trans (mul_le_mul_of_nonneg_right h4 hn)
  have h := psi_sub_theta_le_psi_add_psi_add_psi t
  simp only [← one_div, ← sqrt_eq_rpow] at h hψ2
  linarith [sqrt_nonneg t]

private noncomputable def powerWeight (n : ℕ) : ℝ := if n.Prime then 0 else Λ n

private theorem sum_powerWeight (t : ℝ) :
    ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, powerWeight n = ψ t - θ t := by
  rw [psi_eq_sum_Icc, theta_eq_sum_Icc, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime <;> simp [powerWeight, hp, vonMangoldt_apply_prime]

private theorem power_integrand (hS : SchoenfeldPsi) {y t : ℝ}
    (hy : (2 : ℝ) ^ 25 ≤ y) (hyt : y ≤ t) :
    -(g t * (ψ t - θ t)) ≤ (1.5 / log y) * kernel t := by
  have ht := hy.trans hyt
  have ht0 : 0 < t := by linarith [cutoff_pos ht]
  have hl := log_pos (cutoff_pos ht)
  have hly := log_pos (cutoff_pos hy)
  have hs := sqrt_pos.mpr ht0
  unfold g
  rw [neg_div, neg_mul, neg_neg]
  calc
    _ ≤ (log t + 1) / (t * log t) ^ 2 * ((4 / 3) * √t) :=
      mul_le_mul_of_nonneg_left (psi_sub_theta_bound hS ht) (by positivity)
    _ = ((4 / 3) * (1 + 1 / log t) / log t) * kernel t := by
      rw [kernel_eq ht0]
      have hst := sq_sqrt ht0.le
      generalize log t = L at *
      generalize √t = s at *
      subst t
      field_simp
    _ ≤ _ := by
      have h1 : 1 / log t ≤ 1 / 17 := one_div_le_one_div_of_le (by norm_num) (log_ge ht)
      have h2 : (4 / 3 : ℝ) * (1 + 1 / log t) ≤ 1.5 := by linarith
      apply mul_le_mul_of_nonneg_right _ (by unfold kernel; positivity)
      exact (div_le_div_of_nonneg_right h2 hl.le).trans
        (div_le_div_of_nonneg_left (by norm_num) hly
          (log_le_log (zero_lt_one.trans (cutoff_pos hy)) hyt))

private theorem power_sum_bound (hS : SchoenfeldPsi) {y x : ℝ}
    (hy : 2 ^ 25 ≤ y) (hyx : y ≤ x) :
    ∑ n ∈ Finset.Ioc ⌊y⌋₊ ⌊x⌋₊, f n * powerWeight n ≤ 3 / (√y * log y) := by
  have hx := hy.trans hyx
  have hy0 : 0 < y := by linarith [cutoff_pos hy]
  have hx0 := hy0.trans_le hyx
  have hl := log_pos (cutoff_pos hx)
  have hly := log_pos (cutoff_pos hy)
  have hs := sqrt_pos.mpr hx0
  have hgc : ContinuousOn g [[y, x]] := by
    rw [uIcc_of_le hyx]
    exact fun t ht => (g_deriv ((cutoff_pos hy).trans_le ht.1)).continuousAt.continuousWithinAt
  have hp := (psi_mono.intervalIntegrable.sub theta_mono.intervalIntegrable :
    IntervalIntegrable (fun t => ψ t - θ t) volume y x).continuousOn_mul hgc
  have h := integral_mono_on hyx hp.neg ((kernel_integrable hy0 hyx).const_mul (1.5 / log y))
    (fun t ht => power_integrand hS hy ht.1)
  change (∫ t in y..x, -(g t * (ψ t - θ t))) ≤ ∫ t in y..x, (1.5 / log y) * kernel t at h
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
    kernel_int hy0 hyx, mul_sub, mul_sub] at h
  have htop : f x * (ψ x - θ x) ≤ (1.5 / log y) * (2 * (1 / √x)) := by
    calc
      _ ≤ f x * ((4 / 3) * √x) :=
        mul_le_mul_of_nonneg_left (psi_sub_theta_bound hS hx) (by unfold f; positivity)
      _ = ((4 / 3) / log x) * (1 / √x) := by
        unfold f
        have hst := sq_sqrt hx0.le
        generalize log x = L at *
        generalize √x = s at *
        subst x
        field_simp
      _ ≤ (3 / log y) * (1 / √x) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (div_le_div_of_nonneg_right (by norm_num) hl.le).trans
          (div_le_div_of_nonneg_left (by norm_num) hly (log_le_log hy0 hyx))
      _ = _ := by ring
  have hbot : 0 ≤ f y * (ψ y - θ y) := by
    unfold f
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (theta_le_psi _))
  rw [abel (cutoff_pos hy) hyx]
  simp only [sum_powerWeight]
  rw [show (1.5 / log y) * (2 * (1 / √y)) = 3 / (√y * log y) by
    field_simp
    norm_num] at h
  linarith

private theorem prime_split (y x : ℕ) :
    (∑ n ∈ Finset.Ioc y x, f n * Λ n) =
      (∑ q ∈ Ledger.primesBetween y x, 1 / (q : ℝ)) +
        ∑ n ∈ Finset.Ioc y x, f n * powerWeight n := by
  have he : Ledger.primesBetween y x = (Finset.Ioc y x).filter Nat.Prime := by
    ext n
    simp only [Ledger.primesBetween, Legendre.Rough.through, mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨⟨_, hn⟩, hp⟩, hy⟩
      exact ⟨⟨hy, hn⟩, hp⟩
    · rintro ⟨⟨hy, hn⟩, hp⟩
      exact ⟨⟨⟨by omega, hn⟩, hp⟩, hy⟩
  rw [he, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  by_cases hp : n.Prime
  · have hn : (1 : ℝ) < n := by exact_mod_cast hp.one_lt
    have hl := log_pos hn
    simp only [powerWeight, hp, ite_true, vonMangoldt_apply_prime hp, mul_zero, add_zero, f]
    field_simp
  · simp [powerWeight, hp]

private theorem nat_mangoldt_interval (hS : SchoenfeldPsi) (hR : IntegratedPsiBound)
    {y x : ℕ} (hy : 2 ^ 25 ≤ y) (hyx : y ≤ x) :
    |(∑ q ∈ Ledger.primesBetween y x, 1 / (q : ℝ)) +
      (∑ n ∈ Finset.Ioc y x, f n * powerWeight n) -
      (log (log x) - log (log y))| ≤ B y + B x := by
  have hy' : (2 : ℝ) ^ 25 ≤ y := by exact_mod_cast hy
  have hyx' : (y : ℝ) ≤ x := by exact_mod_cast hyx
  have h := mangoldt_interval hS hR hy' hyx'
  simp only [Nat.floor_natCast, mangoldt_summand, prime_split] at h
  exact h

/-- Upper bound for the ledger's prime reciprocal sum above `2^25`. -/
theorem recip_upper (hS : SchoenfeldPsi) (hR : IntegratedPsiBound) {y x : ℕ}
    (hy : 2 ^ 25 ≤ y) (hyx : y ≤ x) :
    ∑ q ∈ Ledger.primesBetween y x, 1 / (q : ℝ) ≤
      log (log x) - log (log y) + (B y + B x) := by
  have hnon : 0 ≤ ∑ n ∈ Finset.Ioc y x, f n * powerWeight n := by
    apply sum_nonneg
    intro n hn
    have hn1 : (1 : ℝ) < n := by
      exact_mod_cast (show 1 < n from (by omega : 1 ≤ y).trans_lt (Finset.mem_Ioc.mp hn).1)
    have := log_pos hn1
    apply mul_nonneg (by unfold f; positivity)
    unfold powerWeight
    split <;> simp
  linarith [(abs_le.mp (nat_mangoldt_interval hS hR hy hyx)).2]

/-- Lower bound for the ledger's prime reciprocal sum, with the prime-power tail removed. -/
theorem recip_lower (hS : SchoenfeldPsi) (hR : IntegratedPsiBound) {y x : ℕ}
    (hy : 2 ^ 25 ≤ y) (hyx : y ≤ x) :
    log (log x) - log (log y) - (B y + B x) - 3 / (√(y : ℝ) * log y) ≤
      ∑ q ∈ Ledger.primesBetween y x, 1 / (q : ℝ) := by
  have hy' : (2 : ℝ) ^ 25 ≤ y := by exact_mod_cast hy
  have hyx' : (y : ℝ) ≤ x := by exact_mod_cast hyx
  have h := power_sum_bound hS hy' hyx'
  rw [Nat.floor_natCast, Nat.floor_natCast] at h
  linarith [(abs_le.mp (nat_mangoldt_interval hS hR hy hyx)).1]

end Legendre.P2.Primes.IntervalMertens
