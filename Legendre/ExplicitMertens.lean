import Legendre.Rough
import Mathlib.NumberTheory.AbelSummation
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# An explicit Mertens product from a bound for ψ

Assume `|ψ(t) − t| < √t (log t)² / (8π)` for `t ≥ 73.2` (Schoenfeld's bound).
Abel summation of `Λ(n)/(n log n)` against `ψ` gives, for `y ≥ 65536` and
`x ≥ y`, the upper bound `log log x − log log y + E(y)` with
`E(y) = (3 log y + 6)/(8π√y)`. The prime terms of that sum are `1/q`, and
`−log(1 − 1/q) ≤ 1/q + 1/(q(q−1))`, so

  `∏_{y < q ≤ x} (1 − 1/q) ≥ (log y / log x) · (1 − E(y) − 1/y)`.
-/

namespace Legendre.ExplicitMertens
open Finset Real Chebyshev MeasureTheory Legendre.Rough
open ArithmeticFunction hiding log

/-- Schoenfeld's bound for `ψ`, in the form proved from the Riemann hypothesis. -/
def SchoenfeldPsi : Prop :=
  ∀ x : ℝ, 73.2 ≤ x → |ψ x - x| < √x * log x ^ 2 / (8 * π)

/-- The error of the Mertens product above `y`. -/
noncomputable def err (y : ℝ) : ℝ := (3 * log y + 6) / (8 * π * √y)

private noncomputable def f (t : ℝ) : ℝ := (t * log t)⁻¹

private noncomputable def H (t : ℝ) : ℝ :=
  log (log t) - (log t)⁻¹ - (2 * log t + 6) / (8 * π * √t)

private noncomputable def g (t : ℝ) : ℝ :=
  (log t + 1) / (t * log t) ^ 2 * (t + √t * log t ^ 2 / (8 * π))

private theorem f_deriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt f (-(log t + 1) / (t * log t) ^ 2) t := by
  have hl : 0 < log t := log_pos ht
  have ht0 : t ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t => t * log t) (1 * log t + t * t⁻¹) t :=
    (hasDerivAt_id t).mul (hasDerivAt_log ht0)
  have h2 := h1.inv (by positivity)
  convert h2 using 1
  · funext s; simp [f]
  · field_simp

private theorem H_deriv {t : ℝ} (ht : 1 < t) : HasDerivAt H (g t) t := by
  have hl : 0 < log t := log_pos ht
  have ht0 : 0 < t := by linarith
  have hs : 0 < √t := sqrt_pos.mpr ht0
  have hlog : HasDerivAt log t⁻¹ t := hasDerivAt_log ht0.ne'
  have hll : HasDerivAt (fun t => log (log t)) (t⁻¹ / log t) t := hlog.log hl.ne'
  have hinv : HasDerivAt (fun t => (log t)⁻¹) (-(t⁻¹) / log t ^ 2) t := hlog.inv hl.ne'
  have hsq : HasDerivAt (fun t => √t) (1 / (2 * √t)) t := hasDerivAt_sqrt ht0.ne'
  have hnum : HasDerivAt (fun t => 2 * log t + 6) (2 * t⁻¹) t := by
    simpa using (hlog.const_mul 2).add_const 6
  have hden : HasDerivAt (fun t => 8 * π * √t) (8 * π * (1 / (2 * √t))) t := hsq.const_mul _
  have hq := hnum.div hden (by positivity)
  have hH := (hll.sub hinv).sub hq
  convert hH using 1
  · funext s; simp only [H, Pi.sub_apply, Pi.div_apply]
  have hst : t = √t * √t := (mul_self_sqrt ht0.le).symm
  unfold g
  generalize log t = L at *
  generalize √t = s at *
  subst hst
  field_simp
  ring

private theorem g_cont {y x : ℝ} (hy : 1 < y) : ContinuousOn g (Set.Icc y x) := by
  intro t ht
  have ht1 : 1 < t := lt_of_lt_of_le hy ht.1
  have hl : 0 < log t := log_pos ht1
  have ht0 : t ≠ 0 := by linarith
  have hc : ContinuousAt log t := continuousAt_log ht0
  refine ContinuousAt.continuousWithinAt ?_
  unfold g
  refine ContinuousAt.mul ?_ ?_
  · refine ContinuousAt.div (hc.add continuousAt_const) ((continuousAt_id.mul hc).pow 2) ?_
    positivity
  · exact continuousAt_id.add (((continuous_sqrt.continuousAt).mul (hc.pow 2)).div_const _)

/-- Abel summation of `Λ(n)/(n log n)` above `y` against Schoenfeld's bound. -/
theorem vonMangoldt_tail (hS : SchoenfeldPsi) {y x : ℝ} (hy : 65536 ≤ y) (hyx : y ≤ x) :
    ∑ n ∈ Ioc ⌊y⌋₊ ⌊x⌋₊, f n * (Λ n : ℝ) ≤ log (log x) - log (log y) + err y := by
  have hy1 : 1 < y := by linarith
  have hderiv : ∀ t ∈ Set.Icc y x, deriv f t = -(log t + 1) / (t * log t) ^ 2 :=
    fun t ht => (f_deriv (lt_of_lt_of_le hy1 ht.1)).deriv
  have hcont : ContinuousOn (fun t => -(log t + 1) / (t * log t) ^ 2) (Set.Icc y x) := by
    intro t ht
    have ht1 : 1 < t := lt_of_lt_of_le hy1 ht.1
    have hl : 0 < log t := log_pos ht1
    have hc : ContinuousAt log t := continuousAt_log (by linarith)
    refine ContinuousAt.continuousWithinAt (ContinuousAt.div ?_ ?_ (by positivity))
    · exact (hc.add continuousAt_const).neg
    · exact (continuousAt_id.mul hc).pow 2
  have hint : IntegrableOn (deriv f) (Set.Icc y x) :=
    (hcont.integrableOn_Icc).congr_fun (fun t ht => (hderiv t ht).symm) measurableSet_Icc
  have abel := sum_mul_eq_sub_sub_integral_mul (c := fun n => (Λ n : ℝ)) (f := f)
    (by linarith) hyx (fun t ht => (f_deriv (lt_of_lt_of_le hy1 ht.1)).differentiableAt) hint
  simp only [← psi_eq_sum_Icc] at abel
  rw [abel]
  -- the integrand against ψ is at most g
  have hprod : IntegrableOn (fun t => deriv f t * ψ t) (Set.Ioc y x) := by
    have := integrableOn_mul_sum_Icc (c := fun n => (Λ n : ℝ)) (m := 0) (by linarith : (0:ℝ) ≤ y)
      hint
    simp only [← psi_eq_sum_Icc] at this
    exact this.mono_set Set.Ioc_subset_Icc_self
  have hgint : IntegrableOn g (Set.Ioc y x) :=
    ((g_cont hy1).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hmono : ∫ t in Set.Ioc y x, -(deriv f t * ψ t) ≤ ∫ t in Set.Ioc y x, g t := by
    refine setIntegral_mono_on hprod.neg hgint measurableSet_Ioc fun t ht => ?_
    have ht1 : 1 < t := lt_of_lt_of_le hy1 ht.1.le
    have hpsi := (abs_lt.mp (hS t (by linarith [ht.1]))).2
    rw [hderiv t (Set.Ioc_subset_Icc_self ht)]
    have hl : 0 < log t := log_pos ht1
    have hpos : 0 ≤ (log t + 1) / (t * log t) ^ 2 := by positivity
    unfold g
    have := mul_le_mul_of_nonneg_left (by linarith : ψ t ≤ t + √t * log t ^ 2 / (8 * π)) hpos
    have e : -(-(log t + 1) / (t * log t) ^ 2 * ψ t) = (log t + 1) / (t * log t) ^ 2 * ψ t := by
      ring
    linarith
  have hFTC : ∫ t in Set.Ioc y x, g t = H x - H y := by
    rw [← intervalIntegral.integral_of_le hyx]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_)
      ((g_cont hy1).intervalIntegrable_of_Icc hyx)
    rw [Set.uIcc_of_le hyx] at ht
    exact H_deriv (lt_of_lt_of_le hy1 ht.1)
  have hneg : -∫ t in Set.Ioc y x, deriv f t * ψ t = ∫ t in Set.Ioc y x, -(deriv f t * ψ t) :=
    (integral_neg _).symm
  -- boundary terms
  have hx1 : 1 < x := by linarith
  have hpx := (abs_lt.mp (hS x (by linarith))).2
  have hpy := (abs_lt.mp (hS y (by linarith))).1
  have hfx : 0 ≤ f x := by unfold f; have := log_pos hx1; positivity
  have hfy : 0 ≤ f y := by unfold f; have := log_pos hy1; positivity
  have bx : f x * ψ x ≤ (log x)⁻¹ + log x / (8 * π * √x) := by
    have hl : 0 < log x := log_pos hx1
    have hs : 0 < √x := sqrt_pos.mpr (by linarith)
    have hst : √x * √x = x := mul_self_sqrt (by linarith)
    calc f x * ψ x ≤ f x * (x + √x * log x ^ 2 / (8 * π)) :=
          mul_le_mul_of_nonneg_left (by linarith) hfx
      _ = _ := by
        unfold f
        generalize log x = L at *
        generalize √x = s at *
        subst hst
        field_simp
  have byy : (log y)⁻¹ - log y / (8 * π * √y) ≤ f y * ψ y := by
    have hl : 0 < log y := log_pos hy1
    have hs : 0 < √y := sqrt_pos.mpr (by linarith)
    have hst : √y * √y = y := mul_self_sqrt (by linarith)
    calc (log y)⁻¹ - log y / (8 * π * √y) = f y * (y - √y * log y ^ 2 / (8 * π)) := by
          unfold f
          generalize log y = L at *
          generalize √y = s at *
          subst hst
          field_simp
      _ ≤ f y * ψ y := mul_le_mul_of_nonneg_left (by linarith) hfy
  have hxs : 0 ≤ (log x + 6) / (8 * π * √x) := by
    have := log_pos hx1; positivity
  unfold H at hFTC
  unfold err
  have e1 : (2 * log x + 6) / (8 * π * √x) = log x / (8 * π * √x) + (log x + 6) / (8 * π * √x) := by
    rw [← add_div]; ring_nf
  have e2 : (3 * log y + 6) / (8 * π * √y) = log y / (8 * π * √y) + (2 * log y + 6) / (8 * π * √y) := by
    rw [← add_div]; ring_nf
  linarith

private theorem telescope {y : ℕ} (hy : 1 ≤ y) :
    ∀ x, y ≤ x → ∑ n ∈ Ioc y x, 1 / ((n:ℝ) * (n - 1)) = 1 / y - 1 / x := by
  intro x hx
  induction x, hx using Nat.le_induction with
  | base => simp
  | succ x hx ih =>
    rw [sum_Ioc_succ_top hx, ih]
    have h1 : (1:ℝ) ≤ x := by exact_mod_cast hy.trans hx
    have hy1 : (1:ℝ) ≤ y := by exact_mod_cast hy
    push_cast
    rw [show (x:ℝ) + 1 - 1 = x by ring]
    field_simp
    ring

private theorem log_step {q : ℕ} (hq : 2 ≤ q) :
    -(1 / (q:ℝ) + 1 / ((q:ℝ) * (q - 1))) ≤ log (1 - 1 / (q:ℝ)) := by
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hpos : 0 < 1 - 1 / (q:ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have := one_sub_inv_le_log_of_pos hpos
  have e : 1 - (1 - 1 / (q:ℝ))⁻¹ = -(1 / (q:ℝ) + 1 / ((q:ℝ) * (q - 1))) := by
    have : (q:ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- **Explicit Mertens product.** Under Schoenfeld's bound, for `65536 ≤ y ≤ x`,
`∏_{y < q ≤ x} (1 − 1/q) ≥ (log y / log x)(1 − E(y) − 1/y)`. -/
theorem density_lower (hS : SchoenfeldPsi) {y x : ℕ} (hy : 65536 ≤ y) (hyx : y ≤ x) :
    log y / log x * (1 - err y - 1 / y) ≤ ((density ((through x).filter (y < ·)) : ℚ) : ℝ) := by
  set T := (through x).filter (y < ·) with hT
  have hy' : (65536:ℝ) ≤ y := by exact_mod_cast hy
  have hyx' : (y:ℝ) ≤ x := by exact_mod_cast hyx
  have hTsub : T ⊆ Ioc y x := by
    intro q hq
    simp only [hT, through, mem_filter, mem_Ioc] at hq ⊢
    omega
  have hTp : ∀ q ∈ T, q.Prime := fun q hq => (mem_filter.mp (mem_filter.mp hq).1).2
  have hT2 : ∀ q ∈ T, (2:ℝ) ≤ q := fun q hq => by exact_mod_cast (hTp q hq).two_le
  -- prime reciprocals are terms of the von Mangoldt sum
  have hrec : ∑ q ∈ T, 1 / (q:ℝ) ≤ log (log x) - log (log y) + err y := by
    have htail := vonMangoldt_tail hS hy' hyx'
    rw [Nat.floor_natCast, Nat.floor_natCast] at htail
    refine le_trans ?_ htail
    have he : ∑ q ∈ T, 1 / (q:ℝ) = ∑ q ∈ T, f q * (Λ q : ℝ) := by
      refine sum_congr rfl fun q hq => ?_
      rw [vonMangoldt_apply_prime (hTp q hq)]
      have hl : 0 < log (q:ℝ) := log_pos (by linarith [hT2 q hq])
      have : (q:ℝ) ≠ 0 := by linarith [hT2 q hq]
      unfold f; field_simp
    rw [he]
    refine sum_le_sum_of_subset_of_nonneg hTsub fun n hn _ => ?_
    have hn1 : (1:ℝ) < n := by
      have := (mem_Ioc.mp hn).1
      have : (65536:ℝ) < n := by exact_mod_cast (lt_of_le_of_lt hy this)
      linarith
    have := log_pos hn1
    unfold f
    exact mul_nonneg (by positivity) vonMangoldt_nonneg
  have hsq : ∑ q ∈ T, 1 / ((q:ℝ) * (q - 1)) ≤ 1 / y := by
    have := telescope (y := y) (by omega) x hyx
    have hx0 : (0:ℝ) ≤ 1 / x := by positivity
    refine le_trans (sum_le_sum_of_subset_of_nonneg hTsub fun n hn _ => ?_) (by linarith)
    have : (1:ℝ) ≤ n := by
      have := (mem_Ioc.mp hn).1
      exact_mod_cast (show 1 ≤ n by omega)
    have : (0:ℝ) ≤ n - 1 := by linarith
    positivity
  -- the logarithm of the product
  have hD : ((density T : ℚ) : ℝ) = ∏ q ∈ T, (1 - 1 / (q:ℝ)) := by
    simp [density]
  have hfac : ∀ q ∈ T, 0 < 1 - 1 / (q:ℝ) := fun q hq => by
    have := hT2 q hq
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hlogD : -(log (log x) - log (log y) + err y + 1 / y) ≤ log (∏ q ∈ T, (1 - 1 / (q:ℝ))) := by
    rw [log_prod (fun q hq => (hfac q hq).ne')]
    have := sum_le_sum fun q hq => log_step (q := q) (hTp q hq).two_le
    rw [sum_neg_distrib, sum_add_distrib] at this
    linarith
  have hDpos : 0 < ∏ q ∈ T, (1 - 1 / (q:ℝ)) := prod_pos hfac
  have hly : 0 < log (y:ℝ) := log_pos (by linarith)
  have hlx : 0 < log (x:ℝ) := log_pos (by linarith)
  have hexp := exp_le_exp.mpr hlogD
  rw [exp_log hDpos] at hexp
  rw [hD]
  refine le_trans ?_ hexp
  have e : exp (-(log (log x) - log (log y) + err y + 1 / y)) =
      log y / log x * exp (-(err y + 1 / y)) := by
    rw [show -(log (log x) - log (log y) + err y + 1 / y) =
      (log (log y) - log (log x)) + -(err y + 1 / y) by ring, exp_add, exp_sub, exp_log hly,
      exp_log hlx]
  rw [e]
  have := add_one_le_exp (-(err y + 1 / y))
  have hq : 0 ≤ log y / log x := by positivity
  nlinarith

/-- `(log₂ p)(E(p) + 2/p) ≤ 1/8` for `p ≥ 65536`. -/
theorem slack_le {p : ℝ} (hp : 65536 ≤ p) : log p / log 2 * (err p + 2 / p) ≤ 1 / 8 := by
  have hs : 256 ≤ √p := by
    rw [show (256:ℝ) = √65536 by
      rw [show (65536:ℝ) = 256 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt hp
  have hpe : p = √p * √p := (mul_self_sqrt (by linarith)).symm
  unfold err
  generalize √p = s at hs hpe ⊢
  subst hpe
  set u := log (s / 256) with hudef
  have hu : 0 ≤ u := log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
  have hexp : s / 256 = exp u := (exp_log (by positivity)).symm
  have hsq : 256 * (1 + u + u ^ 2 / 2) ≤ s := by
    have := quadratic_le_exp_of_nonneg hu
    rw [← hexp] at this
    linarith
  have hl2 := log_two_gt_d9
  have hl2' := log_two_lt_d9
  have hL : log (s * s) = 2 * u + 16 * log 2 := by
    have h256 : log 256 = 8 * log 2 := by
      rw [show (256:ℝ) = 2 ^ 8 by norm_num, log_pow]; norm_num
    have : log s = u + 8 * log 2 := by
      rw [hudef, log_div (by positivity) (by norm_num), h256]; ring
    rw [log_mul (by positivity) (by positivity), this]; ring
  rw [hL]
  have hπ := pi_gt_d2
  have hπ' := pi_lt_d2
  set L := 2 * u + 16 * log 2 with hLdef
  have hL0 : 0 ≤ L := by positivity
  have hLu : L ≤ 2 * u + 11.0905 := by linarith
  have hs0 : 0 < s := by linarith
  -- L((3L+6)s + 16π) ≤ π (log 2) s²
  have h1 : 16 * π * L ≤ 0.197 * L * s := by nlinarith
  have h2 : L * (3 * L + 6.197) ≤ 2.1764 * s := by nlinarith
  have h3 : 2.1764 * s * s ≤ π * log 2 * (s * s) := by
    have : 2.1764 ≤ π * log 2 := by nlinarith
    nlinarith
  have key : L * ((3 * L + 6) * s + 16 * π) ≤ π * log 2 * (s * s) := by nlinarith
  rw [div_add_div _ _ (by positivity) (by positivity), div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

/-- **Large-prime fit.** For `65536 < p ≤ 2^k`, `p ≤ 2^(k·∏_{p < q ≤ 2^k}(1 − 1/q) + 1/8)`. -/
theorem fit_large (hS : SchoenfeldPsi) {k p : ℕ} (hp : 65536 < p) (hpk : p ≤ 2 ^ k) :
    (p:ℝ) ≤ (2:ℝ) ^ ((k:ℝ) * ((density ((through (2 ^ k)).filter (p < ·)) : ℚ) : ℝ) + 1 / 8) := by
  have hD := density_lower hS (y := p) (x := 2 ^ k) hp.le hpk
  have hp' : (65536:ℝ) ≤ p := by exact_mod_cast hp.le
  have hsl := slack_le hp'
  have hl2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hlx : log ((2 ^ k : ℕ) : ℝ) = k * log 2 := by push_cast; rw [log_pow]
  have hk : (0:ℝ) < k := by
    have : 65536 < 2 ^ k := lt_of_lt_of_le hp hpk
    have : 0 < k := by
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simp at this
      · exact h
    exact_mod_cast this
  rw [hlx] at hD
  have hlp : 0 < log (p:ℝ) := log_pos (by linarith)
  have h1 : log p / log 2 * (1 - err p - 1 / p) ≤
      k * ((density ((through (2 ^ k)).filter (p < ·)) : ℚ) : ℝ) := by
    have e : (k:ℝ) * (log p / (k * log 2) * (1 - err p - 1 / p)) =
        log p / log 2 * (1 - err p - 1 / p) := by field_simp
    rw [← e]; exact mul_le_mul_of_nonneg_left hD hk.le
  have hexp : log p / log 2 ≤ k * ((density ((through (2 ^ k)).filter (p < ·)) : ℚ) : ℝ) + 1 / 8 := by
    have hq : 0 ≤ log p / log 2 := by positivity
    have hp0 : 0 ≤ 1 / (p:ℝ) := by positivity
    have : log p / log 2 - log p / log 2 * (err p + 2 / p) ≤ log p / log 2 * (1 - err p - 1 / p) := by
      have e : log p / log 2 * (1 - err p - 1 / p) =
          log p / log 2 - log p / log 2 * (err p + 2 / p) + log p / log 2 * (1 / p) := by ring
      rw [e]; nlinarith
    linarith
  calc (p:ℝ) = (2:ℝ) ^ (logb 2 p) := (rpow_logb (by norm_num) (by norm_num) (by linarith)).symm
    _ ≤ _ := by
      apply rpow_le_rpow_of_exponent_le (by norm_num)
      rw [logb]
      exact hexp

/-- **Switch scale.** Under Schoenfeld's bound the primes of `(2^16, 2^k]` keep
`k · ∏ (1 − 1/q) ≥ 3177/200`. -/
theorem boundary (hS : SchoenfeldPsi) {k : ℕ} (hk : 16 ≤ k) :
    (3177/200 : ℚ) ≤ k * density ((through (2 ^ k)).filter (65536 < ·)) := by
  have hkx : 65536 ≤ 2 ^ k := by
    calc 65536 = 2 ^ 16 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hD := density_lower hS (y := 65536) (x := 2 ^ k) le_rfl hkx
  have hl2 := log_two_gt_d9
  have hl2' := log_two_lt_d9
  have hπ := pi_gt_d2
  have h16 : log ((65536:ℕ):ℝ) = 16 * log 2 := by
    rw [show ((65536:ℕ):ℝ) = 2 ^ 16 by norm_num, log_pow]; norm_num
  have hlx : log ((2 ^ k : ℕ) : ℝ) = k * log 2 := by push_cast; rw [log_pow]
  have hsq : √((65536:ℕ):ℝ) = 256 := by
    rw [show ((65536:ℕ):ℝ) = 256 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  have herr : err ((65536:ℕ):ℝ) ≤ 0.0061069 := by
    unfold err; rw [h16, hsq, div_le_iff₀ (by positivity)]; nlinarith
  rw [h16, hlx] at hD
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have e : (k:ℝ) * (16 * log 2 / (k * log 2) * (1 - err ((65536:ℕ):ℝ) - 1 / ((65536:ℕ):ℝ))) =
      16 * (1 - err ((65536:ℕ):ℝ) - 1 / ((65536:ℕ):ℝ)) := by
    field_simp
  have h := mul_le_mul_of_nonneg_left hD hk0.le
  rw [e] at h
  have : ((3177/200 : ℚ) : ℝ) ≤ ((k * density ((through (2 ^ k)).filter (65536 < ·)) : ℚ) : ℝ) := by
    push_cast; norm_num at h ⊢; linarith
  exact_mod_cast this

end Legendre.ExplicitMertens
