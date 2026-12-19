import Legendre.Schoenfeld
import Legendre.P2.Primes.IntegratedPsiBound
import Mathlib.NumberTheory.AbelSummation

/-!
# Integrated Chebyshev error

We specialize Sutherland's smoothed explicit formula to μ = 1. For the classical
integrated formula see Dudek, Grenié and Molteni, *Primes in explicit short
intervals on RH* (arXiv:1503.05403). The pinned RH dependencies enter through
`Legendre.Schoenfeld`. Downstream modules use the statement `IntegratedPsiBound`
and stay outside the RH layer.
-/

namespace Legendre.P2.Primes

open Complex (riemannXi)
open Real Chebyshev ArithmeticFunction MeasureTheory
open SchoenfeldRH SchoenfeldRH.Explicit

private theorem zeros_le (hRH : RiemannHypothesis) {x : ℝ} (hx : 1 ≤ x) :
    ‖∑' ρ : {ρ : ℂ // riemannXi ρ = 0},
      (analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ‖ ≤ (√x + 1) * (1 / 20) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hterm : ∀ ρ : {ρ : ℂ // riemannXi ρ = 0},
      ‖(analyticOrderNatAt riemannXi ρ : ℂ) * pairE x 1 ρ‖ ≤
        (√x + 1) * ((analyticOrderNatAt riemannXi ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
    intro ρ
    have hr := riemannXi_zero_re_of_RH hRH ρ.property
    have hpos := norm_pos_iff.mpr (riemannXi_zero_ne_zero ρ.property)
    have hden : ‖(ρ : ℂ)‖ ≤ ‖(ρ : ℂ) + 1‖ := by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        Complex.normSq_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, add_zero, hr]
      linarith
    have hnum : ‖(x : ℂ) ^ (ρ : ℂ) - (x : ℂ) ^ (-(1 : ℂ))‖ ≤ √x + 1 := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, hr, Real.sqrt_eq_rpow]
      · rw [Complex.norm_cpow_eq_rpow_re_of_pos hx0, Complex.neg_re, Complex.one_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    rw [pairE, Complex.ofReal_one, one_mul, norm_mul, Complex.norm_natCast, norm_div, norm_mul]
    calc
      _ ≤ (analyticOrderNatAt riemannXi ρ : ℝ) * ((√x + 1) / (‖(ρ : ℂ)‖ * ‖(ρ : ℂ)‖)) :=
        mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hnum (by positivity)
          (mul_le_mul_of_nonneg_left hden hpos.le)) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hs := (summable_zero_inv_norm_sq hRH).mul_left (√x + 1)
  have hn := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum hterm hs).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (tsum_zero_inv_norm_sq_le hRH) (by positivity)

private theorem trivialZeros_le {x : ℝ} (hx : 1 ≤ x)
    (hs : Summable fun k : ℕ => pairE x 1 (trivZero k)) :
    ‖∑' k : ℕ, pairE x 1 (trivZero k)‖ ≤ 1 := by
  have hx0 := zero_lt_one.trans_le hx
  have hterm (k : ℕ) : ‖pairE x 1 (trivZero k)‖ ≤
      1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
    have hk := Nat.cast_nonneg (α := ℝ) k
    rw [trivZero_eq_ofReal, pairE_ofReal hx0, Complex.norm_real, Real.norm_eq_abs,
      one_mul, abs_div]
    have hnum : |x ^ (-(2 * ((k : ℝ) + 1))) - x ^ (-(1 : ℝ))| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow_of_exponent_le hx (by linarith))),
        neg_sub]
      exact (sub_le_self _ (by positivity)).trans
        (Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num))
    calc
      _ ≤ 1 / (((k : ℝ) + 1) * (k + 2)) := by
        apply div_le_div₀ zero_le_one hnum (by positivity)
        exact le_trans (by nlinarith) (le_abs_self _)
      _ = _ := by field_simp; ring
  apply le_of_tendsto hs.hasSum.tendsto_sum_nat.norm
  refine Filter.Eventually.of_forall fun n => ?_
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum fun k _ => hterm k).trans
  have htel := Finset.sum_range_sub' (fun k : ℕ => 1 / ((k : ℝ) + 1)) n
  simp only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two, Nat.cast_zero,
    zero_add, div_one] at htel
  rw [htel]
  exact sub_le_self _ (by positivity)

private theorem weighted_le (hRH : RiemannHypothesis) (m : ℕ) (hm : 1 ≤ m) :
    |(∑ k ∈ Finset.Ioc 0 m, (Λ k : ℝ) * (1 - (k : ℝ) / m)) - (m : ℝ) / 2| ≤
      √(m : ℝ) / 20 + 4 := by
  have hx : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hx0 := zero_lt_one.trans_le hx
  have hne (k : ℕ) : trivZero k + ((1 : ℝ) : ℂ) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    rw [Complex.add_re, trivZero_re, Complex.ofReal_re, Complex.zero_re] at hr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨_, hs, he⟩ := explicit_formula_mu m hm 1 (Or.inl one_pos) hne
  have hp := pairE_ofReal hx0 1 1
  rw [Complex.ofReal_one, Real.rpow_one, one_mul, one_mul, one_add_one_eq_two] at hp
  rw [sum_Ioo_eq_sum_Ioc m hm, hp, ← Complex.ofReal_mul, ← Complex.ofReal_sub] at he
  have hr := congrArg Complex.re he
  simp only [Complex.sub_re, Complex.ofReal_re, Real.rpow_one] at hr
  have hinv : (m : ℝ) ^ (-(1 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have hpos : 0 ≤ (m : ℝ) ^ (-(1 : ℝ)) := by positivity
  have hlog := mul_nonneg log_two_pi_nonneg (sub_nonneg.mpr hinv)
  have hlog' := mul_le_mul log_two_pi_le_two (sub_le_self 1 hpos)
    (sub_nonneg.mpr hinv) (by norm_num : (0 : ℝ) ≤ 2)
  have hz := abs_le.mp ((Complex.abs_re_le_norm _).trans (zeros_le hRH hx))
  have ht := abs_le.mp ((Complex.abs_re_le_norm _).trans (trivialZeros_le hx hs))
  rw [hr]
  exact abs_le.mpr ⟨by linarith only [hlog', hz.2, ht.2, hinv],
    by linarith only [hlog, hz.1, ht.1, hpos]⟩

private theorem integratedPsiError_nat (hRH : RiemannHypothesis) (m : ℕ) (hm : 1 ≤ m) :
    |integratedPsiError m| ≤ (m : ℝ) * (√(m : ℝ) / 20 + 4) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have h := sum_mul_eq_sub_sub_integral_mul (fun k => (Λ k : ℝ))
    (f := fun t : ℝ => t) le_rfl hm0.le (fun t _ => differentiableAt_id)
    (by simp only [deriv_id'']; exact continuous_const.integrableOn_Icc)
  have hab : (∑ k ∈ Finset.Ioc 0 m, (k : ℝ) * Λ k) =
      (m : ℝ) * ψ m - ∫ t in Set.Ioc (0 : ℝ) m, ψ t := by
    simpa only [Nat.floor_zero, Nat.floor_natCast, zero_mul, sub_zero, deriv_id'',
      one_mul, psi_eq_sum_Icc] using h
  have he : integratedPsiError m = (m : ℝ) *
      ((∑ k ∈ Finset.Ioc 0 m, (Λ k : ℝ) * (1 - (k : ℝ) / m)) - (m : ℝ) / 2) := by
    rw [integratedPsiError, intervalIntegral.integral_sub psi_mono.intervalIntegrable
      (continuous_id'.intervalIntegrable _ _), integral_id, intervalIntegral.integral_of_le hm0.le,
      mul_sub, Finset.mul_sum]
    have hw (k : ℕ) : (m : ℝ) * ((Λ k : ℝ) * (1 - (k : ℝ) / m)) =
        (m : ℝ) * Λ k - (k : ℝ) * Λ k := by field_simp
    simp_rw [hw]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [show ψ m = ∑ k ∈ Finset.Ioc 0 m, Λ k by rw [psi, Nat.floor_natCast]] at hab
    linarith only [hab]
  rw [he, abs_mul, abs_of_pos hm0]
  exact mul_le_mul_of_nonneg_left (weighted_le hRH m hm) hm0.le

/-- The last interval has length at most one. A linear bound here suffices,
since the integer estimate leaves room for an additional `7x` at the cutoff. -/
private theorem last_interval_le {x y : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hxy : x ≤ y + 1) :
    |∫ t in y..x, ψ t - t| ≤ 7 * x := by
  have hx := hy.trans hyx
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 7 * x) ?_).trans ?_
  · intro t ht
    rw [Set.uIoc_of_le hyx] at ht
    have ht0 := hy.trans ht.1.le
    have hψ : ψ t ≤ 7 * x :=
      (psi_le_const_mul_self ht0).trans
        (mul_le_mul (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)])
          ht.2 ht0 (by norm_num))
    rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [psi_nonneg t, ht.2], by linarith⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact mul_le_of_le_one_right (by positivity) (by linarith)

/-- Integrated Chebyshev error under Mathlib's Riemann hypothesis. -/
theorem integratedPsiError_le_of_RH (hRH : RiemannHypothesis) {x : ℝ} (hx : 2 ^ 25 ≤ x) :
    |integratedPsiError x| ≤ 0.052 * x ^ (3 / 2 : ℝ) := by
  have hx1 : 1 ≤ x := le_trans (by norm_num) hx
  have hx0 := zero_lt_one.trans_le hx1
  let m := ⌊x⌋₊
  have hm : 1 ≤ m := (Nat.one_le_floor_iff _).mpr hx1
  have hmx : (m : ℝ) ≤ x := Nat.floor_le hx0.le
  have hi (a b : ℝ) : IntervalIntegrable (fun t => ψ t - t) volume a b :=
    psi_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable _ _)
  have hsplit : integratedPsiError x =
      integratedPsiError m + ∫ t in (m : ℝ)..x, ψ t - t :=
    (intervalIntegral.integral_add_adjacent_intervals (hi 0 m) (hi m x)).symm
  have hs : 5500 ≤ √x := Real.le_sqrt_of_sq_le (le_trans (by norm_num) hx)
  have hpow : x ^ (3 / 2 : ℝ) = x * √x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hsplit, hpow]
  refine (abs_add_le _ _).trans ((add_le_add (integratedPsiError_nat hRH m hm)
    (last_interval_le (Nat.cast_nonneg m) hmx (Nat.lt_floor_add_one x).le)).trans ?_)
  calc
    _ ≤ x * (√x / 20 + 4) + 7 * x := by gcongr
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hs hx0.le]

/-- Integrated Chebyshev error using the pinned proof of RH. -/
theorem integratedPsiBound : IntegratedPsiBound := by
  intro x hx
  exact integratedPsiError_le_of_RH riemannHypothesis hx

end Legendre.P2.Primes
