import Legendre.P2.Moment.Restricted
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Partial summation for the weighted prime quote used on short cofactors. -/

namespace Legendre.P2.Moment

open Filter Finset MeasureTheory Real Set Selberg
open intervalIntegral
open scoped Topology

/-- The endpoint convention of the centered reciprocal estimate required for
the cap price. The error is a common upper bound throughout the interval. -/
def ReciprocalLower (C B ε : ℝ) : Prop :=
  ∀ u ∈ Set.Icc C B, log (log B / log u) - ε ≤ ∑ p ∈ capPrimes B u, (1 : ℝ)/p

private theorem log_ratio_bound {B u : ℝ} (hu : 1 < u) (huB : u ≤ B) :
    log (B/u) / log B ≤ log (log B / log u) := by
  have hu₀ : 0 < u := by linarith
  have hB₀ : 0 < B := hu₀.trans_le huB
  have hlu : 0 < log u := log_pos hu
  have hlB : 0 < log B := log_pos (hu.trans_le huB)
  have h := log_le_sub_one_of_pos (div_pos hlu hlB)
  rw [log_div hlu.ne' hlB.ne'] at h
  rw [log_div hB₀.ne' hu₀.ne', log_div hlB.ne' hlu.ne', sub_div, div_self hlB.ne']
  linarith

private theorem ramp_sum {C B : ℝ} (hCB : C ≤ B) :
    (∑ p ∈ capPrimes B C, (p : ℝ)) =
      C^2 * (∑ p ∈ capPrimes B C, (1 : ℝ)/p) +
        ∫ u in C..B, 2*u*(∑ p ∈ capPrimes B u, (1 : ℝ)/p) := by
  let b (p : ℕ) (u : ℝ) : ℝ := (Set.Iic (p : ℝ)).indicator (fun u : ℝ => 2*u/p) u
  have hint : ∀ p ∈ capPrimes B C, IntervalIntegrable (b p) volume C B := by
    intro p _
    have hf : Continuous (fun u : ℝ => 2*u/p) :=
      (continuous_const.mul continuous_id).div_const _
    exact (hf.intervalIntegrable C B).mono_fun
      (hf.measurable.indicator measurableSet_Iic).aestronglyMeasurable
      (Filter.Eventually.of_forall fun u => norm_indicator_le_norm_self
        (s := Set.Iic (p : ℝ)) (fun x : ℝ => 2*x/p) u)
  have hpoint (u : ℝ) (hu : C ≤ u) :
      2*u*(∑ p ∈ capPrimes B u, (1 : ℝ)/p) = ∑ p ∈ capPrimes B C, b p u := by
    have he : (capPrimes B C).filter (fun (p : ℕ) => u ≤ (p : ℝ)) = capPrimes B u := by
      ext p
      simp only [mem_filter, mem_capPrimes]
      constructor
      · rintro ⟨⟨h₁, _, h₂⟩, h₃⟩
        exact ⟨h₁, h₃, h₂⟩
      · rintro ⟨h₁, h₂, h₃⟩
        exact ⟨⟨h₁, hu.trans h₂, h₃⟩, h₂⟩
    rw [← he, mul_sum, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : u ≤ (p : ℝ) <;> simp [b, Set.indicator, hp, div_eq_mul_inv, mul_assoc]
  have hfun : (∫ u in C..B, 2*u*(∑ p ∈ capPrimes B u, (1 : ℝ)/p)) =
      ∫ u in C..B, ∑ p ∈ capPrimes B C, b p u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hCB] at hu
    exact hpoint u hu.1
  rw [hfun, integral_finsetSum hint, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpp, hpC, hpB⟩ := mem_capPrimes.mp hp
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hpp.pos
  have hclip : (∫ u in C..B, (Set.Iic (p : ℝ)).indicator (fun x : ℝ => 2*x/p) u) =
      ∫ u in C..(p : ℝ), 2*u/p :=
    intervalIntegral.integral_indicator (μ := volume) (f := fun x : ℝ => 2*x/p)
      (show (p : ℝ) ∈ Set.Icc C B from ⟨hpC, hpB.le⟩)
  have hlinear : (∫ u in C..(p : ℝ), 2*u/p) =
      ∫ u in C..(p : ℝ), (2/(p : ℝ))*u :=
    intervalIntegral.integral_congr fun x _ => by ring
  change _ = _ + ∫ u in C..B, (Set.Iic (p : ℝ)).indicator (fun x : ℝ => 2*x/p) u
  rw [hclip, hlinear, intervalIntegral.integral_const_mul, _root_.integral_id]
  calc
    (p : ℝ) = (p : ℝ)^2 / p := by rw [pow_two, mul_div_cancel_right₀ _ hp₀.ne']
    _ = _ := by ring

private theorem integral_log_ramp {C B : ℝ} (hC : 0 < C) (hCB : C ≤ B) :
    (∫ u in C..B, 2*u*log (B/u)) =
      (B^2-C^2)/2 - C^2 * log (B/C) := by
  let F (u : ℝ) := u^2 * log (B/u) + u^2/2
  have hd₀ (u : ℝ) (hu : 0 < u) : HasDerivAt (fun x : ℝ => log (B/x)) (-1/u) u := by
    have hB : 0 < B := hC.trans_le hCB
    have h := (hasDerivAt_const u (log B)).sub (hasDerivAt_log hu.ne')
    have he : (fun x : ℝ => log (B/x)) =ᶠ[𝓝 u] (fun x : ℝ => log B - log x) := by
      filter_upwards [lt_mem_nhds hu] with x hx
      exact log_div hB.ne' hx.ne'
    convert h.congr_of_eventuallyEq he using 1
    ring
  have hd : ∀ u ∈ Set.uIcc C B, HasDerivAt F (2*u*log (B/u)) u := by
    intro u hu
    rw [uIcc_of_le hCB] at hu
    have hu₀ := hC.trans_le hu.1
    have hsq : HasDerivAt (fun x : ℝ => x^2) (2*u) u := by
      simpa using hasDerivAt_pow 2 u
    have h := (hsq.mul (hd₀ u hu₀)).add (hsq.div_const 2)
    change HasDerivAt F _ u at h
    refine h.congr_deriv ?_
    change 2*u*log (B/u) + u^2*(-1/u) + (2*u)/2 = _
    have he : u^2*(-1/u) = -u := by
      rw [mul_div_assoc', div_eq_iff hu₀.ne']
      ring
    rw [he]
    ring
  have hi : IntervalIntegrable (fun u : ℝ => 2*u*log (B/u)) volume C B := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hCB]
    intro u hu
    have hu₀ := hC.trans_le hu.1
    exact ((continuousAt_const.mul continuousAt_id).mul
      ((continuousAt_const.div continuousAt_id hu₀.ne').log
        (div_ne_zero (hC.trans_le hCB).ne' hu₀.ne'))).continuousWithinAt
  rw [integral_eq_sub_of_hasDerivAt hd hi]
  unfold F
  rw [div_self (hC.trans_le hCB).ne', log_one]
  ring

/-- The weighted prime lower bound for the short cofactor deduction. -/
theorem sum_primes_ge_of_reciprocal {C B ε : ℝ} (hC : 1 < C) (hCB : C ≤ B)
    (hrec : ReciprocalLower C B ε) :
    (B^2-C^2)/(2*log B) - B^2*ε ≤ ∑ p ∈ capPrimes B C, (p : ℝ) := by
  have hC₀ : 0 < C := by linarith
  have hB₀ := hC₀.trans_le hCB
  have hr (u : ℝ) (hu : u ∈ Set.Icc C B) :
      log (B/u)/log B - ε ≤ ∑ p ∈ capPrimes B u, (1 : ℝ)/p :=
    (sub_le_sub_right (log_ratio_bound (hC.trans_le hu.1) hu.2) _).trans (hrec u hu)
  have h₁ := mul_le_mul_of_nonneg_left (hr C ⟨le_rfl,hCB⟩) (sq_nonneg C)
  have hcont (u : ℝ) (hu : u ∈ Set.Icc C B) : ContinuousAt (fun u : ℝ => log (B/u)) u :=
    (continuousAt_const.div continuousAt_id (hC₀.trans_le hu.1).ne').log
      (div_ne_zero hB₀.ne' (hC₀.trans_le hu.1).ne')
  have hlf : ContinuousOn (fun u : ℝ => 2*u*(log (B/u)/log B - ε)) (Set.Icc C B) := by
    intro u hu
    exact ((continuousAt_const.mul continuousAt_id).mul
      (((hcont u hu).div_const _).sub continuousAt_const)).continuousWithinAt
  have hstep : IntervalIntegrable (fun u : ℝ => 2*u*(∑ p ∈ capPrimes B u, (1 : ℝ)/p))
      volume C B := by
    have he (u : ℝ) :
        (∑ p ∈ capPrimes B u, (1 : ℝ)/p) =
          ∑ p ∈ Nat.primesBelow ⌈B⌉₊, if u ≤ (p : ℝ) then (1 : ℝ)/p else 0 := by
      unfold capPrimes
      rw [sum_filter]
    have hm : Antitone (fun u : ℝ => ∑ p ∈ capPrimes B u, (1 : ℝ)/p) := by
      intro u v huv
      simp_rw [he]
      refine sum_le_sum fun p hp => ?_
      split_ifs with hv hu
      · exact le_rfl
      · exact (hu (huv.trans hv)).elim
      · positivity
      · exact le_rfl
    have hi : IntervalIntegrable (fun u : ℝ => ∑ p ∈ capPrimes B u, (1 : ℝ)/p)
        volume C B := hm.intervalIntegrable
    exact hi.continuousOn_mul (by fun_prop : ContinuousOn (fun u : ℝ => 2*u) (Set.uIcc C B))
  have h₂ := intervalIntegral.integral_mono_on hCB (hlf.intervalIntegrable_of_Icc hCB) hstep
    (fun u hu => mul_le_mul_of_nonneg_left (hr u hu) (by linarith [hu.1]))
  rw [ramp_sum hCB]
  refine le_trans ?_ (add_le_add h₁ h₂)
  have he (u : ℝ) : 2*u*(log (B/u)/log B - ε) =
      (log B)⁻¹*(2*u*log (B/u)) - (2*ε)*u := by ring
  simp_rw [he]
  have hi : IntervalIntegrable (fun u : ℝ => 2*u*log (B/u)) volume C B := by
    refine ContinuousOn.intervalIntegrable_of_Icc hCB ?_
    intro u hu
    exact ((continuousAt_const.mul continuousAt_id).mul (hcont u hu)).continuousWithinAt
  have hi' : IntervalIntegrable (fun u : ℝ => (2*ε)*u) volume C B :=
    (continuous_const.mul continuous_id).intervalIntegrable C B
  rw [intervalIntegral.integral_sub (hi.const_mul ((log B)⁻¹)) hi',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_log_ramp hC₀ hCB, _root_.integral_id]
  apply le_of_eq
  rw [div_mul_eq_div_div]
  ring

private theorem short_removal_swap {Y C : ℝ} (hC : 0 < C) (N : ℕ) :
    removal Y C (· ≤ N) =
      ∑ u ∈ fullCofactors (Y/C) with u ≤ N,
        ampProd 1 u / Y^2 * ∑ p ∈ capPrimes (Y/u) C, ampProd 1 p := by
  unfold removal
  simp only [mul_sum, sum_div]
  have hmem : ∀ (p u : ℕ),
      p ∈ capPrimes Y C ∧ u ∈ (fullCofactors (Y/p)).filter (· ≤ N) ↔
      p ∈ capPrimes (Y/u) C ∧ u ∈ (fullCofactors (Y/C)).filter (· ≤ N) := by
    intro p u
    simp only [mem_filter, mem_capPrimes, mem_fullCofactors_iff]
    constructor
    · rintro ⟨⟨hp, hpC, _⟩, ⟨hu, hsq, hc⟩, huN⟩
      have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hu₀ : (0 : ℝ) < u := by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero
      have h := (lt_div_iff₀ hp₀).mp hu
      refine ⟨⟨hp, hpC, (lt_div_iff₀ hu₀).mpr (by linarith only [h, mul_comm (p : ℝ) u])⟩,
        ⟨(lt_div_iff₀ hC).mpr ((mul_le_mul_of_nonneg_left hpC hu₀.le).trans_lt h),
          hsq, hc⟩, huN⟩
    · rintro ⟨⟨hp, hpC, hpY⟩, ⟨hu, hsq, hc⟩, huN⟩
      have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
      have hu₀ : (0 : ℝ) < u := by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero
      have hu₁ : (1 : ℝ) ≤ u := by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero
      have h := (lt_div_iff₀ hu₀).mp hpY
      have hle : (p : ℝ) ≤ (p : ℝ)*u := le_mul_of_one_le_right hp₀.le hu₁
      exact ⟨⟨hp, hpC, hle.trans_lt h⟩,
        ⟨(lt_div_iff₀ hp₀).mpr (by linarith only [h, mul_comm (p : ℝ) u]), hsq, hc⟩, huN⟩
  rw [sum_comm' hmem]
  refine sum_congr rfl fun u _ => ?_
  refine sum_congr rfl fun p _ => ?_
  ring

private theorem prime_le_ampProd {p : ℕ} (hp : p.Prime) : (p : ℝ) ≤ ampProd 1 p := by
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  rw [ampProd, hp.primeFactors, Finset.prod_singleton, amp]
  apply (le_div_iff₀ (sub_pos.mpr hp₁)).mpr
  change (p : ℝ) * ((p : ℝ)-1) ≤ 1+(p : ℝ)^2
  nlinarith only [hp₁]

private noncomputable def shortCofactorTerm (Y C : ℝ) (i : ℕ) : ℝ :=
  ampProd 1 i / Y^2 * ∑ p ∈ capPrimes (Y/i) C, ampProd 1 p

private theorem shortCofactorTerm_nonneg (Y C : ℝ) (i : ℕ) :
    0 ≤ shortCofactorTerm Y C i :=
  mul_nonneg (div_nonneg (ampProd_nonneg 1 i) (sq_nonneg _))
    (sum_nonneg fun p _ => ampProd_nonneg 1 p)

/-- The price of one cofactor block with a common logarithm ceiling and ratio ceiling. -/
noncomputable def shortBlockPrice (I : Finset ℕ) (ε Z s : ℝ) : ℝ :=
  max 0 ((1/(2*Z)-ε) * (∑ i ∈ I, ampProd 1 i / (i : ℝ)^2) -
    s^2/(2*Z) * (∑ i ∈ I, ampProd 1 i))

private theorem short_block_le_sum (I : Finset ℕ) {Y C ε Z s : ℝ} (N : ℕ)
    (hC : 1 < C) (hY : 0 < Y) (hZ : 0 < Z) (hs : C/Y ≤ s)
    (hI : I ⊆ (fullCofactors (Y/C)).filter (· ≤ N))
    (hlog : ∀ i ∈ I, log (Y/i) ≤ Z)
    (hrec : ∀ i ∈ I, ReciprocalLower C (Y/i) ε) :
    shortBlockPrice I ε Z s ≤ ∑ i ∈ I, shortCofactorTerm Y C i := by
  have hC₀ : 0 < C := by linarith
  unfold shortBlockPrice shortCofactorTerm
  apply max_le (sum_nonneg fun i _ => shortCofactorTerm_nonneg Y C i)
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi' := (mem_filter.mp (hI hi)).1
  have hi₀ : (0 : ℝ) < i := by
    exact_mod_cast Nat.pos_of_ne_zero (mem_fullCofactors_iff.mp hi').2.1.ne_zero
  have hB : C < Y/i := by
    apply (lt_div_iff₀ hi₀).mpr
    nlinarith [(lt_div_iff₀ hC₀).mp (mem_fullCofactors_iff.mp hi').1]
  have hlog₀ := log_pos (hC.trans hB)
  have hprime := (sum_primes_ge_of_reciprocal hC hB.le (hrec i hi)).trans
    (sum_le_sum fun p hp => prime_le_ampProd (mem_capPrimes.mp hp).1)
  have hbase : 0 ≤ (Y/(i : ℝ))^2 - C^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ hC₀.le hB.le _)
  have hden : ((Y/(i : ℝ))^2 - C^2)/(2*Z) ≤ ((Y/(i : ℝ))^2 - C^2)/(2*log (Y/i)) :=
    div_le_div_of_nonneg_left hbase (mul_pos (by norm_num) hlog₀)
      (mul_le_mul_of_nonneg_left (hlog i hi) (by norm_num))
  have hweighted := (sub_le_sub_right hden ((Y/(i : ℝ))^2*ε)).trans hprime
  calc
    _ ≤ (1/(2*Z)-ε) * (ampProd 1 i / (i : ℝ)^2) -
      (C/Y)^2/(2*Z) * ampProd 1 i := by
      have hsq := pow_le_pow_left₀ (div_nonneg hC₀.le hY.le) hs 2
      exact sub_le_sub_left
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsq (by positivity))
          (ampProd_nonneg 1 i)) _
    _ = ampProd 1 i / Y^2 *
        (((Y/(i : ℝ))^2-C^2)/(2*Z)-(Y/(i : ℝ))^2*ε) := by
      field_simp [hY.ne', hi₀.ne', hZ.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hweighted (div_nonneg (ampProd_nonneg _ _) (sq_nonneg _))

/-- Prices for disjoint short-cofactor blocks can be added. -/
theorem short_removal_ge_blocks {ι : Type*} (J : Finset ι)
    (I : ι → Finset ℕ) (Z s : ι → ℝ) {Y C ε : ℝ} (N : ℕ)
    (hC : 1 < C) (hY : 0 < Y)
    (hdisj : Set.PairwiseDisjoint (J : Set ι) I)
    (hZ : ∀ j ∈ J, 0 < Z j) (hs : ∀ j ∈ J, C/Y ≤ s j)
    (hI : ∀ j ∈ J, I j ⊆ (fullCofactors (Y/C)).filter (· ≤ N))
    (hlog : ∀ j ∈ J, ∀ i ∈ I j, log (Y/i) ≤ Z j)
    (hrec : ∀ j ∈ J, ∀ i ∈ I j, ReciprocalLower C (Y/i) ε) :
    (∑ j ∈ J, shortBlockPrice (I j) ε (Z j) (s j)) ≤ removal Y C (· ≤ N) := by
  have hsub : J.biUnion I ⊆ (fullCofactors (Y/C)).filter (· ≤ N) := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := mem_biUnion.mp hi
    exact hI j hj hij
  rw [short_removal_swap (show 0 < C by linarith)]
  calc
    _ ≤ ∑ j ∈ J, ∑ i ∈ I j, shortCofactorTerm Y C i :=
      sum_le_sum fun j hj => short_block_le_sum (I j) N hC hY (hZ j hj) (hs j hj)
        (hI j hj) (hlog j hj) (hrec j hj)
    _ = ∑ i ∈ J.biUnion I, shortCofactorTerm Y C i := (sum_biUnion hdisj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => shortCofactorTerm_nonneg Y C i)

end Legendre.P2.Moment
