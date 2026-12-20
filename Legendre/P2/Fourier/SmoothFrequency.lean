-- Adapted from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G20/SmoothFrequency.lean
-- at commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- https://github.com/bernkastel299792458/legendre-almost-primes
import Legendre.P2.Fourier.BoxFrequency
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The three single-frequency gains of S8/CERT_S8.md §1. Integration in
the shift produces four cosine endpoints with separated upper-axis weights. -/

namespace Legendre.P2.Fourier
open Vaaler (saw)
open Set MeasureTheory
open scoped BigOperators
noncomputable section

private def upperWeight (a : ℕ → ℂ) (U : ℝ) (u : ℕ) : ℂ :=
  a u * (((u : ℝ)/U : ℝ) : ℂ)

private lemma upperWeight_le (a : ℕ → ℂ) {U : ℝ} (hU : 0 < U)
    (u : ℕ) (hu : (u : ℝ) ≤ U) : ‖upperWeight a U u‖ ≤ ‖a u‖ := by
  rw [upperWeight, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (norm_nonneg _) ((div_le_one hU).2 hu)

private def sinPrimitive (r : FourierBox) (a b : ℕ → ℂ) (k : ℕ) (y θ : ℝ) : ℂ :=
  ((-(r.u₁*r.v₁/(2*Real.pi*k)) : ℝ) : ℂ) *
    trigBox r (upperWeight a r.u₁) (upperWeight b r.v₁) Real.cos k y θ

private lemma sinPrimitive_deriv (r : FourierBox) (a b : ℕ → ℂ)
    (k : ℕ) (hk : 1 ≤ k) (X θ t : ℝ) :
    HasDerivAt (fun z => sinPrimitive r a b k (X+z) θ)
      (trigBox r a b Real.sin k (X+t) θ) t := by
  unfold sinPrimitive trigBox
  simp only [Finset.mul_sum]
  apply HasDerivAt.fun_sum
  intro u hu
  apply HasDerivAt.fun_sum
  intro v hv
  have hlinear := (((hasDerivAt_id t).const_add X).div_const ((u:ℝ)*v)).add_const θ
  have hφ := hlinear.const_mul (2*Real.pi*k)
  have hcos := hφ.cos.ofReal_comp.const_mul (upperWeight a r.u₁ u * upperWeight b r.v₁ v)
  apply (hcos.const_mul _).congr_deriv
  have hU : (r.u₁ : ℂ) ≠ 0 := by exact_mod_cast (r.hu.trans_le r.u_order).ne'
  have hV : (r.v₁ : ℂ) ≠ 0 := by exact_mod_cast (r.hv.trans_le r.v_order).ne'
  have hu' : (u : ℂ) ≠ 0 := by exact_mod_cast (r.hu.trans_le (r.u_mem u hu).1).ne'
  have hv' : (v : ℂ) ≠ 0 := by exact_mod_cast (r.hv.trans_le (r.v_mem v hv).1).ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  dsimp [upperWeight]
  push_cast
  field_simp [hU, hV, hu', hv', hk', hπ]

private lemma sinPrimitive_norm_le (r : FourierBox) (a b : ℕ → ℂ) (k : ℕ) (hk : 1 ≤ k)
    (X H y θ : ℝ) (price : ℕ → ℝ)
    (hp : FrequencyMajorant r.left r.right (fun u => ‖a u‖) (fun v => ‖b v‖) X H price)
    (hy : y ∈ Icc X (X+H)) :
    ‖sinPrimitive r a b k y θ‖ ≤ r.u₁*r.v₁/(2*Real.pi*k)*price k := by
  have hU := r.hu.trans_le r.u_order
  have hV := r.hv.trans_le r.v_order
  rw [sinPrimitive, norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact cosBox_le r _ _ _ _ X H price hp
    (fun u hu => upperWeight_le a hU u (r.u_mem u hu).2)
    (fun v hv => upperWeight_le b hV v (r.v_mem v hv).2) k hk y θ hy

theorem smooth_sin_bound (r : FourierBox) (a b : ℕ → ℂ) (X l s θ : ℝ)
    (price : ℕ → ℝ) (hs : 0 < s) (hl : 0 ≤ l)
    (hp : FrequencyMajorant r.left r.right (fun u => ‖a u‖) (fun v => ‖b v‖) X (l+s) price)
    (k : ℕ) (hk : 1 ≤ k) :
    ‖∫ t in (0:ℝ)..s, trigBox r a b Real.sin k (X+t) θ -
      trigBox r a b Real.sin k (X+l+t) θ‖ ≤
      (2*s*price k) * min 1 (min (Real.pi*k*l/(r.u₀*r.v₀)) (r.u₁*r.v₁/(Real.pi*k*s))) := by
  let S := fun y => trigBox r a b Real.sin k y θ
  let P := fun y => sinPrimitive r a b k y θ
  let c := r.u₁*r.v₁/(2*Real.pi*k)
  have hprice := (norm_nonneg _).trans
    (sinBox_le r a b X (l+s) θ price hp k hk X ⟨le_rfl, by linarith⟩)
  have hn : 0 ≤ 2*s*price k := by positivity
  rw [← min_assoc, mul_min_of_nonneg _ _ hn]
  apply le_min
  · have point (t : ℝ) (ht : t ∈ uIoc 0 s) :
        ‖S (X+t) - S (X+l+t)‖ ≤ 2*price k*min 1 (Real.pi*k*l/(r.u₀*r.v₀)) := by
      rw [uIoc_of_le hs.le] at ht
      have hp' : FrequencyMajorant r.left r.right (fun u => ‖a u‖) (fun v => ‖b v‖)
          (X+t) l price := by
        intro n hn y hy
        exact hp n hn y ⟨by linarith [ht.1, hy.1], by linarith [ht.2, hy.2]⟩
      simpa only [S, add_right_comm X l t] using hard_sin_diff r a b (X+t) l θ price hl hp' k hk
    have h := intervalIntegral.norm_integral_le_of_norm_le_const point
    rw [sub_zero, abs_of_pos hs] at h
    convert h using 1
    ring
  · have hi (Y : ℝ) : IntervalIntegrable (fun t => S (Y+t)) volume 0 s := by
      apply Continuous.intervalIntegrable
      dsimp [S, trigBox]
      fun_prop
    have hI (Y : ℝ) : (∫ t in (0:ℝ)..s, S (Y+t)) = P (Y+s) - P Y := by
      simpa only [add_zero, P] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t (_ : t ∈ uIcc 0 s) => sinPrimitive_deriv r a b k hk Y θ t) (hi Y)
    have hP (y : ℝ) (hy : y ∈ Icc X (X+(l+s))) : ‖P y‖ ≤ c*price k :=
      sinPrimitive_norm_le r a b k hk X (l+s) y θ price hp hy
    change ‖∫ t in (0:ℝ)..s, S (X+t) - S (X+l+t)‖ ≤ _
    rw [intervalIntegral.integral_sub (hi X) (hi (X+l)), hI, hI]
    calc
      _ ≤ (‖P (X+s)‖ + ‖P X‖) + (‖P (X+l+s)‖ + ‖P (X+l)‖) :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sub_le _ _))
      _ ≤ 4*(c*price k) := by
        linarith [hP (X+s) ⟨by linarith, by linarith⟩, hP X ⟨le_rfl, by linarith⟩,
          hP (X+l+s) ⟨by linarith, by linarith⟩, hP (X+l) ⟨by linarith, by linarith⟩]
      _ = _ := by
        dsimp [c]
        have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
        field_simp [hs.ne', Real.pi_ne_zero, hk']
        ring

end
end Legendre.P2.Fourier
