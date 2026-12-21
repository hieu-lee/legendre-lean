import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

namespace Legendre.P2.Smooth.Wheel

open Finset MeasureTheory Set
noncomputable section

/-- Horizontal overlap of a translate interval of width Y with a shift
interval of width T, divided by T. -/
def layerWeight (X Y T y : ℝ) : ℝ :=
  max 0 (min (X+T) y - max X (y-Y))/T

theorem layerWeight_bounds {X Y T y : ℝ} (hT : 0 < T) :
    0 ≤ layerWeight X Y T y ∧ layerWeight X Y T y ≤ 1 := by
  constructor
  · exact div_nonneg (le_max_left _ _) hT.le
  · apply (div_le_one hT).mpr
    apply max_le hT.le
    linarith only [min_le_left (X+T) y, le_max_left X (y-Y)]

/-- Strict level sets of the overlap are open intervals with length
Y+T−2Tθ. The strict endpoints let a length cap use the ceiling
even when the section width is an integer. -/
theorem layerWeight_gt_iff {X Y T y θ : ℝ} (hT : 0 < T) (hTY : T ≤ Y)
    (hθ : θ ∈ Set.Ioo 0 1) :
    θ < layerWeight X Y T y ↔ X+T*θ < y ∧ y < X+Y+T*(1-θ) := by
  have hθT := mul_pos hθ.1 hT
  have hs : θ*T < T := by simpa using mul_lt_mul_of_pos_right hθ.2 hT
  unfold layerWeight
  rw [lt_div_iff₀ hT, lt_max_iff, or_iff_right (not_lt_of_ge hθT.le),
    lt_sub_iff_add_lt, lt_min_iff]
  constructor
  · rintro ⟨hr,hl⟩
    constructor
    · linarith only [hl, le_max_left X (y-Y)]
    · linarith only [hr, le_max_right X (y-Y)]
  · rintro ⟨hl,hr⟩
    have ha : max X (y-Y) < X+T-θ*T :=
      max_lt (by linarith only [hs]) (by linarith only [hr])
    have hb : max X (y-Y) < y-θ*T :=
      max_lt (by linarith only [hl]) (by linarith only [hs,hTY])
    exact ⟨by linarith only [ha], by linarith only [hb]⟩

private theorem levelIntegral {w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1) :
    (∫ t in (0 : ℝ)..1, if t < w then (1 : ℝ) else 0) = w := by
  have he : (Set.Iio w ∩ Set.Ioc 0 1) = Set.Ioo 0 w := by
    ext t
    simp only [mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.le.trans hw'⟩⟩
  have hf : (fun t : ℝ => if t < w then (1 : ℝ) else 0) =
      (Set.Iio w).indicator (fun _ => (1 : ℝ)) := by
    funext t
    simp [indicator, Set.mem_Iio]
  rw [hf, intervalIntegral.integral_of_le zero_le_one, integral_indicator measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio, he, setIntegral_const, smul_eq_mul]
  simp [Measure.real, Real.volume_Ioo, hw]

/-- Integrating a cap for every horizontal section bounds the weighted
cardinality. The input cap only needs to hold at interior heights. -/
theorem layerSum_le {ι : Type*} (S : Finset ι) (loc : ι → ℝ)
    {X Y T : ℝ} (hT : 0 < T) (hTY : T ≤ Y) (cap : ℝ → ℝ)
    (hInt : IntervalIntegrable (fun θ => cap (Y+T-2*T*θ)) volume 0 1)
    (hCap : ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
      ((S.filter fun p => X+T*θ < loc p ∧ loc p < X+Y+T*(1-θ)).card : ℝ) ≤ cap (Y+T-2*T*θ)) :
    (∑ p ∈ S, layerWeight X Y T (loc p)) ≤ ∫ θ in (0 : ℝ)..1, cap (Y+T-2*T*θ) := by
  classical
  let f (p : ι) (s : ℝ) := if s < layerWeight X Y T (loc p) then (1 : ℝ) else 0
  have hfi (p : ι) : IntervalIntegrable (f p) volume 0 1 := by
    have he : f p = (Set.Iio (layerWeight X Y T (loc p))).indicator (fun _ => (1 : ℝ)) := by
      funext s
      simp [f, indicator, Set.mem_Iio]
    rw [he]
    have h : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    exact ⟨h.1.indicator measurableSet_Iio,h.2.indicator measurableSet_Iio⟩
  calc
    _ = ∑ p ∈ S, ∫ θ in (0 : ℝ)..1, f p θ := by
      apply sum_congr rfl
      intro p _
      exact (levelIntegral (layerWeight_bounds hT).1 (layerWeight_bounds hT).2).symm
    _ = ∫ θ in (0 : ℝ)..1, ∑ p ∈ S, f p θ :=
      (intervalIntegral.integral_finsetSum fun p _ => hfi p).symm
    _ ≤ _ := by
      have hsum : IntervalIntegrable (fun s => ∑ p ∈ S, f p s) volume 0 1 := by
        have he : (fun s => ∑ p ∈ S, f p s) = ∑ p ∈ S, f p := by
          funext s
          exact (Finset.sum_apply s S f).symm
        rw [he]
        exact IntervalIntegrable.sum S (fun p _ => hfi p)
      apply intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one hsum hInt
      intro s hs
      unfold f
      simp_rw [layerWeight_gt_iff hT hTY hs]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact hCap s hs

/-- Decreasing affine change of variables from the layer height to the
section width. The density then divides this expression by Y. -/
theorem layerIntegral_eq (cap : ℝ → ℝ) {Y T : ℝ} (hT : 0 < T) :
    (∫ θ in (0 : ℝ)..1, cap (Y+T-2*T*θ)) =
      (∫ u in Y-T..Y+T, cap u)/(2*T) := by
  have hc : -(2*T) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hT.ne')
  calc
    _ = ∫ θ in (0 : ℝ)..1, cap (-(2*T)*θ+(Y+T)) := by
      apply intervalIntegral.integral_congr
      intro θ _
      exact congrArg cap (by ring : Y+T-2*T*θ = -(2*T)*θ+(Y+T))
    _ = (-(2*T))⁻¹ • ∫ u in -(2*T)*0+(Y+T)..-(2*T)*1+(Y+T), cap u :=
      intervalIntegral.integral_comp_mul_add cap hc (Y+T)
    _ = _ := by
      rw [show -(2*T)*0+(Y+T) = Y+T by ring,
        show -(2*T)*1+(Y+T) = Y-T by ring,
        intervalIntegral.integral_symm (Y-T) (Y+T)]
      simp only [smul_eq_mul, inv_neg, neg_mul_neg, div_eq_mul_inv]
      rw [mul_comm]

end
end Legendre.P2.Smooth.Wheel
