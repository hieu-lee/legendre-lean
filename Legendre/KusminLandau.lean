import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Discrete Kusmin–Landau estimate

The phase has decreasing forward drops. On a consecutive block for
which the drops stay away from integers, divide each difference by
its phase increment. The imaginary part of the reciprocal is a
monotone cotangent; its total variation costs only the two endpoints.
-/

open Finset Complex Real
open scoped ComplexConjugate

namespace Legendre.Reciprocal

noncomputable def e (x : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * x) * Complex.I)

@[simp] theorem norm_e (x : ℝ) : ‖e x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem e_add (x y : ℝ) : e (x+y) = e x * e y := by
  rw [e,e,e,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

theorem e_neg (x : ℝ) : e (-x) = conj (e x) := by
  rw [e,e,← Complex.exp_conj]
  have hc : conj (2:ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
  simp [hc]

@[simp] theorem e_nat (k : ℕ) : e k = 1 := by
  unfold e
  push_cast
  rw [show 2 * (π:ℂ) * k * I = k * (2 * π * I) by ring, Complex.exp_nat_mul_two_pi_mul_I]

private noncomputable def ct (x : ℝ) : ℝ := Real.cos (π*x) / Real.sin (π*x)
private noncomputable def w (x : ℝ) : ℂ := 1 - I * ct x

private theorem sine_lower {t δ : ℝ} (hd : 0 < δ) (hl : δ ≤ t) (hu : t ≤ 1 - δ) :
    2 * δ ≤ Real.sin (π*t) := by
  by_cases hh : t ≤ 1/2
  · have h := Real.le_sin_mul (by linarith : 0 ≤ 2*t) (by linarith)
    rw [show π/2 * (2*t) = π*t by ring] at h
    linarith
  · have h := Real.le_sin_mul (by linarith : 0 ≤ 2*(1-t)) (by linarith)
    rw [show π/2 * (2*(1-t)) = π-π*t by ring,Real.sin_pi_sub] at h
    linarith

private theorem ct_bound {t δ : ℝ} (hd : 0 < δ) (hl : δ ≤ t) (hu : t ≤ 1 - δ) :
    |ct t| ≤ 1 / (2*δ) := by
  rw [ct, abs_div]
  exact div_le_div₀ zero_le_one (Real.abs_cos_le_one _) (by positivity)
    ((sine_lower hd hl hu).trans (le_abs_self _))

private theorem ct_anti {t u δ : ℝ} (hd : 0 < δ) (hl : δ ≤ t) (h : t ≤ u)
    (hu : u ≤ 1 - δ) : ct u ≤ ct t := by
  have ht := (show 0 < 2*δ by positivity).trans_le (sine_lower hd hl (h.trans hu))
  have hu' := (show 0 < 2*δ by positivity).trans_le (sine_lower hd (hl.trans h) hu)
  rw [ct, ct, div_le_div_iff₀ hu' ht]
  have hs : 0 ≤ Real.sin (π*u - π*t) := by
    rw [← mul_sub]
    apply Real.sin_nonneg_of_nonneg_of_le_pi
    · exact mul_nonneg Real.pi_pos.le (sub_nonneg.mpr h)
    · exact mul_le_of_le_one_right Real.pi_pos.le (by linarith)
  rw [Real.sin_sub] at hs
  linarith

private theorem w_identity {t : ℝ} (ht : 0 < Real.sin (π*t)) :
    w t * (1 - e (-t)) = 2 := by
  unfold w ct e
  rw [show 2 * π * -t = -(2*(π*t)) by ring, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg,Real.sin_neg,Real.cos_two_mul,Real.sin_two_mul]
  have h := Real.sin_sq_add_cos_sq (π*t)
  apply Complex.ext <;> simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.re_ofNat,Complex.im_ofNat] <;> field_simp <;>
    nlinarith [congrArg (fun x => Real.cos (π*t) * x) h]

private theorem w_norm (t : ℝ) : ‖w t‖ ≤ 1 + |ct t| := by
  simpa only [w,norm_mul,Complex.norm_I,one_mul,norm_one,Complex.norm_real,Real.norm_eq_abs]
    using norm_sub_le (1:ℂ) (I * ct t)

private theorem variation {s t : ℝ} (h : ct s ≤ ct t) : ‖w t - w s‖ = ct t - ct s := by
  have he : w t - w s = -I * ↑(ct t - ct s) := by
    rw [w,w,Complex.ofReal_sub]
    ring
  rw [he, norm_mul, norm_neg, Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr h)]

private theorem phase_step {x y t : ℝ} {k : ℕ} (ht : x-y-k = t)
    (hs : 0 < Real.sin (π*t)) : 2*e x + w t*e y = w t*e x := by
  have hy : e y = e x * e (-t) := by
    have h : y + k = x + -t := by linarith
    have he := congrArg e h
    rwa [e_add, e_add, e_nat,mul_one] at he
  rw [hy,← w_identity hs]
  ring

private theorem telescoping (f t : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b)
    (step : ∀ i ∈ Icc a b, 2 * e (f i) + w (t i) * e (f (i+1)) = w (t i) * e (f i))
    (mono : ∀ i ∈ Ico a b, ct (t i) ≤ ct (t (i+1))) :
    ‖2 * ∑ i ∈ Icc a b, e (f i) + w (t b) * e (f (b+1))‖ ≤
      ‖w (t a)‖ + ct (t b) - ct (t a) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [Icc_self, sum_singleton,step a (mem_Icc.mpr ⟨le_rfl,le_rfl⟩),
      norm_mul,norm_e,mul_one,add_sub_cancel_right]
  | succ b hb ih =>
    have hprev := ih (fun i h => step i (Icc_subset_Icc le_rfl (Nat.le_succ b) h))
      (fun i h => mono i (Ico_subset_Ico le_rfl (Nat.le_succ b) h))
    have hstep := step (b+1) (mem_Icc.mpr ⟨Nat.le_succ_of_le hb,le_rfl⟩)
    have hvar := variation (mono b (mem_Ico.mpr ⟨hb,Nat.lt_succ_self _⟩))
    rw [sum_Icc_succ_top (Nat.le_succ_of_le hb), mul_add,add_assoc,hstep]
    let S := 2 * ∑ i ∈ Icc a b, e (f i)
    have he : S + w (t (b+1)) * e (f (b+1)) =
        S + w (t b) * e (f (b+1)) + (w (t (b+1)) - w (t b)) * e (f (b+1)) := by ring
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_e,mul_one,hvar]
    change ‖S + w (t b) * e (f (b+1))‖ ≤ _ at hprev
    linarith only [hprev]

/-- First derivative estimate in difference form. The values of the
forward drops must stay inside one open unit cell. -/
theorem kusmin_landau (f : ℕ → ℝ) {a b k : ℕ} (hab : a ≤ b) {δ : ℝ} (hd : 0 < δ)
    (cell : ∀ i ∈ Icc a b, δ ≤ f i - f (i+1) - k ∧ f i - f (i+1) - k ≤ 1 - δ)
    (dec : ∀ i ∈ Ico a b, f (i+1) - f (i+2) ≤ f i - f (i+1)) :
    ‖∑ i ∈ Icc a b, e (f i)‖ ≤ 2/δ := by
  let t (i : ℕ) := f i - f (i+1) - k
  have hc : ∀ i ∈ Icc a b, δ ≤ t i ∧ t i ≤ 1 - δ := cell
  have step (i : ℕ) (hi : i ∈ Icc a b) :
      2 * e (f i) + w (t i) * e (f (i+1)) = w (t i) * e (f i) :=
    phase_step (k := k) rfl ((show 0 < 2*δ by positivity).trans_le
      (sine_lower hd (hc i hi).1 (hc i hi).2))
  have mono (i : ℕ) (hi : i ∈ Ico a b) : ct (t i) ≤ ct (t (i+1)) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    exact ct_anti hd (hc _ (mem_Icc.mpr ⟨Nat.le_succ_of_le hl,hu⟩)).1
      (sub_le_sub_right (dec i hi) _) (hc _ (mem_Icc.mpr ⟨hl,hu.le⟩)).2
  have h := telescoping f t hab step mono
  let S := 2 * ∑ i ∈ Icc a b, e (f i)
  let B := w (t b) * e (f (b+1))
  have hsum : ‖S‖ ≤ ‖S+B‖ + ‖B‖ := by simpa only [add_sub_cancel_right] using norm_sub_le (S+B) B
  have hB : ‖B‖ = ‖w (t b)‖ := by unfold B; rw [norm_mul,norm_e,mul_one]
  rw [hB] at hsum
  change ‖S+B‖ ≤ _ at h
  have ha := hc a (mem_Icc.mpr ⟨le_rfl,hab⟩)
  have hb := hc b (mem_Icc.mpr ⟨hab,le_rfl⟩)
  have h₁ := ct_bound hd ha.1 ha.2
  have h₂ := ct_bound hd hb.1 hb.2
  have hpos : (1:ℝ) ≤ 1/δ := (le_div_iff₀ hd).mpr (by linarith)
  have hS : ‖S‖ = 2 * ‖∑ i ∈ Icc a b, e (f i)‖ := by
    unfold S
    rw [norm_mul]
    norm_num
  have he : 1/(2*δ) = (1/δ)/2 := by ring
  have he' : (2:ℝ)/δ = 2*(1/δ) := by ring
  linarith only [h,hS,hsum,h₁,h₂,he,he',hpos,w_norm (t a),w_norm (t b),
    le_abs_self (ct (t b)),neg_le_abs (ct (t a))]

end Legendre.Reciprocal
