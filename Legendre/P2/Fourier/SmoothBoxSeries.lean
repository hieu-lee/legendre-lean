-- Adapted from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G20/SmoothBoxSeries.lean
-- at commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- https://github.com/bernkastel299792458/legendre-almost-primes
import Legendre.P2.Fourier.BoxFrequency
import Legendre.P2.Fourier.Series

/-! S8/CERT_S8 §1. Sum the integrated sine series over the original finite
box, with its complex separated weights, then subtract the two translates. -/

namespace Legendre.P2.Fourier
open Vaaler (saw)
open MeasureTheory
open scoped BigOperators
noncomputable section

private lemma integrate_weighted {ι : Type*} (F : Finset ι) (w : ι → ℂ)
    (f : ι → ℝ → ℝ) (s : ℝ) (hf : ∀ p ∈ F, IntervalIntegrable (f p) volume 0 s) :
    IntervalIntegrable (fun t => ∑ p ∈ F, w p * (f p t : ℂ)) volume 0 s ∧
    (∫ t in (0:ℝ)..s, ∑ p ∈ F, w p * (f p t : ℂ)) =
      ∑ p ∈ F, w p * Complex.ofReal (∫ t in (0:ℝ)..s, f p t) := by
  have hw (p) (hp : p ∈ F) : IntervalIntegrable (fun t => w p * (f p t : ℂ)) volume 0 s := by
    apply IntervalIntegrable.const_mul
    exact ⟨(hf p hp).1.ofReal, (hf p hp).2.ofReal⟩
  constructor
  · simpa only [Finset.sum_fn] using IntervalIntegrable.sum F hw
  · rw [intervalIntegral.integral_finsetSum hw]
    simp only [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]

private theorem hasSum_sawBox (r : FourierBox) (a b : ℕ → ℂ) (X s θ : ℝ) :
    IntervalIntegrable (fun t => sawSum r.left r.right a b (X+t) θ) volume 0 s ∧
    HasSum (fun i : ℕ => -(∫ t in (0:ℝ)..s, trigBox r a b Real.sin (i+1) (X+t) θ) /
        ((Real.pi*(i+1:ℕ) : ℝ) : ℂ))
      (∫ t in (0:ℝ)..s, sawSum r.left r.right a b (X+t) θ) := by
  let F := r.left ×ˢ r.right
  let w (p : ℕ × ℕ) := a p.1 * b p.2
  let d (p : ℕ × ℕ) : ℝ := (p.1 : ℝ) * p.2
  let φ (p : ℕ × ℕ) (t : ℝ) := (X+t)/d p + θ
  let f (p : ℕ × ℕ) (t : ℝ) := saw (φ p t)
  let g (i : ℕ) (p : ℕ × ℕ) (t : ℝ) := Real.sin (2*Real.pi*(i+1:ℕ)*φ p t)
  let D (i : ℕ) : ℝ := Real.pi*(i+1:ℕ)
  have hf (p) (hp : p ∈ F) : IntervalIntegrable (f p) volume 0 s :=
    intervalIntegrable_saw_shift _ X θ s
  have hg (i p) : IntervalIntegrable (g i p) volume 0 s := by
    apply Continuous.intervalIntegrable
    dsimp [g, φ]
    fun_prop
  have hfi := integrate_weighted F w f s hf
  have hgi (i) := (integrate_weighted F w (g i) s (fun p _ => hg i p)).2
  have hd (p : ℕ × ℕ) (hp : p ∈ F) : 0 < d p := by
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp hp
    exact mul_pos (r.hu.trans_le (r.u_mem p.1 hu).1) (r.hv.trans_le (r.v_mem p.2 hv).1)
  have hpoint (p) (hp : p ∈ F) :
      HasSum (fun i => w p * ((-(∫ t in (0:ℝ)..s, g i p t)/D i : ℝ) : ℂ))
        (w p * Complex.ofReal (∫ t in (0:ℝ)..s, f p t)) :=
    (Complex.hasSum_ofReal.mpr (hasSum_saw_shift (d p) X θ s (hd p hp))).mul_left (w p)
  have he (t : ℝ) : sawSum r.left r.right a b (X+t) θ = ∑ p ∈ F, w p * (f p t : ℂ) := by
    simp only [F, w, f, φ, d, sawSum, Finset.sum_product]
  have he' (i : ℕ) (t : ℝ) :
      trigBox r a b Real.sin (i+1) (X+t) θ = ∑ p ∈ F, w p * (g i p t : ℂ) := by
    simp only [F, w, g, φ, d, trigBox, Finset.sum_product]
  simp_rw [he, he']
  refine ⟨hfi.1, ?_⟩
  rw [hfi.2]
  convert hasSum_sum hpoint using 1
  funext i
  rw [hgi i]
  simp only [Complex.ofReal_div, Complex.ofReal_neg, Finset.sum_neg_distrib,
    ← mul_div_assoc, mul_neg, D, ← Finset.sum_div]

theorem hasSum_sawBox_diff (r : FourierBox) (a b : ℕ → ℂ) (X l s θ : ℝ) :
    HasSum (fun i : ℕ => -(∫ t in (0:ℝ)..s,
        trigBox r a b Real.sin (i+1) (X+t) θ - trigBox r a b Real.sin (i+1) (X+l+t) θ) /
        ((Real.pi*(i+1:ℕ) : ℝ) : ℂ))
      (∫ t in (0:ℝ)..s, sawSum r.left r.right a b (X+t) θ -
        sawSum r.left r.right a b (X+l+t) θ) := by
  obtain ⟨h₀, hS₀⟩ := hasSum_sawBox r a b X s θ
  obtain ⟨h₁, hS₁⟩ := hasSum_sawBox r a b (X+l) s θ
  have hI (k : ℕ) (y : ℝ) :
      IntervalIntegrable (fun t => trigBox r a b Real.sin k (y+t) θ) volume 0 s := by
    apply Continuous.intervalIntegrable
    unfold trigBox
    fun_prop
  rw [intervalIntegral.integral_sub h₀ h₁]
  convert hS₀.sub hS₁ using 1
  funext i
  rw [intervalIntegral.integral_sub (hI _ _) (hI _ _)]
  ring

private theorem residueError_eq_shift_average (X A B C m θ : ℝ) (hC : 0 < C)
    (hm : 0 < m) :
    residueError X A B (C*m) (-(C*m)*θ) =
      (∫ t in (0:ℝ)..B/C,
        saw ((X/C+t)/m+θ) - saw (((X+A)/C+t)/m+θ))/(B/C) := by
  let f (x : ℝ) := Int.fract ((x-(-(C*m)*θ))/(C*m)) -
    Int.fract ((x+A-(-(C*m)*θ))/(C*m))
  have ha : ∀ t : ℝ, f (C*t+X) = saw ((X/C+t)/m+θ) - saw (((X+A)/C+t)/m+θ) := by
    intro t
    unfold f saw
    rw [show (C*t+X-(-(C*m)*θ))/(C*m) = (X/C+t)/m+θ by field_simp; ring,
      show (C*t+X+A-(-(C*m)*θ))/(C*m) = ((X+A)/C+t)/m+θ by field_simp; ring]
    ring
  simp_rw [← ha]
  rw [intervalIntegral.integral_comp_mul_add f hC.ne',
    mul_zero, zero_add, mul_div_cancel₀ _ hC.ne', add_comm B X, smul_eq_mul]
  change (∫ x in X..X+B, f x) / B = _
  by_cases hB : B = 0
  · simp [hB]
  · field_simp

/-- A common modulus factor is absorbed into the three length parameters
before the separated Fourier estimate. -/
theorem sum_residueError_eq_sawBox_avg (r : FourierBox) (a b : ℕ → ℝ)
    (X A B C θ : ℝ) (hC : 0 < C) :
    (↑(∑ u ∈ r.left, ∑ v ∈ r.right, a u*b v *
      residueError X A B (C*u*v) (-(C*u*v)*θ)) : ℂ) =
      (∫ t in (0:ℝ)..B/C, sawSum r.left r.right (fun u => a u) (fun v => b v) (X/C+t) θ -
        sawSum r.left r.right (fun u => a u) (fun v => b v) ((X+A)/C+t) θ) / (↑(B/C) : ℂ) := by
  let F := r.left ×ˢ r.right
  let w (p : ℕ × ℕ) : ℂ := ↑(a p.1*b p.2)
  let m (p : ℕ × ℕ) : ℝ := (p.1 : ℝ)*p.2
  let f (p : ℕ × ℕ) (t : ℝ) :=
    saw ((X/C+t)/m p+θ) - saw (((X+A)/C+t)/m p+θ)
  have hi (p : ℕ × ℕ) :
      IntervalIntegrable (f p) volume 0 (B/C) :=
    (intervalIntegrable_saw_shift _ _ _ _).sub (intervalIntegrable_saw_shift _ _ _ _)
  have hs (t : ℝ) :
      sawSum r.left r.right (fun u => a u) (fun v => b v) (X/C+t) θ -
        sawSum r.left r.right (fun u => a u) (fun v => b v) ((X+A)/C+t) θ =
        ∑ p ∈ F, w p * (f p t : ℂ) := by
    simp only [sawSum, F, w, m, f, Complex.ofReal_mul, Complex.ofReal_sub, Finset.sum_product,
      ← Finset.sum_sub_distrib, mul_sub]
  simp_rw [hs]
  rw [(integrate_weighted F w f (B/C) (fun p _ => hi p)).2, Finset.sum_div]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul]
  dsimp only [F]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  have hm : 0 < (u : ℝ)*v := mul_pos (r.hu.trans_le (r.u_mem u hu).1)
    (r.hv.trans_le (r.v_mem v hv).1)
  rw [mul_assoc C, residueError_eq_shift_average X A B C _ θ hC hm]
  simp only [Complex.ofReal_div, ← mul_div_assoc, w, f, m, Complex.ofReal_mul]

end
end Legendre.P2.Fourier
