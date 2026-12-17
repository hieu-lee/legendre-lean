import Legendre.KusminLandau
import Legendre.Fejer

/-!
# Weighted floor discrepancy via finite Fourier sums

The center of each floor error is approximated with a sine polynomial.
All residual charges are paid simultaneously by the same frequencies
applied to the absolute weights. Only a prefix mean is required: the
harmonic charge follows by discrete summation by parts.
-/

open Finset Real Legendre.Fejer
namespace Legendre.Reciprocal

variable {ι : Type*} {S : Finset ι} {w x : ι → ℝ} {H : ℕ} {B : ℝ}

noncomputable def harmonic (H : ℕ) := ∑ h ∈ Icc 1 H, (1:ℝ)/h

private def bounded (S : Finset ι) (w x : ι → ℝ) (H : ℕ) (B : ℝ) :=
  ∀ q : ℕ, 1 ≤ q → q ≤ H →
    ∑ h ∈ Icc 1 q, ‖∑ i ∈ S, (w i:ℂ) * e (h * x i)‖ ≤ (q:ℝ)*B

private theorem controls (S : Finset ι) (w x : ι → ℝ) (j : ℕ) :
    let b := ‖∑ i ∈ S, (w i:ℂ) * e (j * x i)‖
    |∑ i ∈ S, w i * Real.cos (2*π*j*x i)| ≤ b ∧
    |∑ i ∈ S, w i * Real.sin (2*π*j*x i)| ≤ b := by
  let z := ∑ i ∈ S, (w i:ℂ) * e (j * x i)
  simpa only [e,z,Complex.re_sum,Complex.im_sum,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im,zero_mul,sub_zero,add_zero,← mul_assoc] using
    And.intro (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

theorem harmonic_one (hH : 0 < H) : 1 ≤ harmonic H := by
  have h := single_le_sum (f := fun h : ℕ => (1:ℝ)/h) (s := Icc 1 H)
    (fun _ _ => by positivity) (mem_Icc.mpr ⟨le_rfl,hH⟩)
  simpa only [Nat.cast_one,div_one] using h

private theorem taper_bounds {q h : ℕ} (hh : h ∈ Ico 1 q) :
    0 ≤ taper q h ∧ taper q h ≤ 1 := by
  have hp : (h:ℝ) < q := by exact_mod_cast (mem_Ico.mp hh).2
  have hq : (0:ℝ) < q := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  exact ⟨div_nonneg (sub_nonneg.mpr hp.le) hq.le,
    (div_le_iff₀ hq).mpr (by linarith [Nat.cast_nonneg (α := ℝ) h])⟩

/-- Keep the residual prefix deficit in the induction. -/
private theorem prefix_harmonic {f : ℕ → ℝ}
    (h : ∀ q : ℕ, 1 ≤ q → q ≤ H → ∑ j ∈ Icc 1 q, f j ≤ (q:ℝ)*B) :
    (∑ j ∈ Icc 1 H, f j * (1/(j:ℝ))) ≤ B * harmonic H := by
  let gap (q : ℕ) := (∑ j ∈ Icc 1 q, f j*(1/(j:ℝ))) - B*harmonic q
  have hh (q : ℕ) (hq : q ≤ H) :
      gap q ≤ 0 ∧ q * gap q ≤ (∑ j ∈ Icc 1 q, f j) - q*B := by
    induction q with
    | zero => norm_num [gap,harmonic]
    | succ q ih =>
      obtain ⟨hl,hu⟩ := ih (by omega)
      have hp : (0:ℝ) < q+1 := by positivity
      have he : (q+1:ℝ)*gap (q+1) = ((q:ℝ)+1)*gap q + f (q+1) - B := by
        unfold gap harmonic
        rw [sum_Icc_succ_top (by omega),sum_Icc_succ_top (by omega),Nat.cast_succ]
        field_simp
        ring
      have ht : (↑(q+1:ℕ):ℝ)*gap (q+1) ≤ (∑ j ∈ Icc 1 (q+1), f j) - (↑(q+1:ℕ):ℝ)*B := by
        rw [Nat.cast_succ,he,sum_Icc_succ_top (by omega)]
        linarith only [hl,hu]
      exact ⟨nonpos_of_mul_nonpos_right
        (ht.trans (sub_nonpos.mpr (h _ (by omega) hq))) (by positivity),ht⟩
  exact sub_nonpos.mp (hh H le_rfl).1

private theorem wave_bound (h : bounded S w x H B) :
    |∑ i ∈ S, w i * wave H (x i)| ≤ B * harmonic H := by
  have he : (∑ i ∈ S, w i * wave H (x i)) =
      ∑ j ∈ Ico 1 H, (taper H j / (π*j)) * ∑ i ∈ S, w i * Real.sin (2*π*j*x i) := by
    simp only [wave,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (prefix_harmonic h))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
    (fun _ _ _ => by positivity))
  refine sum_le_sum fun j hj => ?_
  have h₁ := (controls S w x j).2
  have hp : (0:ℝ) < j := by exact_mod_cast (mem_Ico.mp hj).1
  obtain ⟨hl,hu⟩ := taper_bounds hj
  have h₂ : taper H j / (π*j) ≤ 1/j :=
    div_le_div₀ zero_le_one hu hp (le_mul_of_one_le_left hp.le (by linarith [Real.two_le_pi]))
  rw [abs_mul, abs_of_nonneg (div_nonneg hl (mul_nonneg Real.pi_pos.le hp.le)), mul_comm _ (1/(j:ℝ))]
  exact mul_le_mul h₂ h₁ (abs_nonneg _) (by positivity)

private theorem kernel_bound (hw : ∀ i ∈ S, w i ≤ 1) (h : bounded S w x H B)
    {q : ℕ} (hq : 1 ≤ q) (hqh : q ≤ H) : (∑ i ∈ S, w i * kernel q (x i)) ≤ S.card + 2*q*B := by
  have he : (∑ i ∈ S, w i * kernel q (x i)) =
      (∑ i ∈ S, w i) + 2 * ∑ j ∈ Ico 1 q, taper q j * ∑ i ∈ S, w i * Real.cos (2*π*j*x i) := by
    simp only [kernel,mul_add,mul_one,mul_sum,sum_add_distrib]
    apply congrArg ((∑ i ∈ S, w i) + ·)
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  have h₀ : (∑ i ∈ S, w i) ≤ (S.card:ℝ) := by
    simpa only [nsmul_eq_mul,mul_one] using sum_le_card_nsmul S w 1 hw
  have h₁ (j : ℕ) (hj : j ∈ Ico 1 q) :
      taper q j * (∑ i ∈ S, w i * Real.cos (2*π*j*x i)) ≤
        ‖∑ i ∈ S, (w i:ℂ)*e (j*x i)‖ := by
    have hc := (controls S w x j).1
    obtain ⟨hl,hu⟩ := taper_bounds hj
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hc) hl).trans
      (mul_le_of_le_one_left (norm_nonneg _) hu)
  have hc := sum_le_sum h₁
  have h₂ := hc.trans ((sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
    (fun _ _ _ => norm_nonneg _)).trans (h q hq hqh))
  rw [he]
  linarith only [h₀,h₂]

private theorem average_bound (hw : ∀ i ∈ S, w i ≤ 1)
    (h : bounded S w x H B) :
    (∑ i ∈ S, w i * average H (x i)) ≤ S.card * harmonic H + 2*H*B := by
  have he : (∑ i ∈ S, w i * average H (x i)) =
      ∑ q ∈ Icc 1 H, (∑ i ∈ S, w i * kernel q (x i)) / q := by
    simp only [average,div_eq_mul_inv,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  have hf : S.card * harmonic H + 2*H*B =
      ∑ q ∈ Icc 1 H, (S.card * (1/(q:ℝ)) + 2*B) := by
    rw [sum_add_distrib,sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,
      harmonic,mul_sum]
    ring
  rw [he,hf]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hl,hu⟩ := mem_Icc.mp hq
  have hp : (0:ℝ) < q := by exact_mod_cast hl
  refine (div_le_div_of_nonneg_right (kernel_bound hw h hl hu) hp.le).trans_eq ?_
  field_simp

/-- Control signed floor errors from a mean bound for all frequency
prefixes. Individual frequencies may exceed the mean. -/
theorem saw_mean_bound (hH : 0 < H) (hB : 0 ≤ B) (hw : ∀ i ∈ S, |w i| ≤ 1)
    (hs : ∀ q : ℕ, 1 ≤ q → q ≤ H → ∑ h ∈ Icc 1 q, ‖∑ i ∈ S, (w i:ℂ) * e (h * x i)‖ ≤ (q:ℝ)*B)
    (ha : ∀ q : ℕ, 1 ≤ q → q ≤ H → ∑ h ∈ Icc 1 q, ‖∑ i ∈ S, (↑|w i|:ℂ) * e (h * x i)‖ ≤ (q:ℝ)*B) :
    |∑ i ∈ S, w i * (Int.fract (x i)-1/2)| ≤
      16 * (S.card / (H:ℝ) + B) * harmonic H := by
  let X := ∑ i ∈ S, w i * (Int.fract (x i)-1/2)
  let Y := ∑ i ∈ S, w i * wave H (x i)
  have hp : (0:ℝ) < H := by exact_mod_cast hH
  have hres : |X+Y| ≤ 4/H * ∑ i ∈ S, |w i| * average H (x i) := by
    unfold X Y
    rw [← sum_add_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← mul_add,abs_mul]
    exact (mul_le_mul_of_nonneg_left (approximation hH _) (abs_nonneg _)).trans_eq (by ring)
  have h₁ := hres.trans (mul_le_mul_of_nonneg_left (average_bound (w := fun i => |w i|)
    hw ha) (by positivity))
  have h₂ : |Y| ≤ B * harmonic H := wave_bound hs
  have h₃ : |X| ≤ |X+Y| + |Y| := by
    simpa only [add_sub_cancel_right] using abs_sub (X+Y) Y
  refine (h₃.trans (add_le_add h₁ h₂)).trans ?_
  have hhh := harmonic_one hH
  have h₄ := mul_le_mul_of_nonneg_left hhh (mul_nonneg hB hp.le)
  have h₅ := mul_nonneg (Nat.cast_nonneg (α := ℝ) S.card) (zero_le_one.trans hhh)
  field_simp
  linarith only [h₄,h₅,mul_nonneg hB hp.le]

private theorem pointwise_mean
    (h : ∀ j ∈ Icc 1 H, ‖∑ i ∈ S, (w i:ℂ)*e (j*x i)‖ ≤ B) :
    bounded S w x H B := by
  intro q _ hq
  have hh (j : ℕ) (hj : j ∈ Icc 1 q) := h j (Icc_subset_Icc_right hq hj)
  simpa only [nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] using sum_le_card_nsmul _ _ _ hh

/-- Control signed floor errors using the same frequencies twice, once
for the signed weights and once for their absolute values. -/
theorem saw_bound (hH : 0 < H) (hB : 0 ≤ B) (hw : ∀ i ∈ S, |w i| ≤ 1)
    (hs : ∀ h ∈ Icc 1 H, ‖∑ i ∈ S, (w i:ℂ) * e (h * x i)‖ ≤ B)
    (ha : ∀ h ∈ Icc 1 H, ‖∑ i ∈ S, (↑|w i|:ℂ) * e (h * x i)‖ ≤ B) :
    |∑ i ∈ S, w i * (Int.fract (x i)-1/2)| ≤
      16 * (S.card / (H:ℝ) + B) * harmonic H := by
  exact saw_mean_bound hH hB hw (pointwise_mean hs) (pointwise_mean (w:=fun i => |w i|) ha)

end Legendre.Reciprocal
