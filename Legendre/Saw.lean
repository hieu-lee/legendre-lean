import Legendre.KusminLandau
import Legendre.Fejer

/-!
# Weighted floor discrepancy via finite Fourier sums

The center of each floor error is approximated with a sine polynomial.
All residual charges are paid simultaneously by the same frequencies
applied to the absolute weights. The truncation error and the difference
between two sine polynomials need only a full-frequency total.
-/

open Finset Real Legendre.Fejer
namespace Legendre.Reciprocal

variable {ι : Type*} {S : Finset ι} {w x : ι → ℝ} {H : ℕ} {B : ℝ}

noncomputable def harmonic (H : ℕ) := ∑ h ∈ Icc 1 H, (1:ℝ)/h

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
  simp only [Nat.cast_one,div_one] at h
  unfold harmonic
  exact h

private theorem taper_bounds {q h : ℕ} (hh : h ∈ Ico 1 q) :
    0 ≤ taper q h ∧ taper q h ≤ 1 := by
  have hp : (h:ℝ) < q := by exact_mod_cast (mem_Ico.mp hh).2
  have hq : (0:ℝ) < q := lt_of_le_of_lt (Nat.cast_nonneg _) hp
  exact ⟨div_nonneg (sub_nonneg.mpr hp.le) hq.le,
    (div_le_iff₀ hq).mpr (by linarith [Nat.cast_nonneg (α := ℝ) h])⟩

/-- A bound for the weighted oscillatory part of a Fejér kernel. -/
theorem kernel_oscillation
    (hs : (∑ j ∈ Icc 1 H, ‖∑ i ∈ S, (w i:ℂ)*e (j*x i)‖) ≤ B)
    {q : ℕ} (hqh : q ≤ H) :
    |∑ i ∈ S, w i * (kernel q (x i)-1)| ≤ 2*B := by
  have he : (∑ i ∈ S, w i * (kernel q (x i)-1)) =
      2 * ∑ j ∈ Ico 1 q, taper q j * ∑ i ∈ S, w i * Real.cos (2*π*j*x i) := by
    simp only [kernel,add_sub_cancel_left,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hs)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hqh)) (fun _ _ _ => norm_nonneg _))
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hl,hu⟩ := taper_bounds hj
  rw [abs_mul,abs_of_nonneg hl]
  exact (mul_le_mul_of_nonneg_left (controls S w x j).1 hl).trans
    (mul_le_of_le_one_left (norm_nonneg _) hu)

/-- The residual of the order-H approximation uses only a single
frequency sum, even for arbitrarily short prefixes. -/
theorem wave_residual_of_sum (hH : 0 < H) (hw : (∑ i ∈ S, |w i|) ≤ (S.card:ℝ))
    (hs : (∑ j ∈ Icc 1 H, ‖∑ i ∈ S, (↑|w i|:ℂ)*e (j*x i)‖) ≤ B) :
    |∑ i ∈ S, w i * (Int.fract (x i)-1/2+wave H (x i))| ≤
      4/H * (S.card+2*B) * harmonic H := by
  have hp : (0:ℝ) < H := by exact_mod_cast hH
  have hav : (∑ i ∈ S, |w i| * average H (x i)) ≤
      (S.card+2*B)*harmonic H := by
    have he : (∑ i ∈ S, |w i| * average H (x i)) =
        ∑ q ∈ Icc 1 H, (∑ i ∈ S, |w i| * kernel q (x i)) / q := by
      simp only [average,div_eq_mul_inv,mul_sum,sum_mul,mul_assoc]
      rw [sum_comm]
    rw [he,harmonic,mul_sum]
    refine sum_le_sum fun q hq => ?_
    have hb := (le_abs_self _).trans
      (kernel_oscillation (w:=fun i => |w i|) hs (mem_Icc.mp hq).2)
    simp only [mul_sub,mul_one,sum_sub_distrib] at hb
    rw [←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by linarith only [hb,hw]) (by positivity)
  rw [mul_assoc (4/(H:ℝ))]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hav (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (approximation hH _) (abs_nonneg _)).trans_eq (by ring)

theorem wave_residual (hH : 0 < H) (hw : ∀ i ∈ S, |w i| ≤ 1)
    (hs : (∑ j ∈ Icc 1 H, ‖∑ i ∈ S, (↑|w i|:ℂ)*e (j*x i)‖) ≤ B) :
    |∑ i ∈ S, w i * (Int.fract (x i)-1/2+wave H (x i))| ≤
      4/H * (S.card+2*B) * harmonic H :=
  wave_residual_of_sum hH
    (by simpa only [nsmul_eq_mul,mul_one] using sum_le_card_nsmul S (fun i => |w i|) 1 hw) hs

private noncomputable def coefficient (q j : ℕ) :=
  if j < q then taper q j / (π*j) else 0

private theorem padded {F : ℕ} (h : H ≤ F) (z : ℝ) :
    wave H z = ∑ j ∈ Ico 1 F, coefficient H j * Real.sin (2*π*j*z) := by
  refine Eq.trans ?_ (sum_subset (Ico_subset_Ico_right (a:=1) h) ?_)
  · exact sum_congr rfl fun j hj => by rw [coefficient,ite_eq_left (mem_Ico.mp hj).2]
  · intro j hj hj'
    rw [coefficient,ite_eq_right (fun hl => hj' (mem_Ico.mpr ⟨(mem_Ico.mp hj).1,hl⟩)),zero_mul]

private theorem coefficient_bound {j : ℕ} (hj : j ∈ Ico 1 H) :
    |coefficient H j| ≤ 1/(j:ℝ) := by
  have hp : (0:ℝ) < j := by exact_mod_cast (mem_Ico.mp hj).1
  obtain ⟨hl,hu⟩ := taper_bounds hj
  rw [coefficient,ite_eq_left (mem_Ico.mp hj).2,abs_of_nonneg (by positivity)]
  exact div_le_div₀ zero_le_one hu hp (le_mul_of_one_le_left hp.le (by linarith [Real.two_le_pi]))

private theorem gap_bound {F j : ℕ} (hH : 0 < H) (hHF : H ≤ F) (hj : j ∈ Ico 1 F) :
    |coefficient F j - coefficient H j| ≤ 1/(H:ℝ) := by
  have hp : (0:ℝ) < j := by exact_mod_cast (mem_Ico.mp hj).1
  have hh : (0:ℝ) < H := by exact_mod_cast hH
  by_cases h : j < H
  · have hf : (H:ℝ) ≤ F := by exact_mod_cast hHF
    have hf' := hh.trans_le hf
    have hπ := Real.pi_pos
    rw [coefficient,coefficient,ite_eq_left (mem_Ico.mp hj).2,ite_eq_left h,taper,taper]
    rw [show (((F:ℝ)-j)/F)/(π*j) - ((H-j:ℝ)/H)/(π*j) = (1/(H:ℝ)-1/F)/π by
      field_simp; ring]
    have hu := one_div_le_one_div_of_le hh hf
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu) hπ.le)]
    exact (div_le_self (sub_nonneg.mpr hu) (by linarith [Real.two_le_pi])).trans
      (sub_le_self _ (by positivity))
  · rw [show coefficient H j = 0 by rw [coefficient,ite_eq_right h],sub_zero]
    exact (coefficient_bound hj).trans (one_div_le_one_div_of_le hh
      (by exact_mod_cast le_of_not_gt h))

private theorem sine_bound (d : ℕ → ℝ) :
    |∑ i ∈ S, w i * ∑ j ∈ Ico 1 H, d j * Real.sin (2*π*j*x i)| ≤
      ∑ j ∈ Ico 1 H, |d j| * ‖∑ i ∈ S, (w i:ℂ)*e (j*x i)‖ := by
  simp only [mul_sum]
  rw [sum_comm]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have he : (∑ i ∈ S, w i * (d j * Real.sin (2*π*j*x i))) =
      d j * ∑ i ∈ S, w i * Real.sin (2*π*j*x i) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,abs_mul]
  exact mul_le_mul_of_nonneg_left (controls S w x j).2 (abs_nonneg _)

/-- Subtracting the coarser wave makes every Fourier coefficient at
most 1/H, including those below H. -/
theorem wave_correction {F : ℕ} (hH : 0 < H) (hHF : H ≤ F)
    (hs : (∑ j ∈ Icc 1 F, ‖∑ i ∈ S, (w i:ℂ)*e (j*x i)‖) ≤ B) :
    |∑ i ∈ S, w i * (wave F (x i)-wave H (x i))| ≤ B/H := by
  let d := fun j => coefficient F j - coefficient H j
  have he (i : ι) : wave F (x i)-wave H (x i) =
      ∑ j ∈ Ico 1 F, d j * Real.sin (2*π*j*x i) := by
    rw [padded (le_refl F),padded hHF,←sum_sub_distrib]
    exact sum_congr rfl fun j _ => (sub_mul _ _ _).symm
  simp_rw [he]
  refine (sine_bound d).trans ?_
  rw [div_eq_mul_inv,mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (H:ℝ)⁻¹))
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self
    (by intros; positivity))
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa only [one_div] using gap_bound hH hHF hj

/-- Control signed floor errors using the same frequencies twice, once
for the signed weights and once for their absolute values. -/
theorem saw_bound (hH : 0 < H) (hB : 0 ≤ B) (hw : ∀ i ∈ S, |w i| ≤ 1)
    (hs : ∀ h ∈ Icc 1 H, ‖∑ i ∈ S, (w i:ℂ) * e (h * x i)‖ ≤ B)
    (ha : ∀ h ∈ Icc 1 H, ‖∑ i ∈ S, (↑|w i|:ℂ) * e (h * x i)‖ ≤ B) :
    |∑ i ∈ S, w i * (Int.fract (x i)-1/2)| ≤
      16 * (S.card / (H:ℝ) + B) * harmonic H := by
  have hs' : (∑ j ∈ Icc 1 H, ‖∑ i ∈ S, (↑|w i|:ℂ)*e (j*x i)‖) ≤ H*B := by
    simpa only [nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] using sum_le_card_nsmul _ _ _ ha
  have hwave : |∑ i ∈ S, w i * wave H (x i)| ≤ B*harmonic H := by
    simp_rw [padded (le_refl H)]
    refine (sine_bound _).trans ?_
    rw [harmonic,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg Ico_subset_Icc_self (by intros; positivity))
    refine sum_le_sum fun j hj => ?_
    rw [mul_comm B]
    exact mul_le_mul (coefficient_bound hj) (hs j (Ico_subset_Icc_self hj)) (norm_nonneg _) (by positivity)
  have he := wave_residual hH hw hs'
  conv_lhs at he => simp only [mul_add,sum_add_distrib]
  refine le_trans (b:=|(∑ i ∈ S, w i * (Int.fract (x i)-1/2)) + ∑ i ∈ S, w i * wave H (x i)| +
    |∑ i ∈ S, w i * wave H (x i)|) ?_ ((add_le_add he hwave).trans ?_)
  · simpa only [add_sub_cancel_right] using
      abs_sub ((∑ i ∈ S, w i * (Int.fract (x i)-1/2)) + ∑ i ∈ S, w i * wave H (x i))
        (∑ i ∈ S, w i * wave H (x i))
  · rw [←add_mul]
    apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans (harmonic_one hH))
    have hp : (0:ℝ) < H := by exact_mod_cast hH
    field_simp
    linarith only [mul_nonneg hB hp.le,Nat.cast_nonneg (α:=ℝ) S.card]

end Legendre.Reciprocal
