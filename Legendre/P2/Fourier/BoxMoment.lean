import Legendre.P2.Fourier.Moment
import Legendre.P2.Fourier.Lattice
import Legendre.P2.Fourier.Harmonic

/-! The reciprocal second moment with its four row contributions. -/

namespace Legendre.P2.Fourier

open Finset
open Vaaler (character)
noncomputable section

private theorem reciprocal_difference {N v w : ℝ}
    (hv : N/2 < v) (hV : v ≤ N) (hw : N/2 < w) (hW : w ≤ N) (hN : 0 < N) :
    |v-w|/N^2 ≤ |v⁻¹-w⁻¹| ∧ |v⁻¹-w⁻¹| ≤ 1/N := by
  have hv₀ : 0 < v := by linarith
  have hw₀ : 0 < w := by linarith
  have he : |v⁻¹-w⁻¹| = |v-w|/(v*w) := by
    rw [show v⁻¹-w⁻¹ = (w-v)/(v*w) by field_simp, abs_div,
      abs_of_pos (mul_pos hv₀ hw₀), abs_sub_comm]
  have hbound (x : ℝ) (hx : N/2 < x) (hx' : x ≤ N) :
      1/N ≤ x⁻¹ ∧ x⁻¹ ≤ 2*(1/N) := by
    have hlo := one_div_le_one_div_of_le (by linarith : 0 < x) hx'
    have hhi := one_div_le_one_div_of_le (by positivity : 0 < N/2) hx.le
    rw [show 2*(1/N) = 1/(N/2) by ring]
    simpa only [one_div] using And.intro hlo hhi
  constructor
  · rw [he]
    apply div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hv₀ hw₀)
    rw [sq]
    exact mul_le_mul hV hW hw₀.le hN.le
  · have h₁ := hbound v hv hV
    have h₂ := hbound w hw hW
    have hrev := sub_le_sub h₂.2 h₁.1
    have hfwd := sub_le_sub h₁.2 h₂.1
    rw [show 2*(1/N)-1/N = 1/N by ring] at hrev hfwd
    rw [abs_le]
    exact ⟨by simpa only [neg_sub] using neg_le_neg hrev, hfwd⟩

private def pairKernel (M N s Y η : ℝ) (v w : ℕ) : ℝ :=
  if v = w then η*M else
    5/2 + M^2*N^2/(Real.pi*s*Y)*|(v : ℝ)-w|⁻¹ + 8*Real.sqrt (Y/(M*N))

private theorem pairKernel_bound {s r : ℕ} (hs : 0 < s) {M N Y η : ℝ}
    (hM : 0 < M) (hN : 0 < N) (hY : 0 < Y) (hr : (r : ℝ) ≤ M/2)
    (hη : ((lattice hs r M).card : ℝ) ≤ η*M) {v w : ℕ}
    (hv : N/2 < (v : ℝ) ∧ (v : ℝ) ≤ N) (hw : N/2 < (w : ℝ) ∧ (w : ℝ) ≤ N) :
    ‖∑ u ∈ lattice hs r M, character (Y*((v : ℝ)⁻¹-(w : ℝ)⁻¹)/u)‖ ≤
      pairKernel M N s Y η v w := by
  by_cases he : v = w
  · subst w
    simpa [pairKernel] using hη
  · have hc : (v : ℝ) ≠ (w : ℝ) := by exact_mod_cast he
    have hdiff : 0 < |(v : ℝ)-w| := abs_pos.mpr (sub_ne_zero.mpr hc)
    have hne : (v : ℝ)⁻¹ - (w : ℝ)⁻¹ ≠ 0 :=
      sub_ne_zero.mpr (fun h => hc (inv_inj.mp h))
    obtain ⟨h₁, h₂⟩ := reciprocal_difference hv.1 hv.2 hw.1 hw.2 hN
    have h := lattice_reciprocal_le hs hM hr (mul_ne_zero hY.ne' hne)
    simp only [pairKernel, ite_eq_right he]
    apply h.trans
    rw [abs_mul, abs_of_pos hY]
    have hs₀ : (0 : ℝ) < s := by exact_mod_cast hs
    have hlow : 0 < Y*(|(v : ℝ)-w|/N^2) := by positivity
    have hhigh : Y*|(v : ℝ)⁻¹-(w : ℝ)⁻¹|/M ≤ Y/(M*N) := by
      have hh := mul_le_mul_of_nonneg_left h₂ hY.le
      simpa [div_eq_mul_inv, mul_inv_rev, mul_left_comm, mul_comm, mul_assoc] using
        div_le_div_of_nonneg_right hh hM.le
    have hfrac : M^2/(Real.pi*s*(Y*|(v : ℝ)⁻¹-(w : ℝ)⁻¹|)) ≤
        M^2*N^2/(Real.pi*s*Y)*|(v : ℝ)-w|⁻¹ := by
      calc
        _ ≤ M^2/(Real.pi*s*(Y*(|(v : ℝ)-w|/N^2))) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ hY.le) (by positivity))
        _ = _ := by
          field_simp
    exact add_le_add (add_le_add_right hfrac _) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhigh) (by norm_num))

/-- The box bound before taking square roots. The diagonal charges the full
outer lattice, the two uniform pair terms charge the inner cardinality, and
the inverse-separation term charges the harmonic row. -/
theorem dyadic_second_moment_le {s r : ℕ} (hs : 0 < s) (M N Y η x y a₀ b₀ : ℝ)
    (I J : Finset ℕ) (a b : ℕ → ℂ)
    (hM : 0 < M) (hN : 1 ≤ N) (hY : 0 < Y) (hr : (r : ℝ) ≤ M/2)
    (hId : I ⊆ lattice hs r M)
    (hJd : ∀ w ∈ J, N/2 < (w : ℝ) ∧ (w : ℝ) ≤ N)
    (hη : ((lattice hs r M).card : ℝ) ≤ η*M) (hy : (J.card : ℝ) ≤ y*N)
    (ha : ∑ u ∈ I, ‖a u‖^2 ≤ a₀^2*x*M) (hb : ∑ w ∈ J, ‖b w‖^2 ≤ b₀^2*y*N) :
    ‖singleSum I J a b Y‖^2 ≤
      (a₀^2*x*M) * ((b₀^2*y*N) *
        (η*M + (y*N)*(5/2 + 8*Real.sqrt (Y/(M*N))) +
          (2*(1+Real.log N))*(M^2*N^2/(Real.pi*s*Y)))) := by
  classical
  let K := pairKernel M N s Y η
  let C := 5/2 + 8*Real.sqrt (Y/(M*N))
  let D := M^2*N^2/(Real.pi*s*Y)
  let R := η*M + (y*N)*C + (2*(1+Real.log N))*D
  have hs₀ : (0 : ℝ) < s := by exact_mod_cast hs
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hR : 0 ≤ R := by
    have hη' := (Nat.cast_nonneg (α := ℝ) (lattice hs r M).card).trans hη
    have hy' := (Nat.cast_nonneg (α := ℝ) J.card).trans hy
    dsimp [R]
    positivity [Real.log_nonneg hN]
  have hA : 0 ≤ a₀^2*x*M := (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans ha
  have hB : 0 ≤ ∑ w ∈ J, ‖b w‖^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow (v : ℕ) (hv : v ∈ J) : ∑ w ∈ J, K v w ≤ R := by
    have hdiag : K v v = η*M := by simp [K, pairKernel]
    rw [← sum_erase_add J (K v) hv, hdiag]
    have hoff :
        ∑ w ∈ J.erase v, K v w = ((J.erase v).card : ℝ)*C +
          (∑ w ∈ J.erase v, |(v : ℝ)-w|⁻¹)*D := by
      calc
        _ = ∑ w ∈ J.erase v, (C + |(v : ℝ)-w|⁻¹*D) := by
          refine sum_congr rfl fun w hw => ?_
          have hne := (mem_erase.mp hw).1.symm
          simp only [K, pairKernel, ite_eq_right hne]
          dsimp [C, D]
          ring
        _ = _ := by simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_mul]
    rw [hoff]
    have hcard : ((J.erase v).card : ℝ) ≤ y*N :=
      (Nat.cast_le.mpr (card_le_card (erase_subset v J))).trans hy
    have hh := harmonic_row_le J hN (hJd v hv).2 (fun w hw => (hJd w hw).2)
    dsimp [R]
    linarith only [mul_le_mul_of_nonneg_right hcard hC, mul_le_mul_of_nonneg_right hh hD]
  have h := singleSum_sq_le_row I J (lattice hs r M) a b Y K R hId
    (fun v hv w hw => pairKernel_bound hs hM (zero_lt_one.trans_le hN) hY hr hη (hJd v hv) (hJd w hw))
    (fun v _ w _ => by
      by_cases hvw : v = w
      · subst w
        rfl
      · simp only [K, pairKernel, ite_eq_right hvw, ite_eq_right (Ne.symm hvw),
          abs_sub_comm (w : ℝ) v])
    hrow
  exact h.trans (mul_le_mul ha (mul_le_mul_of_nonneg_right hb hR)
    (mul_nonneg hB hR) hA)

end
end Legendre.P2.Fourier
