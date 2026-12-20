-- Adapted from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G19/HalfBand.lean
-- at commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- https://github.com/bernkastel299792458/legendre-almost-primes
import Legendre.P2.Vaaler.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The one-sided first-difference estimate of S2/TYPE_II.md §1, Lemma 1.
Abel summation telescopes along a vertical segment of reciprocal chords. -/
open scoped BigOperators
open Finset
namespace Legendre.P2.Fourier
open Vaaler (character)
noncomputable section

private def ordinate (x : ℝ) := Real.cos x / (2 * Real.sin x)
private def chord (x : ℝ) : ℂ := 1/2 + (ordinate x : ℂ) * Complex.I

private theorem chord_cancel {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1/2) :
    chord (Real.pi*s) * (1 - character s) = 1 := by
  let x := Real.pi*s
  have hx : 0 < x := mul_pos Real.pi_pos hs
  have hx' : x < Real.pi := by dsimp [x]; nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left hs' Real.pi_pos.le]
  have hsine := (Real.sin_pos_of_pos_of_lt_pi hx hx').ne'
  unfold character
  rw [mul_assoc]
  change chord x * (1 - Complex.exp (((2*x : ℝ) : ℂ) * Complex.I)) = 1
  apply Complex.ext <;>
    simp only [chord, ordinate, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      mul_zero, mul_one, add_zero, sub_zero, zero_sub, Real.sin_two_mul,
      Real.cos_two_mul_eq_one_sub] <;>
    norm_num <;> field_simp [hsine] <;> nlinarith [Real.sin_sq_add_cos_sq x]

private theorem ordinate_nonneg {x : ℝ} (hx : 0 < x) (hx' : x ≤ Real.pi/2) :
    0 ≤ ordinate x := by
  unfold ordinate
  exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hx'⟩)
    (by have := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos]); positivity)

private theorem ordinate_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ Real.pi/2) :
    ordinate y ≤ ordinate x := by
  have hsx := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hsy := Real.sin_pos_of_pos_of_lt_pi (hx.trans_le hxy) (by linarith [Real.pi_pos])
  have hcy := Real.cos_nonneg_of_mem_Icc (x := y) ⟨by linarith [Real.pi_pos], hy⟩
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi hx.le (by linarith [Real.pi_pos]) hxy
  have hs := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ x) hy hxy
  unfold ordinate
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_le_mul hc hs hsx.le (hcy.trans hc)]

private theorem chord_low {x : ℝ} (hx : 0 < x) (hx' : x ≤ Real.pi/2) :
    ‖chord x‖ ≤ 1/2 + ordinate x := by
  calc
    _ ≤ ‖(1/2 : ℂ)‖ + ‖(ordinate x : ℂ)*Complex.I‖ := norm_add_le ..
    _ = _ := by simp [Real.norm_eq_abs, abs_of_nonneg (ordinate_nonneg hx hx')]

private theorem chord_high {x : ℝ} (hx : 0 < x) (hx' : x ≤ Real.pi/2) :
    ‖chord x‖ + ordinate x ≤ 1/x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hnorm : ‖chord x‖ = 1/(2*Real.sin x) := by
    have hsq := Complex.sq_norm (chord x)
    simp only [chord, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, sub_zero] at hsq
    norm_num at hsq
    have heq : ‖chord x‖ ^ 2 = (1/(2*Real.sin x)) ^ 2 := by
      change ‖chord x‖ ^ 2 = 1/4 + ordinate x * ordinate x at hsq
      rw [hsq]; unfold ordinate
      field_simp; nlinarith [Real.sin_sq_add_cos_sq x]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp heq
  rw [hnorm]
  have hc := Real.cos_pos_of_mem_Ioo (x := x/2) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have htan := Real.le_tan (x := x/2) (by linarith) (by linarith [Real.pi_pos])
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at htan
  have heq : x = 2*(x/2) := by ring
  have hcos : Real.cos x = 2*(Real.cos (x/2))^2 - 1 := by
    conv_lhs => rw [heq, Real.cos_two_mul]
  have hsin : Real.sin x = 2*Real.sin (x/2)*Real.cos (x/2) := by
    conv_lhs => rw [heq, Real.sin_two_mul]
  unfold ordinate
  rw [← add_div, div_le_div_iff₀ (by positivity) hx, hsin, hcos]
  nlinarith [mul_le_mul_of_nonneg_right htan hc.le]

private theorem chord_diff (x y : ℝ) : ‖chord x - chord y‖ = |ordinate x - ordinate y| := by
  have heq : chord x - chord y = ((ordinate x - ordinate y : ℝ) : ℂ) * Complex.I := by
    simp [chord, sub_mul]
  rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem abel_chords (z c : ℕ → ℂ) (p b : ℕ) (hp : p ≤ b) :
    (∑ n ∈ Ico p (b+1), c n*(z n-z (n+1))) = c p*z p - c b*z (b+1)
      + ∑ n ∈ Ico p b, (c (n+1) - c n)*z (n+1) := by
  induction b, hp using Nat.le_induction with
  | base => simp [mul_sub]
  | succ b hb ih =>
    rw [sum_Ico_succ_top (by omega : p ≤ b+1), ih, sum_Ico_succ_top hb]
    ring

private theorem telescope_abs (f : ℕ → ℝ) (p b : ℕ) (hp : p ≤ b)
    (hm : MonotoneOn f (Set.Icc p b) ∨ AntitoneOn f (Set.Icc p b)) :
    ∑ n ∈ Ico p b, |f (n+1)-f n| = |f b-f p| := by
  have diff (g : ℕ → ℝ) : ∑ n ∈ Ico p b, (g (n+1)-g n) = g b-g p := by
    rw [sum_Ico_eq_sub _ hp, sum_range_sub, sum_range_sub]; ring
  have mp : p ∈ Set.Icc p b := ⟨le_rfl, hp⟩
  have mb : b ∈ Set.Icc p b := ⟨hp, le_rfl⟩
  rcases hm with hm | hm
  · rw [abs_of_nonneg (sub_nonneg.mpr (hm mp mb hp))]
    convert (diff f) using 1
    apply sum_congr rfl; intro n hn; obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
    exact abs_of_nonneg (sub_nonneg.mpr (hm ⟨hn₁, by omega⟩ ⟨by omega, by omega⟩ (by omega)))
  · rw [abs_of_nonpos (sub_nonpos.mpr (hm mp mb hp))]
    convert (diff (fun n => -f n)) using 1
    · apply sum_congr rfl; intro n hn; obtain ⟨hn₁,hn₂⟩ := mem_Ico.mp hn
      rw [abs_of_nonpos (sub_nonpos.mpr (hm ⟨hn₁, by omega⟩ ⟨by omega, by omega⟩ (by omega)))]
      ring
    · ring

/-- The one-sided estimate includes an increment at the last summand. -/
theorem halfBand_bound (z : ℕ → ℂ) (t : ℕ → ℝ) (p q : ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hz : ∀ n, ‖z n‖ = 1)
    (hstep : ∀ n ∈ Finset.Ico p q, z (n+1) = z n * character (t n))
    (hmono : AntitoneOn t (Set.Ico p q) ∨ MonotoneOn t (Set.Ico p q))
    (ht : ∀ n ∈ Finset.Ico p q, δ ≤ t n ∧ t n ≤ 1/2) :
    ‖∑ n ∈ Finset.Ico p q, z n‖ ≤ 1/2 + 1/(Real.pi*δ) := by
  by_cases h : p < q
  swap
  · rw [Ico_eq_empty_of_le (by omega : q ≤ p), sum_empty, norm_zero]; positivity
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : q ≠ 0)
  have hp : p ≤ b := by omega
  let x (n : ℕ) := Real.pi*t n
  have hm {n} (hn : n ∈ Set.Icc p b) : n ∈ Ico p (b+1) :=
    mem_Ico.mpr ⟨hn.1, Nat.lt_succ_of_le hn.2⟩
  have rangeX {n} (hn : n ∈ Set.Icc p b) : 0 < x n ∧ x n ≤ Real.pi/2 := by
    obtain ⟨hl,hu⟩ := ht n (hm hn)
    exact ⟨mul_pos Real.pi_pos (hδ.trans_le hl), by dsimp [x]; linarith [mul_le_mul_of_nonneg_left hu Real.pi_pos.le]⟩
  have mo : MonotoneOn (fun n => ordinate (x n)) (Set.Icc p b) ∨
      AntitoneOn (fun n => ordinate (x n)) (Set.Icc p b) := by
    rcases hmono with h₁ | h₁
    · left; intro i hi j hj hij
      exact ordinate_anti (rangeX hj).1 (mul_le_mul_of_nonneg_left (h₁ (mem_Ico.mp (hm hi)) (mem_Ico.mp (hm hj)) hij) Real.pi_pos.le) (rangeX hi).2
    · right; intro i hi j hj hij
      exact ordinate_anti (rangeX hi).1 (mul_le_mul_of_nonneg_left (h₁ (mem_Ico.mp (hm hi)) (mem_Ico.mp (hm hj)) hij) Real.pi_pos.le) (rangeX hj).2
  have variation : ‖∑ n ∈ Ico p b, (chord (x (n+1)) - chord (x n))*z (n+1)‖ ≤
      |ordinate (x b) - ordinate (x p)| := by
    apply (norm_sum_le ..).trans
    simp only [norm_mul, hz, mul_one, chord_diff]
    exact (telescope_abs (fun n => ordinate (x n)) p b hp mo).le
  have expand : ∑ n ∈ Ico p (b+1), z n =
      ∑ n ∈ Ico p (b+1), chord (x n)*(z n-z (n+1)) := by
    apply sum_congr rfl; intro n hn
    rw [hstep _ hn]
    have he := chord_cancel (hδ.trans_le (ht _ hn).1) (ht _ hn).2
    calc
      _ = z n * (chord (x n) * (1 - character (t n))) := by rw [show chord (x n)*(1-character (t n)) = 1 from he, mul_one]
      _ = _ := by ring
  rw [expand, abel_chords _ _ _ _ hp]
  apply (norm_add_le ..).trans
  apply (add_le_add (norm_sub_le ..) variation).trans
  simp only [norm_mul, hz, mul_one]
  have lp : p ∈ Set.Icc p b := ⟨le_rfl,hp⟩
  have rb : b ∈ Set.Icc p b := ⟨hp,le_rfl⟩
  have high {n} (hn : n ∈ Set.Icc p b) : ‖chord (x n)‖ + ordinate (x n) ≤ 1/(Real.pi*δ) :=
    (chord_high (rangeX hn).1 (rangeX hn).2).trans
      (one_div_le_one_div_of_le (mul_pos Real.pi_pos hδ)
        (mul_le_mul_of_nonneg_left (ht n (hm hn)).1 Real.pi_pos.le))
  by_cases ho : ordinate (x p) ≤ ordinate (x b)
  · rw [abs_of_nonneg (sub_nonneg.mpr ho)]
    linarith [chord_low (rangeX lp).1 (rangeX lp).2, high rb]
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge ho))]
    linarith [chord_low (rangeX rb).1 (rangeX rb).2, high lp]

end
end Legendre.P2.Fourier
