import Legendre.P2.Moment.PrefixData
import Legendre.P2.Moment.Envelope

/-! Use the coarsened finite quote through 8192 and the analytic cap above it. -/

namespace Legendre.P2.Moment

open Finset Selberg

/-- The checked form bound for radii whose integer floors lie in the finite range. -/
theorem signedClassForm_le_finite (D : Finset ℕ) {R : ℝ}
    (hR : 64 ≤ R) (hR' : ⌊R⌋₊ ≤ 8192) (hD : ∀ k ∈ D, (k : ℝ) < R ∧ Squarefree k) :
    signedClassForm (supportClassMass D) ≤ R^4 * (11/50 : ℝ) := by
  let n := ⌊R⌋₊
  have hn : 64 ≤ n := Nat.le_floor (by simpa using hR : ((64 : ℕ) : ℝ) ≤ R)
  have hle : (n : ℝ) ≤ R := Nat.floor_le (by linarith)
  have hD' : ∀ k ∈ D, k ≤ n ∧ Squarefree k := fun k hk =>
    ⟨Nat.le_floor ((hD k hk).1.le), (hD k hk).2⟩
  have hc : ((prefixReference scaledKernel n).value : ℝ) * 50 ≤
      11 * 52812500 * (2^24)^2 * (n : ℝ)^4 := by
    exact_mod_cast prefixReference_value_le hn hR'
  calc
    _ ≤ (prefixReference scaledKernel n).value / (52812500 * (2^24)^2 : ℝ) :=
      signedClassForm_le_prefix D hD'
    _ ≤ (n : ℝ)^4 * (11/50 : ℝ) := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < 52812500 * (2^24)^2)).mpr
      calc
        _ ≤ (11 * 52812500 * (2^24)^2 * (n : ℝ)^4) / 50 :=
          (le_div_iff₀ (by norm_num : (0 : ℝ) < 50)).mpr hc
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hle _) (by norm_num)

/-- The checked finite price on the signed averaged discrepancy. -/
theorem signed_discrepancy_le_finite (D : Finset ℕ)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (X A : ℝ) {B q R : ℝ}
    (hB : 0 < B) (hq : 0 < q) (hR : 64 ≤ R) (hR' : ⌊R⌋₊ ≤ 8192)
    (hD : ∀ k ∈ D, (k : ℝ) < R ∧ Squarefree k) :
    |∑ d ∈ D, ∑ e ∈ D, weight D d * weight D e * discrepancy X A B q (d.lcm e)| ≤
      q * R^4 * (11/50 : ℝ) / (4*B*gram D^2) := by
  have hform : signedClassForm (supportClassMass D) ≤ R^4 * ((11/50 : ℚ) : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using signedClassForm_le_finite D hR hR' hD
  simpa only [Rat.cast_div, Rat.cast_ofNat] using
    signed_discrepancy_le D hclosed (fun k hk => (hD k hk).2) X A hB hq R (11/50 : ℚ) hform

/-- A uniform cap over the radii used by the ordinary signed price. -/
noncomputable def suffixCap : ℝ := max (11/50) (analyticCap 8192)

theorem signedClassForm_le_suffix (D : Finset ℕ) {R : ℝ}
    (hR : 64 ≤ R) (hD : ∀ k ∈ D, (k : ℝ) < R ∧ Squarefree k) :
    signedClassForm (supportClassMass D) ≤ R^4 * suffixCap := by
  have hR₀ : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 64) hR
  rcases le_or_gt ⌊R⌋₊ 8192 with hn | hn
  · exact (signedClassForm_le_finite D hR hn hD).trans
      (mul_le_mul_of_nonneg_left (le_max_left (11/50 : ℝ) (analyticCap 8192)) (by positivity))
  · have hR₁ : (8192 : ℝ) ≤ R :=
      (show (8192 : ℝ) ≤ ⌊R⌋₊ by exact_mod_cast hn.le).trans (Nat.floor_le hR₀.le)
    exact (signedClassForm_le_analytic D hR₀ hD).trans
      (mul_le_mul_of_nonneg_left ((analyticCap_antitone (by positivity) hR₁).trans
        (le_max_right (11/50 : ℝ) (analyticCap 8192))) (by positivity))

/-- At a larger lower radius the pointwise analytic cap can improve the uniform cap. -/
noncomputable def ordinaryCap (R : ℝ) : ℝ := min (analyticCap R) suffixCap

theorem signedClassForm_le_ordinary (D : Finset ℕ) {R : ℝ}
    (hR : 64 ≤ R) (hD : ∀ k ∈ D, (k : ℝ) < R ∧ Squarefree k) :
    signedClassForm (supportClassMass D) ≤ R^4 * ordinaryCap R := by
  have hR₀ : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 64) hR
  unfold ordinaryCap
  rw [mul_min_of_nonneg _ _ (by positivity : 0 ≤ R^4)]
  exact le_min (signedClassForm_le_analytic D hR₀ hD) (signedClassForm_le_suffix D hR hD)

theorem signed_discrepancy_le_ordinary (D : Finset ℕ)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (X A : ℝ) {B q R : ℝ}
    (hB : 0 < B) (hq : 0 < q) (hR : 64 ≤ R)
    (hD : ∀ k ∈ D, (k : ℝ) < R ∧ Squarefree k) :
    |∑ d ∈ D, ∑ e ∈ D, weight D d * weight D e * discrepancy X A B q (d.lcm e)| ≤
      q * R^4 * ordinaryCap R / (4*B*gram D^2) := by
  refine (signed_discrepancy_le_classes D hclosed (fun k hk => (hD k hk).2) X A hB hq).trans ?_
  calc
    _ ≤ q / (4*B) * (R^4 * ordinaryCap R) / gram D^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (signedClassForm_le_ordinary D hR hD) (by positivity)) (sq_nonneg _)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

end Legendre.P2.Moment
