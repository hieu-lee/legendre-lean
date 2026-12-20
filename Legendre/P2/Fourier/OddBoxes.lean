import Legendre.P2.Fourier.Price
import Legendre.P2.Fourier.Lattice
import Mathlib.MeasureTheory.Function.Floor

/-! Density and small-label charges for the two orientations of the odd box. -/

namespace Legendre.P2.Fourier

open Finset MeasureTheory Set
noncomputable section

theorem abs_residueError_le_one (X A m r : ℝ) {B : ℝ} (hB : 0 < B) :
    |residueError X A B m r| ≤ 1 := by
  unfold residueError
  rw [abs_div, abs_of_pos hB, div_le_one hB]
  have h : ∀ x ∈ uIoc X (X+B), ‖Int.fract ((x-r)/m) - Int.fract ((x+A-r)/m)‖ ≤ 1 := by
    intro x _
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [Int.fract_nonneg ((x-r)/m), Int.fract_lt_one ((x-r)/m),
      Int.fract_nonneg ((x+A-r)/m), Int.fract_lt_one ((x+A-r)/m)]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const h
  simpa only [Real.norm_eq_abs, show X+B-X = B by ring, one_mul, abs_of_pos hB] using hi

theorem odd_lattice_card_le {M : ℝ} (hM : 128 ≤ M) :
    ((lattice (by decide : 0 < (2 : ℕ)) 1 M).card : ℝ) ≤ 0.26*M := by
  have h := lattice_card_le (by decide : 0 < (2 : ℕ)) 1 (M := M) (by norm_num; linarith)
  norm_num at h
  linarith

/-- A box cardinality is bounded by its upper endpoint times reciprocal mass. -/
theorem card_le_upper_mul_recip (S : Finset ℕ) {M Δ : ℝ} (hM : 0 < M)
    (hS : ∀ q ∈ S, 0 < q ∧ (q : ℝ) ≤ M) (hΔ : ∑ q ∈ S, 1/(q : ℝ) ≤ Δ) :
    (S.card : ℝ) ≤ M*Δ := by
  calc
    _ = ∑ _q ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ q ∈ S, M*(1/(q : ℝ)) := by
      refine sum_le_sum fun q hq => ?_
      have hp : 0 < (q : ℝ) := by exact_mod_cast (hS q hq).1
      rw [mul_one_div]
      exact (one_le_div hp).2 (hS q hq).2
    _ = M*(∑ q ∈ S, 1/(q : ℝ)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hΔ hM.le

/-- The clipped box density used on the prime axis. -/
theorem prime_box_card_le {M Δ density : ℝ} (hM : 128 ≤ M) (S : Finset ℕ)
    (hS : ∀ q ∈ S, q % 2 = 1 ∧ M/2 < (q : ℝ) ∧ (q : ℝ) ≤ M)
    (hΔ : ∑ q ∈ S, 1/(q : ℝ) ≤ Δ) (hd : (S.card : ℝ) ≤ M*density) :
    (S.card : ℝ) ≤ M * min Δ (min density 0.26) := by
  have hM' : 0 < M := by linarith
  rw [mul_min_of_nonneg _ _ hM'.le, mul_min_of_nonneg _ _ hM'.le]
  have hpos (q : ℕ) (hq : q ∈ S) : 0 < q := by
    have := (hS q hq).1
    omega
  refine le_min (card_le_upper_mul_recip S hM' (fun q hq => ⟨hpos q hq, (hS q hq).2.2⟩) hΔ)
    (le_min hd ?_)
  have hsub : S ⊆ lattice (by decide : 0 < (2 : ℕ)) 1 M := by
    intro q hq
    apply (mem_lattice (by decide : 0 < (2 : ℕ)) (r := 1) (by norm_num; linarith)).2
    obtain ⟨ho, hl, hu⟩ := hS q hq
    exact ⟨⟨hl, hu⟩, q/2, by omega⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
    (by simpa only [mul_comm 0.26 M] using odd_lattice_card_le hM)

private theorem card_small_odd (D : Finset ℕ) (hD : ∀ d ∈ D, d % 2 = 1 ∧ d < 128) :
    D.card ≤ 64 := by
  have hsub : D ⊆ (range 128).filter (fun d => d % 2 = 1) := by
    intro d hd
    exact mem_filter.mpr ⟨mem_range.mpr (hD d hd).2, (hD d hd).1⟩
  exact (Finset.card_le_card hsub).trans (by decide +kernel)

/-- Tiny odd labels can be removed before pricing the bilinear boxes. -/
theorem tiny_odd_box_le (n : ℕ) (hn : 0 < n) (Q D : Finset ℕ) (γ c : ℕ → ℝ)
    {C M Δ : ℝ} (hC : 0 ≤ C) (hM : 0 < M)
    (hQ : ∀ q ∈ Q, 0 < q ∧ (q : ℝ) ≤ M ∧ |γ q| ≤ C)
    (hΔ : ∑ q ∈ Q, 1/(q : ℝ) ≤ Δ)
    (hD : ∀ d ∈ D, d % 2 = 1 ∧ d < 128 ∧ |c d| ≤ 1) :
    |∑ q ∈ Q, γ q * oddError n q D c| ≤ 64*C*M*Δ := by
  have hB : 0 < shiftLength n := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    unfold shiftLength
    positivity
  have hd : (D.card : ℝ) ≤ 64 :=
    Nat.cast_le.mpr (card_small_odd D (fun d hd => ⟨(hD d hd).1, (hD d hd).2.1⟩))
  have herror (q : ℕ) : |oddError n q D c| ≤ 64 := by
    unfold oddError
    calc
      _ ≤ ∑ d ∈ D, |c d * residueError ((n : ℝ)^2) (shortLength n) (shiftLength n)
        (2*q*d) (q*d)| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le D (fun d => c d *
          residueError ((n : ℝ)^2) (shortLength n) (shiftLength n) (2*q*d) (q*d))
      _ ≤ ∑ _d ∈ D, (1 : ℝ) := by
        refine sum_le_sum fun d hd' => ?_
        rw [abs_mul]
        exact (mul_le_mul (hD d hd').2.2 (abs_residueError_le_one _ _ _ _ hB)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
      _ ≤ _ := by simpa using hd
  calc
    _ ≤ ∑ q ∈ Q, |γ q * oddError n q D c| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le Q (fun q => γ q * oddError n q D c)
    _ ≤ ∑ _q ∈ Q, C*64 := sum_le_sum fun q hq => by
      rw [abs_mul]
      exact mul_le_mul (hQ q hq).2.2 (herror q) (abs_nonneg _) hC
    _ = (C*64)*(Q.card : ℝ) := by simp [mul_comm]
    _ ≤ (C*64)*(M*Δ) :=
      mul_le_mul_of_nonneg_left (card_le_upper_mul_recip Q hM
        (fun q hq => ⟨(hQ q hq).1, (hQ q hq).2.1⟩) hΔ) (by positivity)
    _ = _ := by ring

end
end Legendre.P2.Fourier
