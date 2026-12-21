import Legendre.P2.Smooth.Discharge.Wheel.Layer
import Legendre.P2.Smooth.Discharge.Wheel.Quadratic

namespace Legendre.P2.Smooth.Wheel

open Finset MeasureTheory Set
noncomputable section

def blockPrefix (M : ℕ → ℕ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.range j, (M (k+1) : ℝ)

private theorem ceiling_step (M : ℕ → ℕ) (k : ℕ) {b : ℝ}
    (ha : (k : ℝ) ≤ b) (hb : b ≤ (k : ℝ)+1) :
    (∫ x in (k : ℝ)..b, (M ⌈x⌉₊ : ℝ)) = (b-k)*(M (k+1) : ℝ) := by
  rw [intervalIntegral.integral_of_le ha]
  calc
    _ = ∫ _ in Set.Ioc (k : ℝ) b, (M (k+1) : ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro x hx
      have he : ⌈x⌉₊ = k+1 := (Nat.ceil_eq_iff (by omega)).mpr
        ⟨by simpa only [Nat.add_sub_cancel] using hx.1, by push_cast; exact hx.2.trans hb⟩
      change (M ⌈x⌉₊ : ℝ) = (M (k+1) : ℝ)
      rw [he]
    _ = _ := by
      rw [← intervalIntegral.integral_of_le ha, intervalIntegral.integral_const, smul_eq_mul]

private theorem ceiling_integrable (M : ℕ → ℕ) (hM : Monotone M) (u v : ℝ) :
    IntervalIntegrable (fun x => (M ⌈x⌉₊ : ℝ)) volume u v :=
  (show Monotone (fun x : ℝ => (M ⌈x⌉₊ : ℝ)) from
    fun _ _ h => Nat.cast_le.mpr (hM (Nat.ceil_mono h))).intervalIntegrable

theorem ceiling_prefix (M : ℕ → ℕ) (hM : Monotone M) (n : ℕ) :
    (∫ x in 0..(n : ℝ), (M ⌈x⌉₊ : ℝ)) = blockPrefix M n := by
  induction n with
  | zero => simp [blockPrefix]
  | succ k ih =>
      have he := intervalIntegral.integral_add_adjacent_intervals
        (ceiling_integrable M hM 0 k) (ceiling_integrable M hM k ((k : ℝ)+1))
      rw [ih, ceiling_step M k (by linarith) le_rfl] at he
      simpa [blockPrefix, Finset.sum_range_succ] using he.symm

theorem ceiling_primitive (M : ℕ → ℕ) (hM : Monotone M) (k : ℕ)
    {b : ℝ} (ha : (k : ℝ) ≤ b) (hb : b ≤ (k : ℝ)+1) :
    (∫ x in 0..b, (M ⌈x⌉₊ : ℝ)) = blockPrefix M k + (b-k)*(M (k+1) : ℝ) := by
  have h := intervalIntegral.integral_add_adjacent_intervals
    (ceiling_integrable M hM 0 k) (ceiling_integrable M hM k b)
  rw [ceiling_prefix M hM k, ceiling_step M k ha hb] at h
  exact h.symm

def layerCoefficientA (M : ℕ → ℕ) (κ : ℝ) (i j : ℕ) : ℝ :=
  ((1+κ)*(M (i+1) : ℝ)-(1-κ)*(M (j+1) : ℝ))/(2*κ)

def layerCoefficientB (M : ℕ → ℕ) (κ : ℝ) (i j : ℕ) : ℝ :=
  (blockPrefix M i-(i : ℝ)*(M (i+1) : ℝ)-
    (blockPrefix M j-(j : ℝ)*(M (j+1) : ℝ)))/(2*κ)

/-- The proof of the piecewise affine-to-quadratic readout in layer2.py.
The endpoint block indices i and j are constant between two consecutive
count knots. κ is the shift width divided by the short interval width. -/
theorem layer_density_cell (M : ℕ → ℕ) (hM : Monotone M) {κ Y : ℝ}
    (hκ : 0 < κ) (hY : 0 < Y) {i j : ℕ}
    (hi : (i : ℝ) ≤ (1+κ)*Y) (hi' : (1+κ)*Y ≤ (i : ℝ)+1)
    (hj : (j : ℝ) ≤ (1-κ)*Y) (hj' : (1-κ)*Y ≤ (j : ℝ)+1) :
    (∫ θ in (0 : ℝ)..1, (M ⌈Y+κ*Y-2*(κ*Y)*θ⌉₊ : ℝ))/Y =
      layerCoefficientA M κ i j/Y + layerCoefficientB M κ i j/Y^2 := by
  rw [layerIntegral_eq (fun x => (M ⌈x⌉₊ : ℝ)) (mul_pos hκ hY),
    show Y-κ*Y = (1-κ)*Y by ring, show Y+κ*Y = (1+κ)*Y by ring]
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (ceiling_integrable M hM 0 ((1-κ)*Y)) (ceiling_integrable M hM ((1-κ)*Y) ((1+κ)*Y))
  rw [ceiling_primitive M hM j hj hj', ceiling_primitive M hM i hi hi'] at hs
  have h : (∫ x in (1-κ)*Y..(1+κ)*Y, (M ⌈x⌉₊ : ℝ)) =
      (blockPrefix M i+((1+κ)*Y-i)*(M (i+1) : ℝ)) -
        (blockPrefix M j+((1-κ)*Y-j)*(M (j+1) : ℝ)) := by
    linarith only [hs]
  rw [h]
  unfold layerCoefficientA layerCoefficientB
  field_simp [hκ.ne',hY.ne']
  ring

end
end Legendre.P2.Smooth.Wheel
