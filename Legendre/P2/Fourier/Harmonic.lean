import Mathlib.NumberTheory.Harmonic.Bounds

/-! Harmonic row sums for reciprocal phases on integer labels. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

private theorem side_sum_le {S : Finset ℕ} {d : ℕ → ℕ} {K : ℕ}
    (hd : ∀ w ∈ S, 1 ≤ d w ∧ d w ≤ K) (hinj : Set.InjOn d (S : Set ℕ)) :
    ∑ w ∈ S, ((d w : ℝ)⁻¹) ≤ (harmonic K : ℝ) := by
  classical
  have hsub : S.image d ⊆ Icc 1 K := by
    intro i hi
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hi
    exact mem_Icc.mpr (hd w hw)
  calc
    _ = ∑ i ∈ S.image d, (i : ℝ)⁻¹ := (sum_image (f := fun i : ℕ => (i : ℝ)⁻¹) hinj).symm
    _ ≤ ∑ i ∈ Icc 1 K, (i : ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => by positivity)
    _ = _ := by rw [harmonic_eq_sum_Icc, Rat.cast_sum]; simp only [Rat.cast_inv, Rat.cast_natCast]

theorem harmonic_row_le (S : Finset ℕ) {v : ℕ} {N : ℝ}
    (hN : 1 ≤ N) (hv : (v : ℝ) ≤ N) (hS : ∀ w ∈ S, (w : ℝ) ≤ N) :
    ∑ w ∈ S.erase v, |(v : ℝ)-w|⁻¹ ≤ 2*(1+Real.log N) := by
  classical
  let Q := ⌊N⌋₊
  let A := (S.erase v).filter (fun w => w < v)
  let B := (S.erase v).filter (fun w => ¬ w < v)
  have hNv : v ≤ Q := (Nat.le_floor_iff (by linarith : 0 ≤ N)).2 hv
  have hNw (w : ℕ) (hw : w ∈ S) : w ≤ Q :=
    (Nat.le_floor_iff (by linarith : 0 ≤ N)).2 (hS w hw)
  have ha (w : ℕ) (hw : w ∈ A) : w < v := (mem_filter.mp hw).2
  have hb (w : ℕ) (hw : w ∈ B) : v < w := by
    have ⟨hw', hlt⟩ := mem_filter.mp hw
    have hne := (mem_erase.mp hw').1
    exact lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
  have hB (w : ℕ) (hw : w ∈ B) : w ∈ S := (mem_erase.mp (mem_filter.mp hw).1).2
  have hleft : (∑ w ∈ A, |(v : ℝ)-w|⁻¹) ≤ (harmonic Q : ℝ) := by
    calc
      _ = ∑ w ∈ A, (↑(v-w : ℕ) : ℝ)⁻¹ := by
        apply sum_congr rfl
        intro w hw
        rw [Nat.cast_sub (ha w hw).le, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast (ha w hw).le))]
      _ ≤ _ := side_sum_le (fun w hw => by have := ha w hw; omega)
        (fun i hi j hj hij => by have := ha i hi; have := ha j hj; omega)
  have hright : (∑ w ∈ B, |(v : ℝ)-w|⁻¹) ≤ (harmonic Q : ℝ) := by
    calc
      _ = ∑ w ∈ B, (↑(w-v : ℕ) : ℝ)⁻¹ := by
        apply sum_congr rfl
        intro w hw
        rw [Nat.cast_sub (hb w hw).le, abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast (hb w hw).le)),
          neg_sub]
      _ ≤ _ := side_sum_le (fun w hw => by have := hb w hw; have := hNw w (hB w hw); omega)
        (fun i hi j hj hij => by have := hb i hi; have := hb j hj; omega)
  have hs := sum_filter_add_sum_filter_not (S.erase v) (fun w => w < v) (fun w => |(v : ℝ)-w|⁻¹)
  change (∑ w ∈ A, |(v : ℝ)-w|⁻¹) + (∑ w ∈ B, |(v : ℝ)-w|⁻¹) = _ at hs
  rw [← hs]
  exact (add_le_add hleft hright).trans (by
    have hQ : (harmonic Q : ℝ) ≤ 1 + Real.log N := harmonic_floor_le_one_add_log N hN
    linarith only [hQ])

end
end Legendre.P2.Fourier
