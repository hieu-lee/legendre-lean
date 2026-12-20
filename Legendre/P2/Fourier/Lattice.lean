import Legendre.P2.Fourier.Reciprocal

/-! The integer labels in a dyadic box, including the odd lattice. -/

namespace Legendre.P2.Fourier

open Finset
open Vaaler (character character_neg)
open scoped ComplexConjugate
noncomputable section

private def latticeEmbedding {s : ℕ} (hs : 0 < s) (r : ℕ) : ℕ ↪ ℕ where
  toFun i := s*i+r
  inj' := fun _ _ h => Nat.eq_of_mul_eq_mul_left hs (Nat.add_right_cancel h)

private theorem latticeEmbedding_cast {s : ℕ} (hs : 0 < s) (r i : ℕ) :
    (↑(latticeEmbedding hs r i) : ℝ) = (s : ℝ)*i+r := by
  change (↑(s*i+r : ℕ) : ℝ) = _
  rw [Nat.cast_add, Nat.cast_mul]

def lattice {s : ℕ} (hs : 0 < s) (r : ℕ) (M : ℝ) : Finset ℕ :=
  (Ioc ⌊(M/2-r)/(s : ℝ)⌋₊ ⌊(M-r)/(s : ℝ)⌋₊).map (latticeEmbedding hs r)

theorem mem_lattice {s r : ℕ} (hs : 0 < s) {M : ℝ} (hr : (r : ℝ) ≤ M/2) {m : ℕ} :
    m ∈ lattice hs r M ↔ (M/2 < (m : ℝ) ∧ (m : ℝ) ≤ M) ∧ ∃ i : ℕ, s*i+r = m := by
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hl : 0 ≤ (M/2-r)/(s : ℝ) := div_nonneg (sub_nonneg.mpr hr) hs'.le
  have hu : 0 ≤ (M-r)/(s : ℝ) := by
    apply div_nonneg _ hs'.le
    linarith [Nat.cast_nonneg (α := ℝ) r]
  simp only [lattice, Finset.mem_map, Finset.mem_Ioc, Nat.floor_lt hl, Nat.le_floor_iff hu]
  constructor
  · rintro ⟨i, ⟨hi, hj⟩, rfl⟩
    rw [div_lt_iff₀ hs'] at hi
    rw [le_div_iff₀ hs'] at hj
    rw [latticeEmbedding_cast hs r i]
    exact ⟨⟨by linarith only [hi, mul_comm (i : ℝ) s],
      by linarith only [hj, mul_comm (i : ℝ) s]⟩, i, rfl⟩
  · rintro ⟨⟨hi, hj⟩, i, rfl⟩
    push_cast at hi hj
    exact ⟨i, ⟨(div_lt_iff₀ hs').2 (by linarith only [hi, mul_comm (i : ℝ) s]),
      (le_div_iff₀ hs').2 (by linarith only [hj, mul_comm (i : ℝ) s])⟩, rfl⟩

theorem lattice_card_le {s : ℕ} (hs : 0 < s) (r : ℕ) {M : ℝ} (hr : (r : ℝ) ≤ M/2) :
    ((lattice hs r M).card : ℝ) ≤ M/(2*s)+1 := by
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hM : 0 ≤ M := by linarith [Nat.cast_nonneg (α := ℝ) r]
  have hu : 0 ≤ (M-r)/(s : ℝ) := by positivity [show 0 ≤ M-(r : ℝ) by linarith]
  let a := ⌊(M/2-r)/(s : ℝ)⌋₊
  let b := ⌊(M-r)/(s : ℝ)⌋₊
  have hab : a ≤ b := Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hs'.le)
  have ha := Nat.lt_floor_add_one ((M/2-r)/(s : ℝ))
  have hb := Nat.floor_le hu
  unfold lattice
  rw [card_map, Nat.card_Ioc, Nat.cast_sub hab]
  change (b : ℝ)-a ≤ M/(2*s)+1
  have he : (M-r)/(s : ℝ) - (M/2-r)/(s : ℝ) = M/(2*s) := by
    rw [← sub_div, show M-r-(M/2-r) = M/2 by ring, div_div]
  linarith only [ha, hb, he]

theorem lattice_reciprocal_le {s r : ℕ} (hs : 0 < s) {M : ℝ} (hM : 0 < M)
    (hr : (r : ℝ) ≤ M/2) {F : ℝ} (hF : F ≠ 0) :
    ‖∑ m ∈ lattice hs r M, character (F/m)‖ ≤
      5/2 + M^2/(Real.pi*s*|F|) + 8*Real.sqrt (|F|/M) := by
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hu : 0 ≤ (M-r)/(s : ℝ) := by positivity [show 0 ≤ M-(r : ℝ) by linarith]
  let p := ⌊(M/2-r)/(s : ℝ)⌋₊+1
  let q := ⌊(M-r)/(s : ℝ)⌋₊
  have hp : M/2 < (s : ℝ)*p+r := by
    have h := Nat.lt_floor_add_one ((M/2-r)/(s : ℝ))
    change (M/2-r)/(s : ℝ) < (Nat.floor ((M/2-r)/(s : ℝ)) : ℝ)+1 at h
    rw [div_lt_iff₀ hs'] at h
    dsimp [p]
    push_cast
    nlinarith only [h]
  have hq : (s : ℝ)*q+r ≤ M := by
    have h := Nat.floor_le hu
    rw [le_div_iff₀ hs'] at h
    change (q : ℝ)*s ≤ M-r at h
    linarith only [h, mul_comm (q : ℝ) s]
  have hb := reciprocal_sum_le p q M s r |F| hM hs' (abs_pos.mpr hF) hp hq
  have he : Ioc ⌊(M/2-r)/(s : ℝ)⌋₊ ⌊(M-r)/(s : ℝ)⌋₊ = Ico p (q+1) := by
    ext m
    simp only [mem_Ioc, mem_Ico, p, q]
    omega
  unfold lattice
  rw [sum_map, he]
  simp only [latticeEmbedding_cast]
  rcases lt_or_gt_of_ne hF with hf | hf
  · simpa only [abs_of_neg hf, neg_neg] using hb
  · rw [abs_of_pos hf] at hb ⊢
    simpa only [neg_div, character_neg, ← map_sum, Complex.norm_conj] using hb

end
end Legendre.P2.Fourier
