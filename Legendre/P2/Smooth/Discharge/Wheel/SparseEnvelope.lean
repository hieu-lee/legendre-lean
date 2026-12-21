import Legendre.P2.Smooth.Discharge.Wheel.Blocks

namespace Legendre.P2.Smooth.Wheel

open Classical Finset
noncomputable section

theorem blockCount_add (z : ℝ) (u k l : ℕ) :
    blockCount z u (k+l) = blockCount z u k + blockCount z (u+k) l := by
  unfold blockCount
  rw [← Nat.add_assoc, ← Finset.Ioc_union_Ioc_eq_Ioc (Nat.le_add_right u k)
    (Nat.le_add_right (u+k) l), filter_union, card_union_of_disjoint]
  exact (Finset.Ioc_disjoint_Ioc_of_le le_rfl).mono
    (filter_subset _ _) (filter_subset _ _)

/-- A uniform cap on widths from floor(Z/2) to Z also bounds all longer
integer blocks. Split a long block into its two almost equal halves. -/
theorem blockDensity_tail {z density : ℝ} {Z : ℕ} (hZ : 2 ≤ Z)
    (hCap : ∀ u k : ℕ, Z/2 ≤ k → k ≤ Z → (blockCount z u k : ℝ) ≤ density*k) :
    ∀ u k : ℕ, Z/2 ≤ k → (blockCount z u k : ℝ) ≤ density*k := by
  intro u k
  induction k using Nat.strong_induction_on generalizing u with
  | h k ih =>
    intro hk
    by_cases hsmall : k ≤ Z
    · exact hCap u k hk hsmall
    · have hk₂ : Z/2 ≤ k/2 := by omega
      have hk₃ : Z/2 ≤ k-k/2 := by omega
      have hk₂' : k/2 < k := by omega
      have hk₃' : k-k/2 < k := by omega
      have h := add_le_add (ih (k/2) hk₂' u hk₂) (ih (k-k/2) hk₃' (u+k/2) hk₃)
      have hs : k/2 + (k-k/2) = k := Nat.add_sub_of_le (Nat.div_le_self _ _)
      rw [← Nat.cast_add, ← blockCount_add, hs, ← mul_add, ← Nat.cast_add, hs] at h
      exact h

/-- Uniformize the sparse block table. For each width up to Z, pick a
certified larger block and divide by the *actual* width. For longer
widths, the tail proof partitions integer widths before dividing. -/
theorem sparseDensity_of_blocks {z density lower : ℝ} {Z : ℕ} (hZ : 2 ≤ Z)
    (hBlock : ∀ k : ℕ, lower ≤ k → k ≤ Z → ∃ B K : ℕ,
      k ≤ B ∧ (∀ u, blockCount z u B ≤ K) ∧ (K : ℝ) ≤ density*k)
    (hTail : ∀ k : ℕ, Z/2 ≤ k → k ≤ Z → ∃ B K : ℕ,
      k ≤ B ∧ (∀ u, blockCount z u B ≤ K) ∧ (K : ℝ) ≤ density*k) :
    ∀ u k : ℕ, lower ≤ k → (blockCount z u k : ℝ) ≤ density*k := by
  have hchoose (u k B K : ℕ) (hk : k ≤ B) (hK : ∀ u, blockCount z u B ≤ K)
      (hD : (K : ℝ) ≤ density*k) : (blockCount z u k : ℝ) ≤ density*k :=
    (Nat.cast_le.mpr ((blockCount_mono z u hk).trans (hK u))).trans hD
  intro u k hk
  by_cases h : k ≤ Z
  · obtain ⟨B,K,hB,hK,hD⟩ := hBlock k hk h
    exact hchoose u k B K hB hK hD
  · apply blockDensity_tail hZ _ u k (by omega)
    intro u' k' h₁ h₂
    obtain ⟨B,K,hB,hK,hD⟩ := hTail k' h₁ h₂
    exact hchoose u' k' B K hB hK hD

/-- The match against an integer block uses the ceiling of the real
width. In the long-block branch, the extra unit is paid by the factor
1 + 1/Z used by the archived suffix table. -/
theorem sparseReal_tail {z density : ℝ} {Z : ℕ} (hZ : 2 ≤ Z) (hd : 0 ≤ density)
    (hCap : ∀ u k : ℕ, Z/2 ≤ k → k ≤ Z → (blockCount z u k : ℝ) ≤ density*k)
    (u : ℕ) {y : ℝ} (hy : (Z : ℝ) ≤ y) :
    (blockCount z u ⌈y⌉₊ : ℝ) ≤ y*(density*(1+1/(Z : ℝ))) := by
  have hK : Z/2 ≤ ⌈y⌉₊ := (Nat.div_le_self _ _).trans
    (Nat.cast_le.mp (hy.trans (Nat.le_ceil y)))
  have hZ' : (0 : ℝ) < Z := Nat.cast_pos.mpr (by omega)
  have h₁ : 1 ≤ y/(Z : ℝ) := (le_div_iff₀ hZ').mpr (by simpa using hy)
  have h₂ : (⌈y⌉₊ : ℝ) ≤ y+1 :=
    (Nat.ceil_lt_add_one ((Nat.cast_nonneg Z).trans hy)).le
  calc
    _ ≤ density*(⌈y⌉₊ : ℝ) := blockDensity_tail hZ hCap u _ hK
    _ ≤ density*(y+y/(Z : ℝ)) :=
      mul_le_mul_of_nonneg_left (h₂.trans (add_le_add_right h₁ y)) hd
    _ = _ := by ring

end
end Legendre.P2.Smooth.Wheel
