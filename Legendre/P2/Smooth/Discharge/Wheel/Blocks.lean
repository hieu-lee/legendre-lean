import Legendre.P2.Smooth.Discharge.Wheel.Threshold
import Legendre.P2.Smooth.Discharge.Wheel.Window

namespace Legendre.P2.Smooth.Wheel

open Classical Finset Greaves
noncomputable section

def blockCount (z : ℝ) (u k : ℕ) : ℕ :=
  ((Finset.Ioc u (u+k)).filter fun p => Rough p z).card

theorem blockCount_mono (z : ℝ) (u : ℕ) : Monotone (blockCount z u) := by
  intro k l hkl
  unfold blockCount
  apply card_le_card
  apply filter_subset_filter
  intro p hp
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hp
  exact Finset.mem_Ioc.mpr ⟨h₁,h₂.trans (Nat.add_le_add_left hkl u)⟩

theorem blockCount_extend {z : ℝ} {u k l : ℕ} (hkl : k ≤ l) :
    blockCount z u l ≤ blockCount z u k+(l-k) := by
  let small := (Finset.Ioc u (u+k)).filter (fun p => Rough p z)
  let large := (Finset.Ioc u (u+l)).filter (fun p => Rough p z)
  have hs : small ⊆ large := by
    intro p hp
    obtain ⟨hpI, hpR⟩ := mem_filter.mp hp
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hpI
    exact mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h₁,h₂.trans (Nat.add_le_add_left hkl u)⟩,hpR⟩
  have hd : large \ small ⊆ Finset.Ioc (u+k) (u+l) := by
    intro p hp
    obtain ⟨hpL,hpS⟩ := mem_sdiff.mp hp
    obtain ⟨hpI,hpR⟩ := mem_filter.mp hpL
    obtain ⟨h₁,h₂⟩ := Finset.mem_Ioc.mp hpI
    exact Finset.mem_Ioc.mpr
      ⟨lt_of_not_ge (fun h => hpS (mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h₁,h⟩,hpR⟩)),h₂⟩
  have hcard := card_le_card hd
  rw [card_sdiff_of_subset hs, Nat.card_Ioc] at hcard
  change large.card ≤ small.card+(l-k)
  omega

/-- Any certified block of length k can quote a different length, by
embedding the shorter block or paying one for each added label. -/
theorem blockCount_transfer (z : ℝ) (u k l cap : ℕ) (h : blockCount z u k ≤ cap) :
    blockCount z u l ≤ cap+(l-k) := by
  rcases le_total l k with hl | hl
  · exact ((blockCount_mono z u hl).trans h).trans (Nat.le_add_right _ _)
  · exact (blockCount_extend hl).trans (Nat.add_le_add_right h _)

/-- Raw density bounds are uniform over the start and integer width
provided the width passes the corresponding exponential threshold. -/
def RawBlockQuotes (z : ℝ) (W : ℕ → ℕ) : Prop :=
  ∀ (r : Threshold) (u k : ℕ), 0 < r.j → r.j ≤ 1344 →
    Real.exp ((r.j : ℝ)/64) ≤ k →
    (blockCount z u k : ℝ) ≤ (k : ℝ)*((W r.j : ℝ)/10^10)

/-- Read the integer cap at an eligible threshold and use it at any
target width. This is the arithmetic behind the two tightening sweeps. -/
theorem rawBlock_transfer {z : ℝ} {W : ℕ → ℕ} (hRaw : RawBlockQuotes z W)
    {r : Threshold} (hr : r.check = true) (hj₀ : 0 < r.j) (hj : r.j ≤ 1344)
    (u k l : ℕ) (hk : r.upper ≤ k) :
    blockCount z u l ≤ k*W r.j/10^10+(l-k) := by
  have he : Real.exp ((r.j : ℝ)/64) ≤ (k : ℝ) :=
    (threshold_sound hr).2.2.le.trans (Nat.cast_le.mpr hk)
  have h := hRaw r u k hj₀ hj he
  have h' : ((blockCount z u k*10^10 : ℕ) : ℝ) ≤ ((k*W r.j : ℕ) : ℝ) := by
    have hmul := (le_div_iff₀ (by norm_num : (0 : ℝ) < 10^10)).mp
      (show (blockCount z u k : ℝ) ≤ (k : ℝ)*(W r.j : ℝ)/10^10 by
        rwa [mul_div_assoc])
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hmul
  have hnat := Nat.cast_le.mp h'
  exact blockCount_transfer z u k l _ ((Nat.le_div_iff_mul_le (by decide)).2 hnat)

end
end Legendre.P2.Smooth.Wheel
