import Legendre.P2.Smooth.Discharge.Wheel.AffineWheel
import Legendre.P2.Smooth.Discharge.Wheel.UniformReadout

namespace Legendre.P2.Smooth.Wheel

open PackedScan

private theorem wheel17_below (p : ℕ) (hp : p ∈ wheel17) : (p : ℝ) < 62 := by
  have h : ∀ q ∈ wheel17, q ≤ 17 := by decide +kernel
  exact (show (p : ℝ) ≤ 17 by exact_mod_cast h p hp).trans_lt (by norm_num)

private theorem wheel19_below (p : ℕ) (hp : p ∈ wheel19) : (p : ℝ) < 62 := by
  have h : ∀ q ∈ wheel19, q ≤ 19 := by decide +kernel
  exact (show (p : ℝ) ≤ 19 by exact_mod_cast h p hp).trans_lt (by norm_num)

theorem shortBlock17 {k cap : ℕ} (h : ∀ u, wheelCount modulus17 u k ≤ cap) (u : ℕ) :
    blockCount 62 u k ≤ cap := by
  have h' := blockCount_le_packed wheel17_primes wheel17_below u k
  rw [wheel17_derivation] at h'
  exact h'.trans (h (u+1))

theorem shortBlock19 {k cap : ℕ} (h : ∀ u, wheelCount modulus19 u k ≤ cap) (u : ℕ) :
    blockCount 62 u k ≤ cap := by
  have h' := blockCount_le_packed wheel19_primes wheel19_below u k
  rw [wheel19_derivation] at h'
  exact h'.trans (h (u+1))

theorem shortTail17 {e : DensityEnvelope} (hb : 0 < e.last)
    (h : (92160 : ℚ)/modulus17+5553120/modulus17/e.last ≤ e.tail) :
    ∀ u (Y : ℝ), (e.last : ℝ) ≤ Y → (blockCount 62 u ⌈Y⌉₊ : ℝ) ≤ Y*(e.tail : ℝ) := by
  intro u Y hy
  refine realDensity_of_affine (by decide) affine17 ?_ (Or.inl rfl) (Nat.cast_pos.mpr hb) hy ?_ u
  · intro p hp
    rw [ite_eq_left rfl] at hp
    exact wheel17_below p hp
  · have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    refine le_trans (le_of_eq ?_) h'
    push_cast
    ring

theorem shortTail19 {e : DensityEnvelope} (hb : 0 < e.last)
    (h : (1658880 : ℚ)/modulus19+211018560/modulus19/e.last ≤ e.tail) :
    ∀ u (Y : ℝ), (e.last : ℝ) ≤ Y → (blockCount 62 u ⌈Y⌉₊ : ℝ) ≤ Y*(e.tail : ℝ) := by
  intro u Y hy
  refine realDensity_of_affine (by decide) affine19 ?_
    (Or.inr rfl) (Nat.cast_pos.mpr hb) hy ?_ u
  · simpa only [ite_eq_right (by decide : modulus19 ≠ modulus17)] using wheel19_below
  · have h' := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at h'
    apply le_trans _ h'
    push_cast
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

end Legendre.P2.Smooth.Wheel
