import Legendre.P2.Smooth.Discharge.Wheel.WheelDivide
import Legendre.P2.Smooth.Discharge.Wheel.PackedTransfer
import Legendre.P2.Ledger.Wheel510510
import Mathlib.Data.Nat.Count

namespace Legendre.P2.Smooth.Wheel

open Finset Greaves PackedScan Ledger

def wheel17 : List ℕ := [2,3,5,7,11,13,17]
def wheel19 : List ℕ := [2,3,5,7,11,13,17,19]
abbrev modulus17 : ℕ := 510510
abbrev modulus19 : ℕ := 9699690

theorem wheel17_primes (p : ℕ) (hp : p ∈ wheel17) : p.Prime := by
  have h : ∀ q ∈ wheel17, q.Prime := by decide +kernel
  exact h p hp

theorem wheel19_primes (p : ℕ) (hp : p ∈ wheel19) : p.Prime := by
  have h : ∀ q ∈ wheel19, q.Prime := by decide +kernel
  exact h p hp

theorem wheel17_derivation : wheel17.prod = modulus17 := by decide +kernel
theorem wheel19_derivation : wheel19.prod = modulus19 := by decide +kernel

def UniformAffine (W φ error : ℕ) : Prop :=
  ∀ s k : ℕ, |(W : ℤ)*wheelCount W s k-(φ : ℤ)*k| ≤ (error : ℤ)

private theorem wcount_add_width (W s k : ℕ) :
    wcount W (s+k) = wcount W s+wheelCount W s k := by
  unfold wcount
  rw [Nat.count_add]
  simp only [wheelCount, Nat.count_eq_card_filter_range]

/-- A pair of checked prefix deviations controls the deviation of every
half-open block. This uses the existing 510510 period receipt. -/
theorem affine17 : UniformAffine modulus17 92160 5460960 := by
  intro s k
  obtain ⟨h₁,h₂⟩ := wcount_dev (by decide) wheel_510510 s
  obtain ⟨h₃,h₄⟩ := wcount_dev (by decide) wheel_510510 (s+k)
  rw [phi510510] at h₁ h₂ h₃ h₄
  rw [wcount_add_width] at h₃ h₄
  push_cast at h₃ h₄
  rw [abs_le]
  push_cast [modulus17] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

/-- Removing the multiples of 19 creates a second 17-wheel block whose
length differs from k/19 by fewer than one label. -/
theorem affine19 : UniformAffine modulus19 1658880 209175360 := by
  intro s k
  let q := ceilq 19 s k-ceilq 19 s 0
  have h₁ := affine17 s k
  have h₂ := affine17 (ceilq 19 s 0) q
  have hk : k = 19*(k/19)+k%19 := (Nat.div_add_mod k 19).symm
  have hq := ceilq_range (by decide : 0 < 19) s (k/19) (k%19) (Nat.mod_lt _ (by decide))
  rw [← hk] at hq
  change k/19 ≤ q ∧ q ≤ k/19+(if k%19 = 0 then 0 else 1) at hq
  have qlo : (k : ℤ)-19*(q : ℤ) ≤ 18 := by omega
  have qhi : -18 ≤ (k : ℤ)-19*(q : ℤ) := by
    by_cases hr : k%19 = 0 <;> simp [hr] at hq <;> omega
  have hB : wheelCount modulus17 s k = wheelCount modulus19 s k +
      wheelCount modulus17 (ceilq 19 s 0) q :=
    (buchstab (by decide : Nat.Prime 19) (by decide : (19 : ℕ).Coprime modulus17) s k).2
  rw [hB,Nat.cast_add] at h₁
  rw [abs_le] at h₁ h₂ ⊢
  push_cast [modulus17, modulus19] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,qlo,qhi]

def affineUpper (W φ error k : ℕ) : ℕ := (φ*k+error)/W
def affineLower (W φ error k : ℕ) : ℕ := ((φ*k-error)+W-1)/W

theorem affineBounds {W φ error : ℕ} (hW : 0 < W) (h : UniformAffine W φ error) (s k : ℕ) :
    affineLower W φ error k ≤ wheelCount W s k ∧
      wheelCount W s k ≤ affineUpper W φ error k := by
  have hs := abs_le.mp (h s k)
  have hu : wheelCount W s k*W ≤ φ*k+error := by
    have hc : (wheelCount W s k*W : ℕ) ≤ φ*k+error := by
      exact_mod_cast (show (wheelCount W s k : ℤ)*(W : ℤ) ≤ (φ : ℤ)*k+error by
        linarith only [hs.2])
    exact hc
  have hl : φ*k ≤ wheelCount W s k*W+error := by
    exact_mod_cast (show (φ : ℤ)*k ≤ (wheelCount W s k : ℤ)*W+error by
      linarith only [hs.1])
  refine ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hW).mpr ?_),
    (Nat.le_div_iff_mul_le hW).mpr hu⟩
  rw [Nat.succ_mul]
  omega

/-- The bound on ceiling-width blocks, including the single extra unit
that takes the integer affine bound to a real interval width. -/
theorem realDensity_of_affine {W φ error : ℕ} (hW : 0 < W) (h : UniformAffine W φ error)
    {z Y b density : ℝ} (hz : ∀ p ∈ (if W = modulus17 then wheel17 else wheel19), (p : ℝ) < z)
    (hWheel : W = modulus17 ∨ W = modulus19)
    (hb : 0 < b) (hY : b ≤ Y)
    (hPrice : (φ : ℝ)/W+((error : ℝ)+φ)/W/b ≤ density) (u : ℕ) :
    (blockCount z u ⌈Y⌉₊ : ℝ) ≤ Y*density := by
  have hY' := hb.trans_le hY
  have hWr : (0 : ℝ) < W := Nat.cast_pos.mpr hW
  have hCnt : blockCount z u ⌈Y⌉₊ ≤ wheelCount W (u+1) ⌈Y⌉₊ := by
    rcases hWheel with rfl | rfl
    · rw [ite_eq_left rfl] at hz
      rw [← wheel17_derivation]
      exact blockCount_le_packed wheel17_primes hz _ _
    · rw [ite_eq_right (by decide : modulus19 ≠ modulus17)] at hz
      rw [← wheel19_derivation]
      exact blockCount_le_packed wheel19_primes hz _ _
  have hUpper := (abs_le.mp (h (u+1) ⌈Y⌉₊)).2
  have hCeil := (Nat.ceil_lt_add_one hY'.le).le
  have hU : (W : ℝ)*(wheelCount W (u+1) ⌈Y⌉₊ : ℝ) ≤ (φ : ℝ)*(⌈Y⌉₊ : ℝ)+error := by
    exact_mod_cast (show (W : ℤ)*wheelCount W (u+1) ⌈Y⌉₊ ≤ (φ : ℤ)*⌈Y⌉₊+error by
      linarith only [hUpper])
  have hB : (blockCount z u ⌈Y⌉₊ : ℝ) ≤ (φ : ℝ)/W*Y + ((error : ℝ)+φ)/W := by
    calc
      _ ≤ (wheelCount W (u+1) ⌈Y⌉₊ : ℝ) := Nat.cast_le.mpr hCnt
      _ ≤ ((φ : ℝ)*(⌈Y⌉₊ : ℝ)+error)/W := by
        apply (le_div_iff₀ hWr).mpr
        rw [mul_comm]
        exact hU
      _ ≤ ((φ : ℝ)*(Y+1)+error)/W :=
        div_le_div_of_nonneg_right
          (add_le_add_left (mul_le_mul_of_nonneg_left hCeil (Nat.cast_nonneg _)) _) hWr.le
      _ = _ := by ring
  refine hB.trans ?_
  have hD := div_le_div_of_nonneg_left (show 0 ≤ ((error : ℝ)+φ)/W by positivity) hb hY
  have hD' := add_le_add_right hD ((φ : ℝ)/W)
  calc
    _ = Y*((φ : ℝ)/W+((error : ℝ)+φ)/W/Y) := by field_simp [hY'.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (hD'.trans hPrice) hY'.le

end Legendre.P2.Smooth.Wheel
