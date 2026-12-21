import Legendre.P2.Smooth.Discharge.Wheel.LayerPrice
import Legendre.P2.Smooth.Discharge.Wheel.Transfer

namespace Legendre.P2.Smooth.Wheel

open MeasureTheory Ray
noncomputable section

structure RefinedCell where
  leftIndex : ℕ
  rightIndex : ℕ
  price : QuadraticRow

/-- The algebraic cell checked by the layer receipt. The two endpoint
tests force the same integer-width indices throughout the cell. -/
theorem RefinedCell.sound (M : ℕ → ℕ) (hM : Monotone M)
    {κ Y : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {c : RefinedCell}
    (hcheck : c.price.check = true)
    (hlo : (c.price.lo : ℝ) ≤ Y) (hhi : Y ≤ c.price.hi)
    (hli : (c.leftIndex : ℝ) ≤ (1+κ)*(c.price.lo : ℝ))
    (hlj : (c.rightIndex : ℝ) ≤ (1-κ)*(c.price.lo : ℝ))
    (hri : (1+κ)*(c.price.hi : ℝ) ≤ (c.leftIndex : ℝ)+1)
    (hrj : (1-κ)*(c.price.hi : ℝ) ≤ (c.rightIndex : ℝ)+1)
    (hA : (c.price.a : ℝ) = layerCoefficientA M κ c.leftIndex c.rightIndex)
    (hB : (c.price.b : ℝ) = layerCoefficientB M κ c.leftIndex c.rightIndex) :
    (∫ θ in (0 : ℝ)..1, (M ⌈Y+κ*Y-2*(κ*Y)*θ⌉₊ : ℝ)) ≤ Y*(c.price.cap : ℝ) := by
  have hp : 0 < c.price.lo := (show 0 < c.price.lo ∧ _ from of_decide_eq_true hcheck).1
  have hY : 0 < Y := (Rat.cast_pos.mpr hp).trans_le hlo
  have hk₁ : 0 ≤ 1+κ := by linarith
  have hk₂ : 0 ≤ 1-κ := sub_nonneg.mpr hκ₁
  have h := layer_density_cell M hM hκ hY
    (hli.trans (mul_le_mul_of_nonneg_left hlo hk₁))
    ((mul_le_mul_of_nonneg_left hhi hk₁).trans hri)
    (hlj.trans (mul_le_mul_of_nonneg_left hlo hk₂))
    ((mul_le_mul_of_nonneg_left hhi hk₂).trans hrj)
  rw [mul_comm Y]
  apply (div_le_iff₀ hY).mp
  rw [h,← hA,← hB]
  exact quadraticRow_sound hcheck hlo hhi

/-- Tail and ordinary raw branches use actual ceiling-width caps.
The refined branch selects a checked cell covering the actual width. -/
def LayerCertificate (M : ℕ → ℕ) (z κ Y price : ℝ) : Prop :=
  (∀ u : ℕ, (blockCount z u ⌈Y⌉₊ : ℝ) ≤ Y*price) ∨
  ∃ c : RefinedCell, c.price.check = true ∧
    (c.price.lo : ℝ) ≤ Y ∧ Y ≤ c.price.hi ∧
    (c.leftIndex : ℝ) ≤ (1+κ)*(c.price.lo : ℝ) ∧
    (c.rightIndex : ℝ) ≤ (1-κ)*(c.price.lo : ℝ) ∧
    (1+κ)*(c.price.hi : ℝ) ≤ (c.leftIndex : ℝ)+1 ∧
    (1-κ)*(c.price.hi : ℝ) ≤ (c.rightIndex : ℝ)+1 ∧
    (c.price.a : ℝ) = layerCoefficientA M κ c.leftIndex c.rightIndex ∧
    (c.price.b : ℝ) = layerCoefficientB M κ c.leftIndex c.rightIndex ∧
    (c.price.cap : ℝ) ≤ price

theorem layerQuotes_of_certificates {R : Ray} (C : R.Certificate) (hδ : R.delta ≤ 1/2)
    {M : ℕ → ℕ} (hMono : Monotone M) {W : ℕ → ℝ}
    (h : ∀ n q j, R.InSlab n → 0 < q → 0 < j → j ≤ lastBin →
      Real.exp ((j : ℝ)/64) ≤ R.shortLength n/q →
      LayerCertificate M (R.z n) ((R.delta : ℝ)/(1-(R.delta : ℝ))) (R.shortLength n/q) (W j)) :
    R.LayerDensityQuotes M W := by
  intro n q j hn hq hj hj' hY
  rcases h n q j hn hq hj hj' hY with hRaw | ⟨c,hcheck,hlo,hhi,hli,hlj,hri,hrj,hA,hB,hTop⟩
  · exact Or.inl hRaw
  · right
    let δ : ℝ := R.delta
    have hd : 0 < δ := Rat.cast_pos.mpr C.delta_pos
    have hd' : δ < 1 := by
      show (R.delta : ℝ) < 1
      exact_mod_cast C.delta_lt_one
    have hhalf : δ ≤ 1/2 := by
      have h := (Rat.cast_le (K := ℝ)).mpr hδ
      push_cast at h
      exact h
    have hk : 0 < δ/(1-δ) := div_pos hd (sub_pos.mpr hd')
    have hk' : δ/(1-δ) ≤ 1 := (div_le_one (sub_pos.mpr hd')).mpr (by linarith)
    have hLength : R.shiftLength n/q = (δ/(1-δ))*(R.shortLength n/q) := by
      change 2*δ*(n : ℝ)/q = (δ/(1-δ))*(2*(1-δ)*(n : ℝ)/q)
      field_simp [(sub_pos.mpr hd').ne']
    rw [hLength]
    exact (RefinedCell.sound M hMono hk hk' hcheck hlo hhi hli hlj hri hrj hA hB).trans
      (mul_le_mul_of_nonneg_left hTop ((Real.exp_pos _).le.trans hY))

end
end Legendre.P2.Smooth.Wheel
