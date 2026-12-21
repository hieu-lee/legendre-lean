import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic

namespace Legendre.P2.Smooth.Wheel

/-- Last finite wheel threshold. The last quote continues to hold above
this threshold, with no extrapolation of shorter log bins. -/
abbrev lastBin : ℕ := 1344

/-- Choose the occupied log bin and cap its index at saturation.
C j is a uniform density bound at threshold exp(j/64). The bound
is applied to a certified lower length, which may be smaller than the
actual translate width. -/
theorem logBin_price {x c s τ hiL height : ℝ} {lo hi : ℕ} (C : ℕ → ℝ)
    (hLo : 0 < lo) (hl : (lo : ℝ) ≤ 64*x) (hh : 64*x < (hi : ℝ))
    (hs : 0 < s) (hτ : 0 ≤ τ) (hC : ∀ j, 0 ≤ C j)
    (hxTop : τ*((x-c)/s) ≤ hiL)
    (hCoupled : ∀ j : ℕ, lo ≤ j → j < hi → j < lastBin →
      τ*(((j+1 : ℕ) : ℝ)/64-c)/s*C j ≤ height)
    (hTail : lastBin < hi → hiL*C lastBin ≤ height) :
    ∃ j : ℕ, 0 < j ∧ j ≤ lastBin ∧ (j : ℝ)/64 ≤ x ∧
      (τ*((x-c)/s))*C j ≤ height := by
  have hx₀ : 0 ≤ 64*x := (Nat.cast_nonneg lo).trans hl
  let j := ⌊64*x⌋₊
  have hlj : lo ≤ j := (Nat.le_floor_iff hx₀).mpr hl
  have hj : (j : ℝ) ≤ 64*x := Nat.floor_le hx₀
  have hjh : j < hi := Nat.cast_lt.mp (hj.trans_lt hh)
  have hxj : 64*x < (j : ℝ)+1 := Nat.lt_floor_add_one _
  by_cases h : j < lastBin
  · refine ⟨j,hLo.trans_le hlj,h.le,by linarith only [hj],?_⟩
    have hx' : x ≤ ((j+1 : ℕ) : ℝ)/64 := by push_cast; linarith only [hxj]
    have ht : τ*((x-c)/s) ≤ τ*(((j+1 : ℕ) : ℝ)/64-c)/s := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_sub_right hx' c) hs.le) hτ
    exact (mul_le_mul_of_nonneg_right ht (hC j)).trans (hCoupled j hlj hjh h)
  · have hr : lastBin ≤ j := le_of_not_gt h
    have hr' : (lastBin : ℝ) ≤ j := Nat.cast_le.mpr hr
    refine ⟨lastBin,by decide,le_rfl,(div_le_iff₀ (by norm_num)).mpr (hr'.trans (by simpa only [mul_comm] using hj)),?_⟩
    exact (mul_le_mul_of_nonneg_right hxTop (hC lastBin)).trans (hTail (hr.trans_lt hjh))

end Legendre.P2.Smooth.Wheel
