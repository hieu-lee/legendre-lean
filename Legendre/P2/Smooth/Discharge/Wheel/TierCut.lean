import Legendre.P2.Smooth.Discharge.Wheel.Blocks

namespace Legendre.P2.Smooth.Ray

open Classical Finset Greaves _root_.Legendre.P2.Interval

def checkWheelTier (R : Ray) (tier : ℕ) : Bool :=
  Expr.checkLT 64 24 (fun _ => Box.point 0) (.lit (tier+1 : ℕ))
    (.exp (.lit (R.tau*R.lo*R.a)))

theorem wheelTier_le_cut {R : Ray} (C : R.Certificate) (ha : 0 ≤ R.a)
    {tier n : ℕ} (h : R.checkWheelTier tier = true) (hn : R.InSlab n) :
    ((tier+1 : ℕ) : ℝ) ≤ R.z n := by
  have h₀ : ((tier+1 : ℕ) : ℝ) < Real.exp (R.lowerEll*(R.a : ℝ)) := by
    simpa only [Expr.denote, lowerEll, Rat.cast_mul, Rat.cast_natCast]
      using Expr.closedLT 64 24 _ _ h
  have hℓ : R.lowerEll ≤ R.ell n :=
    mul_le_mul_of_nonneg_left hn.1 (Rat.cast_pos.mpr C.tau_pos).le
  exact h₀.le.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hℓ (Rat.cast_nonneg.mpr ha)))

/-- Once a block-cap table is proved at the discrete tier, it also bounds
the rough labels at the actual ray cutoff for every log level in the slab. -/
theorem wheelBlockCaps_of_tier {R : Ray} (C : R.Certificate) (ha : 0 ≤ R.a)
    {tier : ℕ} {M : ℕ → ℕ} (h : R.checkWheelTier tier = true)
    (hTier : Wheel.IntegerBlockCaps ((tier+1 : ℕ) : ℝ) M) :
    ∀ n, R.InSlab n → Wheel.IntegerBlockCaps (R.z n) M := by
  intro n hn u k
  apply le_trans _ (hTier u k)
  apply card_le_card
  intro m hm
  obtain ⟨hm,hrough⟩ := mem_filter.mp hm
  exact mem_filter.mpr ⟨hm,fun p hp => (wheelTier_le_cut C ha h hn).trans (hrough p hp)⟩

end Legendre.P2.Smooth.Ray
