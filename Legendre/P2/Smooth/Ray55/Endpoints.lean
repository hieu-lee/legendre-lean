import Legendre.P2.Smooth.Ray55.Model
import Legendre.P2.Interval.Expr

namespace Legendre.P2.Smooth.Ray55

open _root_.Legendre.P2.Interval

private theorem left_exp55 :
    (877199251318 : ℝ) < Real.exp (55/2) ∧ Real.exp (55/2) < 877199251319 := by
  constructor
  · simpa [Expr.denote] using
      Expr.closedLT 64 24 (.lit 877199251318) (.exp (.lit (55/2))) (by decide +kernel)
  · simpa [Expr.denote] using
      Expr.closedLT 64 24 (.exp (.lit (55/2))) (.lit 877199251319) (by decide +kernel)

private theorem right_exp55 :
    (1586013452313430 : ℝ) < Real.exp 35 ∧ Real.exp 35 < 1586013452313431 := by
  constructor
  · exact Expr.closedLT 64 24 (.lit 1586013452313430) (.exp (.lit 35)) (by decide +kernel)
  · exact Expr.closedLT 64 24 (.exp (.lit 35)) (.lit 1586013452313431) (by decide +kernel)

theorem inSlab_iff (n : ℕ) :
    InSlab n ↔ 877199251319 ≤ n ∧ n ≤ 1586013452313430 := by
  by_cases hz : n = 0
  · subst n
    norm_num [InSlab, logSquare]
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz)
  have he : Real.exp (logSquare n / 2) = (n : ℝ) := by
    unfold logSquare
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * Real.log (n : ℝ) / 2 = Real.log (n : ℝ) by ring, Real.exp_log hp]
  constructor
  · rintro ⟨hlo, hhi⟩
    have hlo' := Real.exp_le_exp.mpr (show 55/2 ≤ logSquare n / 2 by linarith)
    have hhi' := Real.exp_le_exp.mpr (show logSquare n / 2 ≤ 35 by linarith)
    rw [he] at hlo' hhi'
    have h1 : 877199251318 < n := by exact_mod_cast left_exp55.1.trans_le hlo'
    have h2 : n < 1586013452313431 := by exact_mod_cast hhi'.trans_lt right_exp55.2
    omega
  · rintro ⟨hlo, hhi⟩
    have hlo' : (877199251319 : ℝ) ≤ n := by exact_mod_cast hlo
    have hhi' : (n : ℝ) ≤ 1586013452313430 := by exact_mod_cast hhi
    rw [← he] at hlo' hhi'
    have h1 := Real.exp_lt_exp.mp (left_exp55.2.trans_le hlo')
    have h2 := Real.exp_lt_exp.mp (hhi'.trans_lt right_exp55.1)
    exact ⟨by linarith, by linarith⟩

end Legendre.P2.Smooth.Ray55
