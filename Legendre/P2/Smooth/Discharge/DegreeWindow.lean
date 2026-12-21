import Legendre.P2.Smooth.RayEndpoints

namespace Legendre.P2.Smooth.Ray

open _root_.Legendre.P2.Interval

def checkDegreeWindow (R : Ray) : Bool :=
  Expr.checkLT 80 28 (fun _ => Box.point 0) (.lit 2)
    (.mul (.lit (R.degreeSlack*R.lo)) (.exp (.lit ((R.lo : ℚ)/2))))

/-- The spare degree at the left endpoint pays the logarithmic increment
from n² to the strict square-window endpoint. -/
theorem degreeWindow_of_check {R : Ray} (C : R.Certificate) (hSlack : 0 ≤ R.degreeSlack)
    (hCheck : R.checkDegreeWindow = true) {n m : ℕ} (hn : R.InSlab n)
    (hm₀ : 0 < m) (hm : m < (n+1)^2) :
    (m : ℝ) < (R.cut n 1)^(R.degree : ℝ) := by
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (n_pos C hn)
  have h₂ : (2 : ℝ) < (R.degreeSlack : ℝ)*R.lo*Real.exp ((R.lo : ℝ)/2) := by
    simpa only [Expr.denote,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
      using Expr.closedLT 80 28 _ _ hCheck
  have hExp : Real.exp (logSquare n/2) = (n : ℝ) := by
    unfold logSquare
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    rw [show 2*Real.log (n : ℝ)/2 = Real.log n by ring,Real.exp_log hn₀]
  have hN : Real.exp ((R.lo : ℝ)/2) ≤ n := by
    rw [← hExp]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hn.1 (by norm_num))
  have hd₀ : 0 ≤ (R.degreeSlack : ℝ) := Rat.cast_nonneg.mpr hSlack
  have h₂n : (2 : ℝ)/(n : ℝ) < (R.degreeSlack : ℝ)*logSquare n := by
    apply (div_lt_iff₀ hn₀).mpr
    exact h₂.trans_le (mul_le_mul (mul_le_mul_of_nonneg_left hn.1 hd₀)
      hN (Real.exp_pos _).le (mul_nonneg hd₀ ((Nat.cast_nonneg R.lo).trans hn.1)))
  have hs : (0 : ℝ) < 1+1/(n : ℝ) := by positivity
  have hLog := Real.log_le_sub_one_of_pos hs
  have hEnd : Real.log (((n : ℝ)+1)^2) <
      (1+(R.degreeSlack : ℝ))*logSquare n := by
    rw [Real.log_pow,show (n : ℝ)+1 = (n : ℝ)*(1+1/(n : ℝ)) by field_simp,
      Real.log_mul hn₀.ne' hs.ne']
    unfold logSquare at h₂n ⊢
    norm_num only [Real.log_pow, Nat.cast_ofNat] at h₂n ⊢
    have hLog' : Real.log (1+1/(n : ℝ)) ≤ 1/(n : ℝ) :=
      hLog.trans_eq (by ring)
    have hadd : Real.log (n : ℝ) + Real.log (1+1/(n : ℝ)) ≤
        Real.log (n : ℝ) + 1/(n : ℝ) := by
      simpa only [add_comm] using add_le_add_left hLog' (Real.log (n : ℝ))
    calc
      _ ≤ 2 * (Real.log (n : ℝ) + 1/(n : ℝ)) :=
        mul_le_mul_of_nonneg_left hadd (by norm_num)
      _ = 2 * Real.log (n : ℝ) + 2/(n : ℝ) := by ring
      _ < 2 * Real.log (n : ℝ) + (R.degreeSlack : ℝ)*(2*Real.log (n : ℝ)) :=
        by simpa only [add_comm] using add_lt_add_left h₂n (2 * Real.log (n : ℝ))
      _ = _ := by ring
  have hDm := Real.log_lt_log (Nat.cast_pos.mpr hm₀)
    (show (m : ℝ) < ((n : ℝ)+1)^2 by exact_mod_cast hm)
  have heq : Real.log ((R.cut n 1)^(R.degree : ℝ)) =
      (1+(R.degreeSlack : ℝ))*logSquare n := by
    unfold cut
    rw [Real.log_rpow (Real.exp_pos _)]
    unfold ell degree
    simp only [mul_one,Real.log_exp,Rat.cast_div,Rat.cast_add,Rat.cast_one]
    field_simp [(Rat.cast_pos.mpr C.tau_pos : (0 : ℝ) < R.tau).ne']
  apply (Real.log_lt_log_iff (Nat.cast_pos.mpr hm₀)
    (Real.rpow_pos_of_pos (Real.exp_pos _) _)).mp
  change Real.log (m : ℝ) < Real.log ((R.cut n 1)^(R.degree : ℝ))
  rw [heq]
  exact hDm.trans hEnd

end Legendre.P2.Smooth.Ray
