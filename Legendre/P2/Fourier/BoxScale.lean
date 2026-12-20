import Legendre.P2.Fourier.DyadicBoxes

/-! Scaling monomials from physical reciprocal boxes to the ledger exponents. -/

namespace Legendre.P2.Fourier

noncomputable section

/-- The physical powers after dividing by the window scale and including the
additional smoothing power when the frequency exponent is positive. -/
def boxMonomial (L M N C i j z : ℝ) : ℝ :=
  let f := max 0 z
  M^(i+f)*N^(j+f)*C^(f-z)*Real.exp ((z-(1+f)/2)*L)

private theorem log_dyadicTop {U : ℝ} (hU : 0 < U) (j : ℕ) :
    Real.log (dyadicTop U j) = Real.log U-j*Real.log 2 := by
  unfold dyadicTop
  rw [Real.log_div hU.ne' (by positivity), Real.log_pow]

private theorem dyadicTop_pos {U : ℝ} (hU : 0 < U) (j : ℕ) : 0 < dyadicTop U j := by
  unfold dyadicTop
  positivity

/-- The odd axes yield the usual geometric scale on each coordinate. The
physical factor two supplies the same power on every box of the block. -/
theorem odd_boxMonomial_eq (L A a b C i j z : ℝ) (u v : ℕ) (hA : 0 < A) (hC : 0 < C) :
    let f := max 0 z
    let E := i*a+j*b+z-1/2+f*(a+b-1/2)
    boxMonomial L (dyadicTop (Real.exp (a*L)) u)
      (dyadicTop (A*Real.exp (b*L)) v) C i j z =
      A^(j+f)*C^(f-z)*Real.exp (E*L) * ((2 : ℝ)^(-(i+f)))^u * ((2 : ℝ)^(-(j+f)))^v := by
  dsimp only [boxMonomial]
  have hu : 0 < Real.exp (a*L) := Real.exp_pos _
  have hv : 0 < A*Real.exp (b*L) := by positivity
  rw [Real.rpow_def_of_pos (dyadicTop_pos hu u), Real.rpow_def_of_pos (dyadicTop_pos hv v),
    log_dyadicTop hu u, log_dyadicTop hv v, Real.log_exp, Real.log_mul hA.ne' (Real.exp_ne_zero _), Real.log_exp]
  rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hC,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  simp only [← Real.exp_add]
  congr 1
  ring

/-- For the Selberg square the reduced radius contributes two factors of
`1/(ge)` where the phase contributes `ge²`. -/
theorem ge_boxMonomial_eq (L a b J g e i j z : ℝ) (u v : ℕ) (hg : 0 < g) (he : 0 < e) :
    let f := max 0 z
    let E := i*a+j*b+z-1/2+f*(a+b-1/2)
    boxMonomial L (dyadicTop (Real.exp (a*L-J)/(g*e)) u)
      (dyadicTop (Real.exp (b*L-J)/(g*e)) v) (g*e^2) i j z =
      g^(-(i+j+f+z))*e^(-(i+j+2*z)) * Real.exp (E*L-(i+j+2*f)*J) *
        ((2 : ℝ)^(-(i+f)))^u * ((2 : ℝ)^(-(j+f)))^v := by
  dsimp only [boxMonomial]
  have hu : 0 < Real.exp (a*L-J)/(g*e) := by positivity
  have hv : 0 < Real.exp (b*L-J)/(g*e) := by positivity
  rw [Real.rpow_def_of_pos (dyadicTop_pos hu u), Real.rpow_def_of_pos (dyadicTop_pos hv v),
    log_dyadicTop hu u, log_dyadicTop hv v,
    Real.log_div (Real.exp_ne_zero _) (mul_ne_zero hg.ne' he.ne'),
    Real.log_div (Real.exp_ne_zero _) (mul_ne_zero hg.ne' he.ne'), Real.log_exp, Real.log_exp,
    Real.rpow_def_of_pos (by positivity : 0 < g*e^2), Real.log_mul hg.ne' (pow_ne_zero _ he.ne'),
    Real.log_pow, Real.log_mul hg.ne' he.ne']
  rw [Real.rpow_def_of_pos hg, Real.rpow_def_of_pos he,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2), Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    ← Real.exp_nat_mul, ← Real.exp_nat_mul]
  simp only [← Real.exp_add]
  congr 1
  ring

end
end Legendre.P2.Fourier
