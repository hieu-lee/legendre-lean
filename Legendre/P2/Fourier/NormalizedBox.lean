import Legendre.P2.Fourier.ResidueBox
import Legendre.P2.Fourier.BoxScale
import Legendre.P2.Fourier.WindowScales

/-! Evaluate the physical box fee in units of the full square-window length. -/

namespace Legendre.P2.Fourier

noncomputable section

def normalizedBoxPrice (ge : Bool) (L M N C η x y : ℝ) : ℝ :=
  let W := (2+Real.log (4*(1-(delta : ℝ))/(delta : ℝ)))/Real.pi
  let P := 16/(3*Real.pi) * (1/(Real.pi*(delta : ℝ)*(if ge then 2 else 1)))^(1/4 : ℝ)
  let b := boxMonomial L M N C
  Real.sqrt (x*η*y)*W*b 1 (1/2) 0 +
    1.59*Real.sqrt x*y*W*b (1/2) 1 0 +
    Real.sqrt (x*y*L)*(3/Real.pi)*b (3/2) (3/2) (-1/2) +
    (if ge then 2.84 else 2.39)*Real.sqrt x*y*P*b (1/4) (3/4) (1/4)

/-- The normalized four terms absorb the actual right endpoint and the lattice
stride in the rounded constants of the Tail interface. -/
theorem integrated_box_normalize (n : ℕ) (ge : Bool) (M N C η x y a₀ b₀ : ℝ)
    (hL : 200 ≤ Real.log ((n : ℝ)^2))
    (hM : 0 < M) (hN : 0 < N) (hC : 0 < C) (_hη : 0 ≤ η)
    (_hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a₀) (hb : 0 ≤ b₀)
    (hmod : ge = false → C = 2) :
    let L := Real.log ((n : ℝ)^2)
    integratedBoxPrice M N (if ge then 1 else 2) ((n : ℝ)^2/C)
      (shortLength n/C) (shiftLength n/C) L η x y a₀ b₀ / (2*n) ≤
      a₀*b₀ * normalizedBoxPrice ge L M N (if ge then C else 1) η x y := by
  let L := Real.log ((n : ℝ)^2)
  let A := shortLength n
  let B := shiftLength n
  let X := (n : ℝ)^2
  let K : ℝ := if ge then 2 else 1
  let T : ℝ := if ge then C else 1
  let s : ℝ := if ge then 1 else 2
  have ⟨hn, hB, hA⟩ := windowScale_bounds hL
  have hn' : (0 : ℝ) < n := by linarith
  have hX : 0 < X := by positivity
  have hs : 0 < s := by dsimp [s]; split <;> norm_num
  have hK : 0 < K := by dsimp [K]; split <;> norm_num
  have hT : 0 < T := by dsimp [T]; split <;> positivity
  have hδ : 0 < (delta : ℝ) := by norm_num [delta]
  have hB' : B = 2*(delta : ℝ)*n := by
    dsimp only [B, shiftLength]
    rw [show (delta : ℝ) = 0.27 by norm_num [delta]]
    ring
  have hA' : A = 2*(1-(delta : ℝ))*n := by
    dsimp only [A, shortLength]
    rw [show (delta : ℝ) = 0.27 by norm_num [delta]]
    ring
  have hnNat : 0 < n := by exact_mod_cast hn'
  have hExp : Real.exp (L/2) = n := exp_logSquare_half hnNat
  have hInv : Real.exp (-L/2) = (n : ℝ)⁻¹ := by
    rw [show -L/2 = -(L/2) by ring, Real.exp_neg, hExp]
  have hLog : Real.log n = L/2 := by
    rw [← hExp, Real.log_exp]
  have hL' : 0 ≤ L := by dsimp [L]; linarith
  have hW : 4*(A/C)/(B/C) = 4*(1-(delta : ℝ))/(delta : ℝ) := by
    rw [← mul_div_assoc, div_div_div_cancel_right₀ hC.ne', hA', hB',
      show 4*(2*(1-(delta : ℝ))*n) = (4*(1-(delta : ℝ)))*(2*n) by ring,
      show 2*(delta : ℝ)*n = (delta : ℝ)*(2*n) by ring]
    exact mul_div_mul_right _ _ (mul_ne_zero (by norm_num) hn'.ne')
  let W := (2+Real.log (4*(1-(delta : ℝ))/(delta : ℝ)))/Real.pi
  let P := 16/(3*Real.pi) * (1/(Real.pi*(delta : ℝ)*K))^(1/4 : ℝ)
  have hW₀ : 0 ≤ W := by
    dsimp [W]
    have he : 1 ≤ 4*(1-(delta : ℝ))/(delta : ℝ) := by norm_num [delta]
    positivity [Real.log_nonneg he]
  have hi₁ : boxMonomial L M N T 1 (1/2) 0 = M*N^(1/2 : ℝ)/n := by
    have hE : ((0 : ℝ)-1/2)*L = -L/2 := by ring
    simp only [boxMonomial, max_self, add_zero, sub_self, Real.rpow_zero, Real.rpow_one,
      mul_one, hE]
    rw [hInv]
    ring
  have hi₂ : boxMonomial L M N T (1/2) 1 0 = M^(1/2 : ℝ)*N/n := by
    have hE : ((0 : ℝ)-1/2)*L = -L/2 := by ring
    simp only [boxMonomial, max_self, add_zero, sub_self, Real.rpow_zero, Real.rpow_one,
      mul_one, hE]
    rw [hInv]
    ring
  have hH : (X/C)^(-1/2 : ℝ)/n = Real.sqrt C * Real.exp (-L) := by
    rw [Real.rpow_def_of_pos (div_pos hX hC), Real.log_div hX.ne' hC.ne',
      div_eq_mul_inv, ← hInv, ← Real.exp_add, Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos hC, ← Real.exp_add]
    change Real.exp ((L-Real.log C)*(-1/2) + -L/2) = _
    congr 1
    ring
  have hi₃ : boxMonomial L M N T (3/2) (3/2) (-1/2) =
      M^(3/2 : ℝ)*N^(3/2 : ℝ)*Real.sqrt T*Real.exp (-L) := by
    unfold boxMonomial
    norm_num [Real.sqrt_eq_rpow]
  have hH' : Real.sqrt (2/(Real.pi*s))*Real.sqrt C ≤ Real.sqrt T := by
    cases ge
    · simpa [s, T, hmod rfl] using harmonic_multiplier_le false
    · have h : Real.sqrt (2/Real.pi) ≤ 1 := by simpa using harmonic_multiplier_le true
      simpa [s, T] using mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg C)
  have hExpr : (X/C+A/C+B/C) = (X/C)*(1+2/(n : ℝ)) := by
    have hAB : A+B = 2*n := by rw [hA', hB']; ring
    rw [← add_div, ← add_div, add_assoc X A B, hAB, div_mul_eq_mul_div]
    congr 1
    dsimp only [X]
    rw [mul_add, mul_one, ← mul_div_assoc,
      show (n : ℝ)^2*2 = (2*n)*n by ring, mul_div_cancel_right₀ _ hn'.ne']
  have hprod : (M*N/(Real.pi*(B/C))) * (X/C+A/C+B/C) =
      (M*N) * (1/(Real.pi*(delta : ℝ)*K)) * (n : ℝ) *
        (1+2/(n : ℝ)) * (K/2) := by
    have hscalar : 1/(Real.pi*(delta : ℝ)*K)*(K/2) = 1/(Real.pi*(2*(delta : ℝ))) := by
      rw [div_mul_div_comm, one_mul,
        show Real.pi*(delta : ℝ)*K*2 = (Real.pi*(2*(delta : ℝ)))*K by ring]
      simpa only [one_mul] using
        (mul_div_mul_right (1 : ℝ) (Real.pi*(2*(delta : ℝ))) hK.ne')
    rw [hExpr]
    calc
      _ = (M*N*X)/(Real.pi*B)*(1+2/(n : ℝ)) := by
        rw [← mul_assoc, div_mul_div_comm,
          show Real.pi*(B/C)*C = Real.pi*B by rw [mul_assoc, div_mul_cancel₀ _ hC.ne']]
      _ = (M*N)*((n : ℝ)/(Real.pi*(2*(delta : ℝ))))*(1+2/(n : ℝ)) := by
        rw [hB', mul_div_assoc]
        dsimp only [X]
        rw [show Real.pi*(2*(delta : ℝ)*n) = (Real.pi*(2*(delta : ℝ)))*n by ring,
          pow_two, mul_div_mul_right _ _ hn'.ne']
      _ = (M*N)*n*(1/(Real.pi*(delta : ℝ)*K)*(K/2))*(1+2/(n : ℝ)) := by
        rw [hscalar]
        ring
      _ = _ := by ring
  have hCusp : (M*N/(Real.pi*(B/C)))^(1/4 : ℝ) * (X/C+A/C+B/C)^(1/4 : ℝ)/n =
      M^(1/4 : ℝ)*N^(1/4 : ℝ)*(1/(Real.pi*(delta : ℝ)*K))^(1/4 : ℝ) *
        Real.exp (-3/8*L) * (1+2/(n : ℝ))^(1/4 : ℝ)*(K/2)^(1/4 : ℝ) := by
    let c := 1/(Real.pi*(delta : ℝ)*K)
    let d := 1+2/(n : ℝ)
    have hc : 0 ≤ c := by dsimp [c]; positivity
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hhalf : 0 ≤ K/2 := by positivity
    have hsplit : (M*N/(Real.pi*(B/C)))^(1/4 : ℝ) * (X/C+A/C+B/C)^(1/4 : ℝ) =
        M^(1/4 : ℝ)*N^(1/4 : ℝ)*c^(1/4 : ℝ)*(n : ℝ)^(1/4 : ℝ)*d^(1/4 : ℝ)*(K/2)^(1/4 : ℝ) := by
      rw [← Real.mul_rpow (by positivity) (by positivity), hprod]
      change (M*N*c*(n : ℝ)*d*(K/2))^(1/4 : ℝ) = _
      rw [Real.mul_rpow (show 0 ≤ M*N*c*(n : ℝ)*d by positivity) hhalf,
        Real.mul_rpow (show 0 ≤ M*N*c*(n : ℝ) by positivity) hd,
        Real.mul_rpow (show 0 ≤ M*N*c by positivity) hn'.le,
        Real.mul_rpow (mul_nonneg hM.le hN.le) hc, Real.mul_rpow hM.le hN.le]
    have hnscale : (n : ℝ)^(1/4 : ℝ)/n = Real.exp (-3/8*L) := by
      rw [Real.rpow_def_of_pos hn', hLog, div_eq_mul_inv, ← hInv, ← Real.exp_add]
      congr 1
      ring
    rw [hsplit]
    change _ = M^(1/4 : ℝ)*N^(1/4 : ℝ)*c^(1/4 : ℝ)*
      Real.exp (-3/8*L)*d^(1/4 : ℝ)*(K/2)^(1/4 : ℝ)
    rw [← hnscale]
    ring
  have hKpow : (K/2)^(1/4 : ℝ) = if ge then 1 else (2 : ℝ)^(-1/4 : ℝ) := by
    cases ge
    · change ((1 : ℝ)/2)^(1/4 : ℝ) = (2 : ℝ)^(-1/4 : ℝ)
      rw [one_div, Real.inv_rpow (by norm_num), show (-1/4 : ℝ) = -(1/4) by norm_num,
        Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    · norm_num [K, Real.one_rpow]
  have hCusp' : Real.sqrt 8 * (1+2/(n : ℝ))^(1/4 : ℝ)*(K/2)^(1/4 : ℝ) ≤
      if ge then 2.84 else 2.39 := by rw [hKpow]; exact cusp_multiplier_le hn ge
  have hi₄ : boxMonomial L M N T (1/4) (3/4) (1/4) =
      M^(1/2 : ℝ)*N*Real.exp (-3/8*L) := by
    simp only [boxMonomial, max_eq_right (by norm_num : (0 : ℝ) ≤ 1/4),
      show (1/4 : ℝ)+1/4 = 1/2 by norm_num, show (3/4 : ℝ)+1/4 = 1 by norm_num,
      sub_self, Real.rpow_zero, Real.rpow_one, mul_one,
      show (1/4 : ℝ)-(1+1/4)/2 = -3/8 by norm_num]
  change integratedBoxPrice M N s (X/C) (A/C) (B/C) L η x y a₀ b₀ / (2*n) ≤
    a₀*b₀ * normalizedBoxPrice ge L M N T η x y
  unfold integratedBoxPrice normalizedBoxPrice
  dsimp only
  rw [hW, hi₁, hi₂, hi₃, hi₄]
  have hnorm (w : ℝ) : 2*a₀*b₀*w/(2*n) = a₀*b₀*(w/n) := by
    rw [show 2*a₀*b₀*w = (a₀*b₀*w)*2 by ring, mul_comm (2 : ℝ) n,
      mul_div_mul_right _ _ (by norm_num : (2 : ℝ) ≠ 0), mul_div_assoc]
  rw [hnorm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [add_div]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact (show _ = _ by ring).le
  · exact (show _ = _ by ring).le
  · have hrewrite :
      (3/Real.pi*Real.sqrt (2/(Real.pi*s))*Real.sqrt (x*y*L) *
        M^(3/2 : ℝ)*N^(3/2 : ℝ)*(X/C)^(-1/2 : ℝ))/n =
      (Real.sqrt (x*y*L)*(3/Real.pi)*M^(3/2 : ℝ)*N^(3/2 : ℝ)*Real.exp (-L)) *
        (Real.sqrt (2/(Real.pi*s))*Real.sqrt C) := by
      rw [mul_div_assoc, hH]
      ring
    rw [hrewrite]
    calc
      _ ≤ _ * Real.sqrt T := mul_le_mul_of_nonneg_left hH' (by positivity)
      _ = _ := by ring
  · have hrewrite :
      (16/(3*Real.pi)*(M*N/(Real.pi*(B/C)))^(1/4 : ℝ)*Real.sqrt 8*Real.sqrt x*y *
        M^(1/4 : ℝ)*N^(3/4 : ℝ)*(X/C+A/C+B/C)^(1/4 : ℝ))/n =
      (Real.sqrt x*y*P * (M^(1/4 : ℝ)*M^(1/4 : ℝ)) *
        (N^(3/4 : ℝ)*N^(1/4 : ℝ))*Real.exp (-3/8*L)) *
        (Real.sqrt 8*(1+2/(n : ℝ))^(1/4 : ℝ)*(K/2)^(1/4 : ℝ)) := by
      dsimp [P]
      rw [show (16/(3*Real.pi)*(M*N/(Real.pi*(B/C)))^(1/4 : ℝ)*Real.sqrt 8*Real.sqrt x*y *
        M^(1/4 : ℝ)*N^(3/4 : ℝ)*(X/C+A/C+B/C)^(1/4 : ℝ))/n =
        (16/(3*Real.pi)*Real.sqrt 8*Real.sqrt x*y*M^(1/4 : ℝ)*N^(3/4 : ℝ)) *
          ((M*N/(Real.pi*(B/C)))^(1/4 : ℝ)*(X/C+A/C+B/C)^(1/4 : ℝ)/n) by ring, hCusp]
      ring
    rw [hrewrite, ← Real.rpow_add hM, ← Real.rpow_add hN]
    norm_num
    exact (mul_le_mul_of_nonneg_left hCusp' (by positivity)).trans_eq (by
      dsimp [P, K]
      cases ge <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> ring_nf)

end
end Legendre.P2.Fourier
