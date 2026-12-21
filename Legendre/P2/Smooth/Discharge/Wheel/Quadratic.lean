import Mathlib.Tactic

namespace Legendre.P2.Smooth.Wheel

/-- A single span between two consecutive count knots. The cap is for
the whole closed span in the length variable. -/
structure QuadraticRow where
  lo : ℚ
  hi : ℚ
  a : ℚ
  b : ℚ
  cap : ℚ

def polynomial (a b x : ℚ) : ℚ := a*x+b*x^2

def QuadraticRow.check (r : QuadraticRow) : Bool :=
  decide (0 < r.lo ∧ r.lo ≤ r.hi ∧
    polynomial r.a r.b (1/r.hi) ≤ r.cap ∧ polynomial r.a r.b (1/r.lo) ≤ r.cap ∧
    (r.b < 0 → 1/r.hi ≤ -r.a/(2*r.b) → -r.a/(2*r.b) ≤ 1/r.lo →
      polynomial r.a r.b (-r.a/(2*r.b)) ≤ r.cap))

private theorem quadratic_le {a b l h x M : ℝ} (hlx : l ≤ x) (hxh : x ≤ h)
    (hl : a*l+b*l^2 ≤ M) (hh : a*h+b*h^2 ≤ M)
    (hVertex : b < 0 → l ≤ -a/(2*b) → -a/(2*b) ≤ h →
      a*(-a/(2*b))+b*(-a/(2*b))^2 ≤ M) :
    a*x+b*x^2 ≤ M := by
  by_cases hb : 0 ≤ b
  · have hcurve := mul_nonneg hb (mul_nonneg (sub_nonneg.mpr hlx) (sub_nonneg.mpr hxh))
    by_cases hs : 0 ≤ a+b*(l+h)
    · have hline := mul_nonneg hs (sub_nonneg.mpr hxh)
      nlinarith only [hcurve,hline,hh]
    · have hline := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hs) (sub_nonneg.mpr hlx)
      nlinarith only [hcurve,hline,hl]
  · have hb' : b < 0 := lt_of_not_ge hb
    let z := -a/(2*b)
    have hz : a+2*b*z = 0 := by
      unfold z
      have he := div_mul_cancel₀ (-a) (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hb'.ne)
      linarith only [show 2*b*(-a/(2*b)) = -a by rw [mul_comm]; exact he]
    by_cases hzl : z < l
    · have hs : a+b*(x+l) ≤ 0 := by
        have h := mul_nonpos_of_nonpos_of_nonneg hb'.le (show 0 ≤ x+l-2*z by linarith)
        linarith only [h,hz]
      have hd := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlx) hs
      nlinarith only [hd,hl]
    · by_cases hhz : h < z
      · have hs : 0 ≤ a+b*(x+h) := by
          have h := mul_nonneg_of_nonpos_of_nonpos hb'.le (show x+h-2*z ≤ 0 by linarith)
          linarith only [h,hz]
        have hd := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hxh) hs
        nlinarith only [hd,hh]
      · have hm := hVertex hb' (le_of_not_gt hzl) (le_of_not_gt hhz)
        have hxz := mul_nonpos_of_nonpos_of_nonneg hb'.le (sq_nonneg (x-z))
        have hz' := congrArg (fun t : ℝ => t*(x-z)) hz
        nlinarith only [hm,hxz,hz']

/-- The ceiling layer integrals are affine between count knots, so their
density is quadratic in reciprocal length. Endpoint and vertex checks
bound that quadratic on the whole span. -/
theorem quadraticRow_sound {r : QuadraticRow} (hc : r.check = true)
    {y : ℝ} (hy₁ : (r.lo : ℝ) ≤ y) (hy₂ : y ≤ r.hi) :
    (r.a : ℝ)/y+(r.b : ℝ)/y^2 ≤ (r.cap : ℝ) := by
  obtain ⟨hlo, _, hleft, hright, hVertex⟩ := of_decide_eq_true hc
  have hl : (0 : ℝ) < r.lo := Rat.cast_pos.mpr hlo
  have hy := hl.trans_le hy₁
  have hh := hy.trans_le hy₂
  have hE₁ : (r.a : ℝ)*(r.hi : ℝ)⁻¹+(r.b : ℝ)*((r.hi : ℝ)⁻¹)^2 ≤ (r.cap : ℝ) := by
    exact_mod_cast (show r.a*r.hi⁻¹+r.b*(r.hi⁻¹)^2 ≤ r.cap by
      simpa only [polynomial, one_div] using hleft)
  have hE₂ : (r.a : ℝ)*(r.lo : ℝ)⁻¹+(r.b : ℝ)*((r.lo : ℝ)⁻¹)^2 ≤ (r.cap : ℝ) := by
    exact_mod_cast (show r.a*r.lo⁻¹+r.b*(r.lo⁻¹)^2 ≤ r.cap by
      simpa only [polynomial, one_div] using hright)
  have h := quadratic_le ((inv_le_inv₀ hh hy).mpr hy₂) ((inv_le_inv₀ hy hl).mpr hy₁) hE₁ hE₂
  have hv (hb : (r.b : ℝ) < 0) (h₁ : (r.hi : ℝ)⁻¹ ≤ -(r.a : ℝ)/(2*r.b))
      (h₂ : -(r.a : ℝ)/(2*r.b) ≤ (r.lo : ℝ)⁻¹) :
      (r.a : ℝ)*(-(r.a : ℝ)/(2*r.b))+(r.b : ℝ)*(-(r.a : ℝ)/(2*r.b))^2 ≤ (r.cap : ℝ) := by
    have ht := hVertex (by exact_mod_cast hb)
      (by rw [one_div]; exact_mod_cast h₁) (by rw [one_div]; exact_mod_cast h₂)
    exact_mod_cast (show r.a*(-r.a/(2*r.b))+r.b*(-r.a/(2*r.b))^2 ≤ r.cap from ht)
  simpa only [div_eq_mul_inv, inv_pow] using h hv

end Legendre.P2.Smooth.Wheel
