import Legendre.P2.Fourier.NormalizedBox

/-! Common indexing for the four monomials in the box and ray prices. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

inductive PriceTerm
  | diagonal | constant | harmonic | cusp
  deriving DecidableEq

namespace PriceTerm

instance : Fintype PriceTerm where
  elems := {.diagonal, .constant, .harmonic, .cusp}
  complete k := by cases k <;> simp

def powers : PriceTerm → ℚ × ℚ × ℚ
  | .diagonal => (1, 1/2, 0)
  | .constant => (1/2, 1, 0)
  | .harmonic => (3/2, 3/2, -1/2)
  | .cusp => (1/4, 3/4, 1/4)

theorem powers_mem (k : PriceTerm) : k.powers ∈ fourierPowers := by
  cases k <;> decide +kernel

def polynomialPower (k : PriceTerm) : ℝ := if k = .harmonic then 1/2 else 0

def multiplier (k : PriceTerm) (ge : Bool) (η x y : ℝ) : ℝ :=
  let W := (2+Real.log (4*(1-(delta : ℝ))/(delta : ℝ)))/Real.pi
  let P := 16/(3*Real.pi) * (1/(Real.pi*(delta : ℝ)*(if ge then 2 else 1)))^(1/4 : ℝ)
  match k with
  | .diagonal => Real.sqrt (x*η*y)*W
  | .constant => 1.59*Real.sqrt x*y*W
  | .harmonic => Real.sqrt (x*y)*(3/Real.pi)
  | .cusp => (if ge then 2.84 else 2.39)*Real.sqrt x*y*P

theorem multiplier_nonneg (k : PriceTerm) (ge : Bool) (η x y : ℝ) (hy : 0 ≤ y) :
    0 ≤ k.multiplier ge η x y := by
  have hW : 0 ≤ (2+Real.log (4*(1-(delta : ℝ))/(delta : ℝ)))/Real.pi := by
    have he : 1 ≤ 4*(1-(delta : ℝ))/(delta : ℝ) := by norm_num [delta]
    positivity [Real.log_nonneg he]
  cases k <;> unfold multiplier
  · exact mul_nonneg (Real.sqrt_nonneg _) hW
  · exact mul_nonneg (by positivity) hW
  · positivity
  · cases ge <;> norm_num [delta] <;> positivity

def monomial (k : PriceTerm) (L M N C : ℝ) : ℝ :=
  boxMonomial L M N C k.powers.1 k.powers.2.1 k.powers.2.2

def scale (k : PriceTerm) (mode : FourierMethod) (l t v H G J : ℝ) : ℝ :=
  fourierScale mode l t v H G J k.powers.1 k.powers.2.1 k.powers.2.2

end PriceTerm

private theorem sum_priceTerms (f : PriceTerm → ℝ) :
    ∑ k : PriceTerm, f k = f .diagonal+f .constant+f .harmonic+f .cusp := by
  have he : (univ : Finset PriceTerm) =
      {.diagonal, .constant, .harmonic, .cusp} := rfl
  rw [he]
  simp
  ring

theorem normalizedBoxPrice_eq_sum (ge : Bool) (L M N C η x y : ℝ) (_hL : 0 ≤ L)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    normalizedBoxPrice ge L M N C η x y =
      ∑ k : PriceTerm, k.multiplier ge η x y * L^k.polynomialPower * k.monomial L M N C := by
  rw [sum_priceTerms]
  simp [normalizedBoxPrice, PriceTerm.multiplier, PriceTerm.polynomialPower,
    PriceTerm.monomial, PriceTerm.powers]
  rw [Real.sqrt_mul (mul_nonneg hx hy), Real.sqrt_eq_rpow L]
  ring_nf
  all_goals simp

/-- The same four multipliers occur in the box fee and in the ledger price.
The thin odd divisor support contributes its additional smoothing power. -/
theorem fourierPrice_eq_sum (mode : FourierMethod) (l t v H Δ G J : ℝ)
    (_hl : 0 ≤ l) (hΔ : 0 ≤ Δ) (hw : 18 ≤ (tau : ℝ)*t*l-1) :
    let ge := mode == .ge
    let qDensity := primeBoxDensity l t Δ
    let (x, y) := if ge then (Δ, 1) else if mode = .d then (0.26, qDensity) else (qDensity, 0.26)
    let η : ℝ := if ge then 1 else 0.26
    let A : ℝ := if ge then 1 else supportFactor
    fourierPrice mode l t v H Δ G J =
      ((topExponent : ℝ)-t)*(tau : ℝ)/(1-(delta : ℝ)) *
        ((∑ k : PriceTerm, k.multiplier ge η x y * l^k.polynomialPower *
          A^(max 0 (k.powers.2.2 : ℝ))*k.scale mode l t v H G J) +
          (if ge then 0 else 64*l*Δ*Real.exp (((tau : ℝ)*v-1/2)*l))) := by
  let q := primeBoxDensity l t Δ
  have hq : 0 ≤ q := by
    dsimp [q, primeBoxDensity]
    apply le_min hΔ
    apply le_min _ (by norm_num)
    have hpos : 0 < (tau : ℝ)*t*l-1 := by linarith
    unfold epsilon
    positivity
  have hroot (x y : ℝ) (hxy : 0 ≤ x*y) :
      Real.sqrt (x*y*l) = Real.sqrt (x*y)*l^(1/2 : ℝ) := by
    rw [Real.sqrt_mul hxy, Real.sqrt_eq_rpow l]
  have hsupp : (Real.pi⁻¹*(10331/27000 : ℝ))^(1/4 : ℝ) =
      (Real.pi⁻¹*(100/27 : ℝ))^(1/4 : ℝ)*(10331/100000 : ℝ)^(1/4 : ℝ) := by
    rw [show Real.pi⁻¹*(10331/27000 : ℝ) =
      (Real.pi⁻¹*(100/27 : ℝ))*(10331/100000 : ℝ) by ring,
      Real.mul_rpow (by positivity) (by norm_num)]
  cases mode
  all_goals
    simp (disch := positivity) [fourierPrice, sum_priceTerms, PriceTerm.multiplier,
      PriceTerm.polynomialPower, PriceTerm.powers, PriceTerm.scale, beq_iff_eq,
      Rat.cast_div, Rat.cast_neg, hroot, max_eq_left (by norm_num : (-1/2 : ℝ) ≤ 0)]
  all_goals ring_nf
  all_goals try rw [hsupp]
  all_goals simp [Real.sqrt_eq_rpow l, mul_assoc, mul_left_comm, mul_comm]

end
end Legendre.P2.Fourier
