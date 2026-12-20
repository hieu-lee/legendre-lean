import Legendre.P2.Moment.Price
import Legendre.P2.Moment.ClassEulerData
import Legendre.P2.Selberg.ClassMass
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Analytic class-mass envelope

The coprime weighted count from `Selberg.ClassMass` gives the main term and
error term. Charging the error from each divisor with a quarter power gives
a decreasing affine function of the normalized radius to the power `-3/4`.
-/

namespace Legendre.P2.Moment

open Finset Real Selberg
noncomputable section

/-- Trading a power of the radius for a smaller Euler-product exponent in the remainder. -/
theorem excess_sum_le_power (P : ℕ) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) :
    (∑ d ∈ support x x with d.Coprime P, ∏ p ∈ d.primeFactors, excess 1 p) ≤
      x ^ a *
        ∏ p ∈ classPrimes P x, (1 + excess 1 p / (p : ℝ) ^ a) := by
  have hxq : 0 ≤ x ^ a := rpow_nonneg hx _
  calc
    _ ≤ ∑ d ∈ support x x with d.Coprime P,
        x ^ a * ∏ p ∈ d.primeFactors, excess 1 p / (p : ℝ) ^ a := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hdx, hsq, -⟩ := mem_support.mp (mem_filter.mp hd).1
      have hpos : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero hsq.ne_zero
      have hpow : (∏ p ∈ d.primeFactors, (p : ℝ) ^ a) = (d : ℝ) ^ a := by
        rw [Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p), ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree hsq]
      rw [prod_div_distrib, hpow, mul_div_assoc', le_div_iff₀ (rpow_pos_of_pos hpos _)]
      rw [mul_comm (x ^ a) (∏ p ∈ d.primeFactors, excess 1 p)]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow hpos.le hdx.le ha)
        (prod_nonneg fun p hp => excess_nonneg _ (Nat.prime_of_mem_primeFactors hp))
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_le_prod P x
        (fun p => excess 1 p / (p : ℝ) ^ a)
        (fun p hp => div_nonneg (excess_nonneg _ hp) (rpow_nonneg (Nat.cast_nonneg p) _))) hxq

/-- Class mass at radius `x`, using upper bounds on the two finite Euler products. -/
theorem classMass_one_le_envelope {x H₁ H₄ : ℝ} (hx : 0 ≤ x)
    (h₁ : (∏ p ∈ classPrimes 210 x, (1 + excess 1 p / p)) ≤ H₁)
    (h₄ : (∏ p ∈ classPrimes 210 x, (1 + excess 1 p / (p : ℝ) ^ (1/4 : ℝ))) ≤ H₄) :
    classMass 1 210 x ≤ (4/35) * H₁ * x^2 + (106/35) * H₄ * (x * x ^ (1/4 : ℝ)) := by
  have hmain := sum_le_prod 210 x (fun p => excess 1 p / p)
    (fun p hp => div_nonneg (excess_nonneg _ hp) (Nat.cast_nonneg p))
  have herr := excess_sum_le_power 210 hx (by norm_num : 0 ≤ (1/4 : ℝ))
  have h := classMass_le_sums 1 210 (fun _ hy => count210_one hy) hx
  norm_num only [Nat.reduceAdd, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, pow_one] at h
  have hmainCoef : 0 ≤ (8/35 : ℝ) * x^2 / 2 := by positivity
  have herrCoef : 0 ≤ (102/35 : ℝ) * x := by positivity
  calc
    _ ≤ 8/35 * x^2 / 2 * H₁ + 102/35 * x * (x ^ (1/4 : ℝ) * H₄) :=
      h.trans (add_le_add (mul_le_mul_of_nonneg_left (hmain.trans h₁) hmainCoef)
        (mul_le_mul_of_nonneg_left (herr.trans (mul_le_mul_of_nonneg_left h₄
          (rpow_nonneg hx _))) herrCoef))
    _ ≤ _ := by
      have hH₄ : 0 ≤ H₄ := (prod_nonneg fun p hp => by
        have hprime := (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2
        exact add_nonneg zero_le_one (div_nonneg (excess_nonneg _ hprime)
          (rpow_nonneg (Nat.cast_nonneg p) _))).trans h₄
      have hterm : 0 ≤ H₄ * (x * x ^ (1/4 : ℝ)) :=
        mul_nonneg hH₄ (mul_nonneg hx (rpow_nonneg hx _))
      calc
        _ = (4/35) * H₁ * x^2 + (102/35) * (H₄ * (x * x ^ (1/4 : ℝ))) := by ring
        _ ≤ (4/35) * H₁ * x^2 + (106/35) * (H₄ * (x * x ^ (1/4 : ℝ))) :=
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (by norm_num : (102/35 : ℝ) ≤ 106/35) hterm)
        _ = _ := by ring

private theorem classEuler {n : ℕ} (hn : n ≠ 0) {U : ℚ}
    (hU : eulerPrefix n 10080 true * (Interval.expPoint 16 (eulerTailArg n 10080)).hi ≤ U)
    (x : ℝ) :
    (∏ p ∈ classPrimes 210 x, (1 + excess 1 p / (p : ℝ) ^ (1 / n : ℝ))) ≤ (U : ℝ) :=
  euler_le (classPrimes 210 x)
    (fun _ h => (Nat.mem_primesBelow.mp (mem_filter.mp h).1).2) hn (by decide)
    true (fun _ _ h => (mem_filter.mp h).2) U hU

private theorem classEuler_one (x : ℝ) :
    (∏ p ∈ classPrimes 210 x, (1 + excess 1 p / p)) ≤ (1.035240 : ℝ) := by
  have h := classEuler (n := 1) (by decide) classEulerOneCertified x
  norm_num [rpow_one] at h ⊢
  exact h

private theorem classEuler_quarter (x : ℝ) :
    (∏ p ∈ classPrimes 210 x, (1 + excess 1 p / (p : ℝ) ^ (1/4 : ℝ))) ≤ (2.320974 : ℝ) := by
  have h := classEuler (n := 4) (by decide) classEulerQuarterCertified x
  exact_mod_cast h

/-- The analytic upper envelope on class mass, divided by the squared radius. -/
def analyticClass (R : ℝ) (s : ℕ) : ℝ :=
  ampProd 1 s / (s : ℝ)^2 *
    ((4/35) * 1.035240 + (106/35) * 2.320974 * ((s : ℝ)/R) ^ (3/4 : ℝ))

/-- The same vector at a lower positive radius majorizes the analytic vector
at any larger radius, which permits a common vector for unequal radii. -/
theorem analyticClass_antitone {R T : ℝ} (hR : 0 < R) (hRT : R ≤ T) (s : ℕ) :
    analyticClass T s ≤ analyticClass R s := by
  have hpow : ((s : ℝ)/T) ^ (3/4 : ℝ) ≤ ((s : ℝ)/R) ^ (3/4 : ℝ) :=
    rpow_le_rpow (div_nonneg (Nat.cast_nonneg s) (hR.le.trans hRT))
      (div_le_div_of_nonneg_left (Nat.cast_nonneg s) hR hRT) (by norm_num)
  unfold analyticClass
  have hz : 0 ≤ ampProd 1 s / (s : ℝ)^2 :=
    div_nonneg (ampProd_nonneg 1 s) (sq_nonneg _)
  have hcoef : 0 ≤ (106/35 : ℝ) * 2.320974 := by norm_num
  exact mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hpow hcoef)) hz

theorem supportClassMass_le_analytic (D : Finset ℕ) {R : ℝ} (hR : 0 < R)
    (hD : ∀ k ∈ D, (k : ℝ) < R ∧ Squarefree k) {s : ℕ} (hs : s ∣ 210) :
    supportClassMass D s ≤ R^2 * analyticClass R s := by
  have hsR : (0 : ℝ) < s := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hs (by decide : 0 < 210)
  let x := R / (s : ℝ)
  have hx : 0 < x := div_pos hR hsR
  have hw : x*x^(1/4 : ℝ) = x^2*((s : ℝ)/R)^(3/4 : ℝ) := by
    calc
      x*x^(1/4 : ℝ) = x^(1 + 1/4 : ℝ) := by rw [rpow_add hx, rpow_one]
      _ = x^(2 + -(3/4) : ℝ) := by norm_num
      _ = _ := by
        rw [show (s : ℝ)/R = x⁻¹ by simp [x, inv_div], ← rpow_neg_eq_inv_rpow,
          rpow_add hx, show x^(2 : ℝ) = x^(2 : ℕ) from rpow_natCast x 2]
  have h := (supportClassMass_le_full D R hD hs).trans
    (mul_le_mul_of_nonneg_left (classMass_one_le_envelope hx.le (classEuler_one x)
      (classEuler_quarter x)) (ampProd_nonneg _ _))
  refine h.trans_eq ?_
  change ampProd 1 s * ((4/35)*1.035240*x^2 + (106/35)*2.320974*(x*x^(1/4 : ℝ))) = _
  rw [hw, analyticClass]
  unfold x
  field_simp [hsR.ne']

/-- The analytic price for the signed discrepancy, normalized by `R ^ 4`. -/
def analyticCap (R : ℝ) : ℝ := signedClassForm (analyticClass R)

theorem analyticCap_antitone {R T : ℝ} (hR : 0 < R) (hRT : R ≤ T) :
    analyticCap T ≤ analyticCap R :=
  signedClassForm_mono (fun s _ => by
    unfold analyticClass
    exact mul_nonneg (div_nonneg (ampProd_nonneg 1 s) (sq_nonneg _))
      (add_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (rpow_nonneg (div_nonneg (Nat.cast_nonneg s) (hR.le.trans hRT)) _))))
    (fun s _ => analyticClass_antitone hR hRT s)

theorem signedClassForm_le_analytic (D : Finset ℕ) {R : ℝ} (hR : 0 < R)
    (hD : ∀ k ∈ D, (k : ℝ) < R ∧ Squarefree k) :
    signedClassForm (supportClassMass D) ≤ R^4 * analyticCap R := by
  have h := signedClassForm_mono (f := supportClassMass D)
    (fun s _ => sum_nonneg fun k _ => ampProd_nonneg 1 k)
    (fun _ hs => supportClassMass_le_analytic D hR hD hs)
  rwa [signedClassForm_scale, ← pow_mul] at h

/-- Signed discrepancy with an unconditional analytic class-mass cap. -/
theorem signed_discrepancy_le_analytic (D : Finset ℕ)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D)
    (X A : ℝ) {B q R : ℝ} (hB : 0 < B) (hq : 0 < q) (hR : 0 < R)
    (hD : ∀ k ∈ D, (k : ℝ) < R ∧ Squarefree k) :
    |∑ d ∈ D, ∑ e ∈ D, weight D d * weight D e * discrepancy X A B q (d.lcm e)| ≤
      q * R^4 * analyticCap R / (4*B*gram D^2) := by
  refine (signed_discrepancy_le_classes D hclosed (fun k hk => (hD k hk).2)
    X A hB hq).trans ?_
  calc
    _ ≤ q / (4*B) * (R^4 * analyticCap R) / gram D^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (signedClassForm_le_analytic D hR hD) (by positivity)) (sq_nonneg _)
    _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev]; ring

end
end Legendre.P2.Moment
