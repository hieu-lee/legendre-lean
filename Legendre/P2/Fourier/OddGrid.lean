import Legendre.P2.Fourier.PowerTerms
import Legendre.P2.Fourier.RayTerms

/-! Sum the odd box monomials with the finite prime-axis cap. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

private theorem normalized_exponent (k : PriceTerm) :
    (if k.powers.2.2 < 0 then -(3/2 : ℝ) else -1) = -(1+k.polynomialPower) := by
  cases k <;> norm_num [PriceTerm.powers, PriceTerm.polynomialPower]

private theorem extra_exponent (k : PriceTerm) :
    (if (k.powers.2.2 : ℝ) < 0 then -(5/2 : ℝ) else -2) = -(1+k.polynomialPower+1) := by
  cases k <;> norm_num [PriceTerm.powers, PriceTerm.polynomialPower]

private theorem geometric_dyadic_le (S : Finset ℕ) {p : ℝ} (hp : 0 < p) :
    ∑ j ∈ S, ((2 : ℝ)^(-p))^j ≤ dyadicSum false p := by
  have h : HasSum (fun j : ℕ => ((2 : ℝ)^(-p))^j) (dyadicSum false p) := by
    simpa only [shellRatio, Bool.false_eq_true, ite_false, one_mul] using hasSum_dyadic false hp
  rw [← h.tsum_eq]
  exact h.summable.sum_le_tsum S (fun _ _ => by positivity)

theorem odd_grid_sum_le (mode : FourierMethod) (hmode : mode ≠ .ge) (k : PriceTerm)
    (l L t v H : ℝ) (Q D : Finset ℕ) (hl : 0 < l) (hL : l ≤ L) (htv : t < v)
    (hdec : FourierDecay mode l v H)
    (hQ : ∀ q ∈ Q, Real.exp ((tau : ℝ)*t*L) ≤ (q : ℝ)) :
    let U := Real.exp ((tau : ℝ)*v*L)
    let V := (supportFactor : ℝ)*Real.exp ((H-(tau : ℝ)*v)*L)
    L^(1+k.polynomialPower) *
      (∑ u ∈ Q.image (dyadicIndex U), ∑ d ∈ D.image (dyadicIndex V),
        if mode = .d then k.monomial L (dyadicTop V d) (dyadicTop U u) 1
        else k.monomial L (dyadicTop U u) (dyadicTop V d) 1) ≤
      (supportFactor : ℝ)^(max 0 (k.powers.2.2 : ℝ))*l^k.polynomialPower*k.scale mode l t v H 1 0 := by
  let A : ℝ := supportFactor
  let a := (tau : ℝ)*v
  let b := H-a
  let U := Real.exp (a*L)
  let V := A*Real.exp (b*L)
  let z : ℝ := k.powers.2.2
  let f := max 0 z
  let i : ℝ := if mode = .d then (k.powers.2.1 : ℝ) else (k.powers.1 : ℝ)
  let j : ℝ := if mode = .d then (k.powers.1 : ℝ) else (k.powers.2.1 : ℝ)
  let E := baseExponent mode v H k.powers.1 k.powers.2.1 z
  let P := 1+k.polynomialPower
  let cp := (i+f)*Real.log 2
  let cq := (i+f)*((tau : ℝ)*(v-t))
  have hL' := hl.trans_le hL
  have hA : 0 < A := by norm_num [A, supportFactor]
  have hτ : (0 : ℝ) < (tau : ℝ) := by norm_num [tau]
  have hi : 0 < i+f := by
    have hf : 0 ≤ f := le_max_left _ _
    unfold i
    split <;> cases k <;> norm_num [PriceTerm.powers] <;> linarith
  have hj : 0 < j+f := by
    have hf : 0 ≤ f := le_max_left _ _
    unfold j
    split <;> cases k <;> norm_num [PriceTerm.powers] <;> linarith
  have hE : E*l ≤ -P := by
    simpa only [P, normalized_exponent k] using hdec.2 _ (PriceTerm.powers_mem k)
  have hP : 0 ≤ P := by dsimp [P, PriceTerm.polynomialPower]; split <;> norm_num
  have hcp : 0 ≤ cp := mul_nonneg hi.le (Real.log_nonneg (by norm_num))
  have hcq : 0 ≤ cq := mul_nonneg hi.le (mul_nonneg hτ.le (sub_nonneg.mpr htv.le))
  have hcap (ℓ : ℝ) : -(cp+cq*ℓ) = -(i+f)*(Real.log 2+(tau : ℝ)*(v-t)*ℓ) := by
    dsimp only [cp, cq]
    ring
  have hEeq : E = i*a+j*b+z-1/2+f*(a+b-1/2) := by
    by_cases hm : mode = .d <;> simp [E, baseExponent, axes, hmode, hm, i, j, a, b, f]
  have hMono (u d : ℕ) :
      (if mode = .d then k.monomial L (dyadicTop V d) (dyadicTop U u) 1
        else k.monomial L (dyadicTop U u) (dyadicTop V d) 1) =
      A^(j+f)*Real.exp (E*L)*((2 : ℝ)^(-(i+f)))^u*((2 : ℝ)^(-(j+f)))^d := by
    by_cases hm : mode = .d
    · simp only [ite_eq_left hm, PriceTerm.monomial]
      rw [show boxMonomial L (dyadicTop V d) (dyadicTop U u) 1 k.powers.1 k.powers.2.1 z =
        boxMonomial L (dyadicTop U u) (dyadicTop V d) 1 k.powers.2.1 k.powers.1 z by
          unfold boxMonomial
          ring]
      simpa [U,V,i,j,f,hm,hEeq] using
        odd_boxMonomial_eq L A a b 1 k.powers.2.1 k.powers.1 z u d hA one_pos
    · simpa [U,V,i,j,f,hm,hEeq,PriceTerm.monomial] using
        odd_boxMonomial_eq L A a b 1 k.powers.1 k.powers.2.1 z u d hA one_pos
  have hqcap :
      ∑ u ∈ Q.image (dyadicIndex U), ((2 : ℝ)^(-(i+f)))^u ≤
        dyadicSum false (i+f)*(1-Real.exp (-(cp+cq*L))) := by
    calc
      _ ≤ (1-Real.exp (-(i+f)*(Real.log 2+a*L-(tau : ℝ)*t*L)))/
          (1-(2 : ℝ)^(-(i+f))) :=
        sum_prime_dyadic_le hi (show (tau : ℝ)*t*L ≤ a*L from by
          dsimp only [a]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htv.le hτ.le) hL'.le) Q hQ
      _ = _ := by
        rw [hcap, show Real.log 2+a*L-(tau : ℝ)*t*L =
          Real.log 2+(tau : ℝ)*(v-t)*L by dsimp only [a]; ring]
        change _ = (1/(1-(2 : ℝ)^(-(i+f))))*(1-Real.exp _)
        ring
  have hd := geometric_dyadic_le (D.image (dyadicIndex V)) hj
  have hδ₁ : 0 ≤ dyadicSum false (j+f) := by
    dsimp [dyadicSum]
    exact div_nonneg zero_le_one (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hj)).le)
  have hδ₂ : 0 ≤ dyadicSum false (i+f) := by
    dsimp [dyadicSum]
    exact div_nonneg zero_le_one (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hi)).le)
  have hray := odd_shell_ray_le hl hL hP hE hcp hcq
  change L^P *
      (∑ u ∈ Q.image (dyadicIndex U), ∑ d ∈ D.image (dyadicIndex V),
        if mode = .d then k.monomial L (dyadicTop V d) (dyadicTop U u) 1
        else k.monomial L (dyadicTop U u) (dyadicTop V d) 1) ≤ _
  simp_rw [hMono, ← mul_sum]
  rw [show (∑ u ∈ Q.image (dyadicIndex U),
      (A^(j+f)*Real.exp (E*L)*((2 : ℝ)^(-(i+f)))^u) *
        ∑ d ∈ D.image (dyadicIndex V), ((2 : ℝ)^(-(j+f)))^d) =
      A^(j+f)*Real.exp (E*L) *
        ((∑ u ∈ Q.image (dyadicIndex U), ((2 : ℝ)^(-(i+f)))^u) *
          ∑ d ∈ D.image (dyadicIndex V), ((2 : ℝ)^(-(j+f)))^d) by
      rw [← sum_mul, ← mul_sum, mul_assoc]]
  have hq₀ : 0 ≤ ∑ u ∈ Q.image (dyadicIndex U), ((2 : ℝ)^(-(i+f)))^u :=
    sum_nonneg fun _ _ => by positivity
  have hd₀ : 0 ≤ ∑ d ∈ D.image (dyadicIndex V), ((2 : ℝ)^(-(j+f)))^d :=
    sum_nonneg fun _ _ => by positivity
  have hprod := mul_le_mul hqcap hd hd₀ (hq₀.trans hqcap)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hprod (mul_nonneg (Real.rpow_nonneg hA.le _) (Real.exp_nonneg _)))
    (Real.rpow_nonneg hL'.le _)).trans ?_
  rw [show L^P*(A^(j+f)*Real.exp (E*L)*
      (dyadicSum false (i+f)*(1-Real.exp (-(cp+cq*L)))*dyadicSum false (j+f))) =
      (A^(j+f)*dyadicSum false (i+f)*dyadicSum false (j+f)) *
        (L^P*Real.exp (E*L)*(1-Real.exp (-(cp+cq*L)))) by ring]
  refine (mul_le_mul_of_nonneg_left hray
    (mul_nonneg (mul_nonneg (Real.rpow_nonneg hA.le _) hδ₂) hδ₁)).trans_eq ?_
  have hge : (mode == .ge) = false := beq_false_of_ne hmode
  have hscale : k.scale mode l t v H 1 0 =
      (dyadicSum false (i+f)*dyadicSum false (j+f)) *
        (if E*l ≤ -(P+1) then 1-Real.exp (-(i+f)*(Real.log 2+(tau : ℝ)*(v-t)*l)) else 1) *
        A^j*l*Real.exp (E*l) := by
    unfold PriceTerm.scale fourierScale
    simp only [hge, Bool.false_eq_true, ite_false]
    have hextra : (if (k.powers.2.2 : ℝ) < 0 then -(5/2 : ℝ) else -2) = -(P+1) :=
      extra_exponent k
    rw [hextra]
    by_cases hm : mode = .d <;> simp [i, j, hm, A, f, E, z]
  have hlpow : l^P = l*l^k.polynomialPower := by
    dsimp only [P]
    rw [Real.rpow_add hl, Real.rpow_one]
  change _ = A^f*l^k.polynomialPower*k.scale mode l t v H 1 0
  rw [hscale, hcap l, hlpow, Real.rpow_add hA j f]
  split_ifs <;> ring

end
end Legendre.P2.Fourier
