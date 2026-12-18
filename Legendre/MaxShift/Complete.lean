import Legendre.MaxShift.Fibres
open Finset
open scoped ComplexConjugate
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

private lemma epow (t : ℝ) (r : ℕ) : e (t*r)=(e t)^r := by
  induction r with
  | zero => simp [e]
  | succ r ih => rw [Nat.cast_succ,mul_add,mul_one,e_add,ih,pow_succ]

private lemma character_zero {q j : ℕ} (hj : 0 < j) (hjq : j < q) :
    ∑ r ∈ range q, e ((j:ℝ)/q*r)=0 := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast hj.trans hjq
  let t := (j:ℝ)/q
  have ht0 : 0 < t := by dsimp [t]; positivity
  have ht1 : t < 1 := (div_lt_one hq).mpr (by exact_mod_cast hjq)
  have he : e t ≠ 1 := by
    intro h
    have H := congrArg Complex.re h
    simp only [e,Complex.exp_ofReal_mul_I_re,Complex.one_re] at H
    rw [mul_assoc,Real.cos_two_mul] at H
    have hi := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht0) (mul_lt_of_lt_one_right Real.pi_pos ht1)
    nlinarith only [H,hi,Real.sin_sq_add_cos_sq (Real.pi*t)]
  change ∑ r ∈ range q, e (t*r)=0
  simp_rw [epow]
  apply (mul_eq_zero.mp ?_).resolve_right (sub_ne_zero.mpr he)
  rw [geom_sum_mul,←epow,show t*q=(j:ℝ) from div_mul_cancel₀ _ hq.ne',e_nat,sub_self]

private lemma select {q x y : ℕ} (hx : x < q) (hy : y < q) :
    (∑ r ∈ range q, e ((((x:ℝ)-y)/q)*r)) = if x=y then (q:ℂ) else 0 := by
  rcases lt_trichotomy x y with h|rfl|h
  · rw [ite_eq_right h.ne]
    have he := congrArg (conj : ℂ → ℂ) (character_zero (j:=y-x) (q:=q) (by omega) (by omega))
    simp only [map_sum,map_zero,←e_neg,Nat.cast_sub h.le] at he
    rw [←he]; apply sum_congr rfl; intro r _; congr 1; ring
  · simp [e]
  · rw [ite_eq_right h.ne']; simpa only [Nat.cast_sub h.le] using character_zero (q:=q) (j:=x-y) (by omega) (by omega)

/-- Coefficient for one positive numerator difference, prior to completing it. -/
private def mult (v w H k : ℕ) : ℂ :=
  ∑ h ∈ Icc 1 H, ∑ j ∈ Icc 1 H, if h*w=j*v+k then 1 else 0

private theorem coeff_exact {v w H D : ℕ} (hv : 0 < v) (hw : 0 < w)
    (hHv : H*v ≤ D) (hHw : H*w ≤ D) (hM : 2*D < v*w) {k : ℕ} (hk : k ≤ D) :
    ((v*w:ℕ):ℂ)*mult v w H k = ∑ r ∈ range (v*w), (conj (aperture v H r)*aperture w H r)*e (-(r:ℝ)/(v*w)*k) := by
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  have hw' : 0 < (w:ℝ) := by exact_mod_cast hw
  let F (r h j : ℕ) := e (((h*w:ℕ)-(j*v+k:ℕ):ℝ)/(v*w)*r)
  have hs (r : ℕ) : (conj (aperture v H r)*aperture w H r)*e (-(r:ℝ)/(v*w)*k) =
      ∑ h ∈ Icc 1 H, ∑ j ∈ Icc 1 H, F r h j := by
    simp only [aperture,map_sum,sum_mul,mul_sum,←e_neg,←e_add]
    rw [sum_comm]
    refine sum_congr rfl fun h _ => sum_congr rfl fun j _ => ?_
    unfold F; congr 1; push_cast; field_simp; ring
  simp_rw [hs]
  rw [sum_comm]
  unfold mult; rw [mul_sum]
  refine sum_congr rfl fun h hh => ?_
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hx : h*w < v*w := by have := (Nat.mul_le_mul_right w (mem_Icc.mp hh).2).trans hHw; omega
  have hy : j*v+k < v*w := by have := (Nat.mul_le_mul_right v (mem_Icc.mp hj).2).trans hHv; omega
  have he := select hx hy
  dsimp [F]
  push_cast at he ⊢
  rw [he]
  split_ifs <;> simp

private lemma pick (Φ : ℕ → ℂ) {a b D : ℕ} (ha : a ≤ D) :
    (∑ k ∈ Ioc 0 D, (if a=b+k then (1:ℂ) else 0)*Φ k) = if b<a then Φ (a-b) else 0 := by
  by_cases h : b<a
  · rw [ite_eq_left h,sum_eq_single_of_mem (a-b) (mem_Ioc.mpr ⟨by omega,by omega⟩)]
    · rw [ite_eq_left (show a=b+(a-b) by omega),one_mul]
    · intro k hk hne; rw [ite_eq_right (by omega),zero_mul]
  · rw [ite_eq_right h]; apply sum_eq_zero; intro k hk
    have := (mem_Ioc.mp hk).1
    rw [ite_eq_right (by omega),zero_mul]

/-- Exact finite Fourier completion of positive noncollision directions:
no coefficient tensor or nongeneric coprimality oracle is assumed. -/
theorem positive_completion {v w H D U : ℕ} (A : ℝ) (hv : 0 < v) (hw : 0 < w)
    (hHv : H*v ≤ D) (hHw : H*w ≤ D) (hM : 2*D < v*w) :
    ((v*w:ℕ):ℂ)*(∑ h ∈ Icc 1 H, ∑ j ∈ Icc 1 H,
      if j*v<h*w then ∑ u ∈ Ioc U (2*U), e (A*((h*w-j*v:ℕ):ℝ)/u) else 0) =
    ∑ r ∈ range (v*w), (conj (aperture v H r)*aperture w H r)*
      (∑ k ∈ Ioc 0 D, ∑ u ∈ Ioc U (2*U), e (A*k/u-(r:ℝ)/(v*w)*k)) := by
  let Φ (k : ℕ) := ∑ u ∈ Ioc U (2*U), e (A*k/u)
  let C (r : ℕ) := conj (aperture v H r)*aperture w H r
  have hinc : (∑ h ∈ Icc 1 H, ∑ j ∈ Icc 1 H, if j*v<h*w then Φ (h*w-j*v) else 0) =
      ∑ k ∈ Ioc 0 D, mult v w H k*Φ k := by
    simp only [mult,sum_mul]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun h hh => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j hj => ?_
    exact (pick Φ ((Nat.mul_le_mul_right w (mem_Icc.mp hh).2).trans hHw)).symm
  change ((v*w:ℕ):ℂ)*(∑ h ∈ Icc 1 H, ∑ j ∈ Icc 1 H, if j*v<h*w then Φ (h*w-j*v) else 0) = _
  rw [hinc,mul_sum]
  have hfour (k : ℕ) (hk : k ∈ Ioc 0 D) : ((v*w:ℕ):ℂ)*(mult v w H k*Φ k) =
      ∑ r ∈ range (v*w), (C r*e (-(r:ℝ)/(v*w)*k))*Φ k := by
    rw [←mul_assoc, coeff_exact hv hw hHv hHw hM (mem_Ioc.mp hk).2, sum_mul]
  rw [sum_congr rfl hfour,sum_comm]
  refine sum_congr rfl fun r _ => ?_
  change (∑ k ∈ Ioc 0 D, C r*e (-(r:ℝ)/(v*w)*k)*Φ k) = C r*_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_assoc]
  congr 1
  dsimp [Φ]; rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [←e_add]; congr 1; ring

end
end Legendre.SquareShift
