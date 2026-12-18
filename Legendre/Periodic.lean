import Legendre.KusminLandau
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Field

/-!
# Completing a bounded periodic weight

Finite Fourier inversion writes any q-periodic coefficient as linear
twists. Parseval bounds the total coefficient norm by √q, while the
constant coefficient is bounded by one. Keeping these two prices
separate avoids paying √q in the small-drop regime.
-/

open Finset Real
open scoped ComplexConjugate
namespace Legendre.Reciprocal

private theorem nontrivial {x : ℝ} (hx : 0 < x) (hu : x < 1) : e x ≠ 1 := by
  intro h
  have hc := congrArg Complex.re h
  simp only [e,Complex.exp_ofReal_mul_I_re,Complex.one_re] at hc
  rw [mul_assoc,Real.cos_two_mul] at hc
  have hp := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx)
    (mul_lt_of_lt_one_right Real.pi_pos hu)
  nlinarith only [Real.sin_sq_add_cos_sq (π*x),hc,hp]

private theorem e_mul (x : ℝ) (j : ℕ) : e (x*j) = (e x)^j := by
  induction j with
  | zero => simp [e]
  | succ j ih => rw [Nat.cast_succ,mul_add,mul_one,e_add,ih,pow_succ]

private noncomputable def χ (q j u : ℕ) := e ((j:ℝ)/q*u)

private theorem orthogonal {q x y : ℕ} (hx : x < q) (hy : y < q) :
    (∑ j ∈ range q, χ q j x * conj (χ q j y)) = if x=y then (q:ℂ) else 0 := by
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.zero_lt_of_lt hx
  let z := ((x:ℝ)-y)/q
  have hz (j : ℕ) : χ q j x * conj (χ q j y) = (e z)^j := by
    rw [χ,χ,←e_neg,←e_add,←e_mul]
    congr 1
    unfold z
    ring
  simp_rw [hz]
  by_cases h : x=y
  · subst y
    simp [z,e]
  rw [ite_eq_right h]
  have hne : e z ≠ 1 := by
    have hx' : (x:ℝ) < q := by exact_mod_cast hx
    have hy' : (y:ℝ) < q := by exact_mod_cast hy
    rcases lt_or_gt_of_ne h with h | h
    · have hxy : (x:ℝ) < y := by exact_mod_cast h
      have hh := nontrivial (x:=-z) (by unfold z; rw [←neg_div]; exact div_pos (by linarith) hq)
        (by unfold z; rw [←neg_div,div_lt_iff₀ hq]; linarith [Nat.cast_nonneg (α:=ℝ) x])
      exact fun he => hh (by rw [e_neg,he,map_one])
    · have hxy : (y:ℝ) < x := by exact_mod_cast h
      exact nontrivial (div_pos (sub_pos.mpr hxy) hq)
        (by rw [div_lt_iff₀ hq]; linarith [Nat.cast_nonneg (α:=ℝ) y])
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hne)
  rw [geom_sum_mul,←e_mul,show z*q=(x:ℝ)+ -y by unfold z; rw [div_mul_cancel₀ _ hq.ne',sub_eq_add_neg],
    e_add,e_nat,e_neg,e_nat,map_one,mul_one,sub_self]

private theorem periodic {q : ℕ} (hq : 0 < q) (j u : ℕ) :
    χ q j u = χ q j (u%q) := by
  have hu : (u:ℝ) = ((u%q:ℕ):ℝ)+q*((u/q:ℕ):ℝ) :=
    by exact_mod_cast (Nat.mod_add_div u q).symm
  have he : (j:ℝ)/q*u=(j:ℝ)/q*((u%q:ℕ):ℝ)+((j*(u/q):ℕ):ℝ) := by
    rw [Nat.cast_mul]
    field_simp
    linarith only [congrArg (fun x : ℝ => j*x) hu]
  rw [χ,χ,he,e_add,e_nat,mul_one]

private theorem expansion {q : ℕ} (hq : 0 < q) (w : ℕ → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1) :
    ∃ c : ℕ → ℂ, ‖c 0‖ ≤ 1 ∧ (∑ j ∈ range q, ‖c j‖) ≤ √q ∧
      ∀ u, w (u%q) = ∑ j ∈ range q, c j * conj (χ q j u) := by
  let c := fun j => (∑ i ∈ range q, w i * χ q j i)/(q:ℂ)
  have he (u : ℕ) : w (u%q) = ∑ j ∈ range q, c j * conj (χ q j u) := by
    simp_rw [periodic hq _ u]
    unfold c
    simp only [div_mul_eq_mul_div,←sum_div,sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [←mul_sum]
    rw [sum_eq_single_of_mem (u%q) (mem_range.mpr (Nat.mod_lt _ hq))]
    · rw [orthogonal (Nat.mod_lt _ hq) (Nat.mod_lt _ hq),ite_eq_left rfl,
        mul_div_cancel_right₀ _ (by exact_mod_cast hq.ne')]
    · intro i hi h
      rw [orthogonal (mem_range.mp hi) (Nat.mod_lt _ hq),ite_eq_right h,mul_zero]
  have hc : (∑ j ∈ range q, ‖c j‖^2) = (∑ i ∈ range q, ‖w i‖^2)/(q:ℝ) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_natCast,
      ←Complex.normSq_eq_norm_sq,←Complex.mul_conj]
    have hstep (j : ℕ) :
        c j * conj (c j) = (∑ i ∈ range q, w i * χ q j i * conj (c j))/(q:ℂ) := by
      rw [←sum_mul]
      exact div_mul_eq_mul_div _ _ _
    simp_rw [hstep]
    rw [←sum_div,sum_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hwi : w i = ∑ j ∈ range q, c j * conj (χ q j i) := by
      simpa only [Nat.mod_eq_of_lt (mem_range.mp hi)] using he i
    conv_rhs => rhs; rw [hwi,map_sum]
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul,starRingEnd_self_apply]
    ring
  have hsq : ∑ j ∈ range q, ‖c j‖^2 ≤ 1 := by
    rw [hc,div_le_one (by positivity)]
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using
      sum_le_sum (s:=range q) (g:=fun _ => (1:ℝ)) fun i _ =>
        pow_le_one₀ (norm_nonneg _) (hw i) (n:=2)
  refine ⟨c,?_,?_,he⟩
  · have hh := (single_le_sum (s:=range q) (f:=fun i => ‖c i‖^2)
      (fun _ _ => sq_nonneg _) (mem_range.mpr hq)).trans hsq
    nlinarith only [hh,sq_nonneg (‖c 0‖-1)]
  · apply Real.le_sqrt_of_sq_le
    have hs := sum_mul_sq_le_sq_mul_sq (range q) (fun _ => (1:ℝ)) (fun j => ‖c j‖)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_range] at hs
    exact hs.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hsq)

/-- A linear-phase estimate with separate costs at frequency zero
and across the spectrum gives a bound for arbitrary periodic weights. -/
theorem periodic_bound {q : ℕ} (hq : 0 < q) (w : ℕ → ℂ) (hw : ∀ i, ‖w i‖ ≤ 1)
    (S : Finset ℕ) (g : ℕ → ℝ) {B C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (h : ∀ j ∈ range q, ‖∑ u ∈ S, e (g u - (j:ℝ)/q*u)‖ ≤ C + if j=0 then B else 0) :
    ‖∑ u ∈ S, w (u%q) * e (g u)‖ ≤ √q*C+B := by
  obtain ⟨c,hc₀,hs,he⟩ := expansion hq w hw
  have hh : (∑ u ∈ S, w (u%q) * e (g u)) =
      ∑ j ∈ range q, c j * ∑ u ∈ S, e (g u - (j:ℝ)/q*u) := by
    simp_rw [he,sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [χ,←e_neg,sub_eq_add_neg,e_add]
    ring
  rw [hh]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g:=fun j =>
    ‖c j‖*(C + if j=0 then B else 0)) fun j hj => ?_).trans ?_)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h _ hj) (norm_nonneg _)
  simp only [mul_add,mul_ite,mul_zero,sum_add_distrib,←sum_mul,sum_ite_eq',
    mem_range,hq,ite_true]
  exact add_le_add (mul_le_mul_of_nonneg_right hs hc) (mul_le_of_le_one_left hb hc₀)

end Legendre.Reciprocal
