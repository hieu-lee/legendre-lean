import Legendre.MaxShift.Gram
open Finset Real
namespace Legendre.SquareShift
open Legendre.Reciprocal Legendre.Fejer
noncomputable section

private lemma triangle_prefix (f : ℕ → ℝ) (q : ℕ) :
  (∑ K ∈ range q, ∑ h ∈ Icc 1 K, f h) = ∑ h ∈ Icc 1 q, ((q:ℝ)-h)*f h := by
  induction q with
  | zero => simp
  | succ q ih =>
    have he : Icc 1 (q+1) = insert (q+1) (Icc 1 q) := by ext h; simp only [mem_Icc,mem_insert]; omega
    have hn : q+1 ∉ Icc 1 q := by simp
    rw [sum_range_succ,ih,he,sum_insert hn]
    simp only [Nat.cast_add_one,sub_self,zero_mul,zero_add,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

private lemma tapered_price {f : ℕ → ℝ} {M : ℝ} {q : ℕ} (hq : 0 < q)
    (hc : ∀ h < q, |∑ j ∈ Icc 1 h, f j| ≤ M) :
    |∑ h ∈ Ico 1 q, taper q h*f h| ≤ M := by
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have he : Icc 1 q = insert q (Ico 1 q) := by ext h; simp only [mem_Icc,mem_Ico,mem_insert]; omega
  have hn : q ∉ Ico 1 q := by simp
  have hid : (q:ℝ)*(∑ h ∈ Ico 1 q, taper q h*f h) = ∑ K ∈ range q, ∑ h ∈ Icc 1 K, f h := by
    rw [triangle_prefix,he,sum_insert hn,sub_self,zero_mul,zero_add,mul_sum]
    refine sum_congr rfl fun h _ => ?_
    unfold taper; field_simp
  apply le_of_mul_le_mul_left ?_ hqr
  rw [←abs_of_pos hqr,←abs_mul,abs_of_pos hqr,hid]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => M) (fun K hK => hc K (mem_range.mp hK))).trans_eq ?_)
  simp

/-- The order-q Fejér oscillation is bounded by the maximum *signed*
frequency prefix rather than the sum of absolute individual frequencies. -/
theorem kernel_from_prefix {ι : Type*} (S : Finset ι) (x w : ι → ℝ) {M : ℝ} {q : ℕ} (hq : 0 < q)
    (hc : ∀ h < q, ‖∑ i ∈ S, (w i:ℂ)*∑ j ∈ Icc 1 h,e (j*x i)‖ ≤ M) :
    |∑ i ∈ S, w i*(kernel q (x i)-1)| ≤ 2*M := by
  let C (h : ℕ) := ∑ i ∈ S,w i*Real.cos (2*π*h*x i)
  have hp (h : ℕ) (hh : h<q) : |∑ j ∈ Icc 1 h,C j| ≤ M := by
    let Z := ∑ i ∈ S,(w i:ℂ)*∑ j ∈ Icc 1 h,e (j*x i)
    have he : (∑ j ∈ Icc 1 h,C j) = Z.re := by
      dsimp [C,Z]; rw [sum_comm]
      simp only [mul_sum,Complex.re_sum,e,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
        Complex.exp_ofReal_mul_I_re,←mul_assoc]
    rw [he]; exact (Complex.abs_re_le_norm _).trans (hc h hh)
  have he : (∑ i ∈ S,w i*(kernel q (x i)-1))=2*∑ h ∈ Ico 1 q,taper q h*C h := by
    simp only [kernel,add_sub_cancel_left,mul_sum,C]
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul_of_nonneg_left (tapered_price hq hp) (by norm_num)

/-- The approximation residual likewise uses a single uniform signed
prefix bound, even for signed factor weights. -/
theorem residual_from_prefix {ι : Type*} (S : Finset ι) (x w : ι → ℝ) {M : ℝ} {F : ℕ}
    (hF : 0 < F) (hw : ∀ i∈S, |w i| ≤ 1)
    (hp : ∀ h < F, ‖∑ i ∈ S, (↑|w i|:ℂ)*∑ j ∈ Icc 1 h,e (j*x i)‖ ≤ M) :
    |∑ i ∈ S, w i*(Int.fract (x i)-1/2+wave F (x i))| ≤ 4/F*(S.card+2*M)*harmonic F := by
  have hav : (∑ i ∈ S, |w i| *average F (x i)) ≤ (S.card+2*M)*harmonic F := by
    have he : (∑ i ∈ S, |w i| *average F (x i)) = ∑ q ∈ Icc 1 F, (∑ i ∈ S, |w i| *kernel q (x i))/q := by
      simp only [average,div_eq_mul_inv,mul_sum,sum_mul,mul_assoc]; rw [sum_comm]
    have hcard : (∑ i ∈ S, |w i|) ≤ (S.card:ℝ) := by simpa only [nsmul_eq_mul,mul_one] using sum_le_card_nsmul S (fun i => |w i|) 1 hw
    rw [he,harmonic,mul_sum]; refine sum_le_sum fun q hq => ?_
    have hh := kernel_from_prefix S x (fun i => |w i|) (mem_Icc.mp hq).1 (fun h hh => hp h (hh.trans_le (mem_Icc.mp hq).2))
    simp only [mul_sub,mul_one,sum_sub_distrib] at hh
    rw [←mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hh).2,hcard]) (by positivity)
  rw [mul_assoc (4/(F:ℝ))]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left hav (by positivity)))
  rw [mul_sum]; refine sum_le_sum fun i _ => ?_
  rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (approximation hF _) (abs_nonneg _)).trans_eq (by ring)

end
end Legendre.SquareShift
