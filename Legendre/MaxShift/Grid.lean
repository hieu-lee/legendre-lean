import Legendre.MaxShift.Dyad
import Legendre.Dyadic
open Finset
namespace Legendre.SquareShift
open Legendre.Reciprocal
noncomputable section

set_option exponentiation.threshold 40110 in
private lemma reserve {k t : ℕ} (hk : 1000000000 ≤ k) (ht : t ≤ 11000*k) :
  2049*(t+1)^4*((t+1)^2*t^40005) ≤ 2^(k/3-1) := by
  have grow (q : ℕ) (hq : 40 ≤ q) : 2000000000*(q+1) ≤ 2^q := by
    induction q,hq using Nat.le_induction with
    | base => norm_num
    | succ q _ ih => rw [pow_succ]; omega
  let q := (k/3-13)/40011
  have he : t+1 ≤ 2^q := le_trans (by dsimp [q]; omega : t+1 ≤ 2000000000*(q+1)) (grow q (by dsimp [q]; omega))
  calc
    _ ≤ 2049*(t+1)^4*((t+1)^2*(t+1)^40005) := by gcongr; omega
    _ = 2049*(t+1)^40011 := by rw [←pow_add,mul_assoc,←pow_add]
    _ ≤ 2^12*(2^q)^40011 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left he _)
    _ ≤ _ := by rw [←pow_mul,←pow_add]; exact Nat.pow_le_pow_right (by decide) (by dsimp [q]; omega)

def delta (X Y : ℝ) (a b : ℕ→ℝ) (u v : ℕ) :=
  a u*b v*(Int.fract (Y/((u:ℝ)*v))-Int.fract (X/((u:ℝ)*v)))

private lemma one_delta {X Y : ℝ} {a b : ℕ→ℝ} {u v : ℕ} (ha : |a u| ≤ 1) (hb : |b v| ≤ 1) : |delta X Y a b u v| ≤ 1 := by
  have hh (t s : ℝ) : |Int.fract t-Int.fract s| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [Int.fract_nonneg t,Int.fract_nonneg s,Int.fract_lt_one t,Int.fract_lt_one s]
  unfold delta; rw [abs_mul,abs_mul]; exact ((mul_le_of_le_one_left (abs_nonneg _) (((mul_le_of_le_one_left (abs_nonneg _) ha).trans hb))).trans (hh _ _))

private lemma boxes (f : ℕ→ℝ) (n : ℕ) :
    ∑ p ∈ Ioc 1 (2^n), f p = ∑ i ∈ range n, ∑ p ∈ Ioc (2^i) (2*2^i), f p := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,←ih,pow_succ',sum_Ioc_consecutive f (one_le_pow₀ (by decide)) (by omega)]

/-- Summing all critical and classical rectangles gives square-window
signed discrepancy to full product support 2^(9997k) times 2^(2620k),
including both unit labels. The admissibility branch is proved internally. -/
theorem extended_signed {k t u v : ℕ} {X Y : ℝ} (a b : ℕ→ℝ) (hk : 1000000000 ≤ k)
    (ht₀ : 10000*k ≤ t) (ht₁ : t ≤ 11000*k) (hX : ((2:ℝ)^t)^2 ≤ X) (hY : Y ≤ 32*((2:ℝ)^t)^2)
    (hwidth : (2:ℝ)^t ≤ (Y-X)*(2:ℝ)^k) (hu : u ≤ 9997*k) (hv : v ≤ 2620*k)
    (ha : ∀u, |a u| ≤ 1) (hb : ∀v, |b v| ≤ 1) :
    (t:ℝ)^40005 * |∑ p ∈ Icc 1 (2^u), ∑ d ∈ Icc 1 (2^v), delta X Y a b p d| ≤ Y-X := by
  let R := (t+1)^2*t^40005
  have ht : 0 < t := by omega
  have hR : 0 < R := by dsimp [R]; positivity
  have hr : 0 < (R:ℝ) := by exact_mod_cast hR
  have hres := reserve hk ht₁
  change 2049*(t+1)^4*R ≤ 2^(k/3-1) at hres
  have hres' : 3*R ≤ 2^(k/3) := by
    have hl := one_le_pow₀ (n:=4) (by omega : 1 ≤ t+1)
    exact le_trans (by nlinarith only [Nat.mul_le_mul_right R hl,Nat.zero_le R] : 3*R ≤ 2049*(t+1)^4*R)
      (hres.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  have hresR : 3*(R:ℝ) ≤ (2:ℝ)^(k/3) := by exact_mod_cast hres'
  have hRsmall : R ≤ 2^(k/3) := by omega
  have hw : (2:ℝ)^(t-k) ≤ Y-X := by
    apply le_of_mul_le_mul_right ?_ (show 0<(2:ℝ)^k by positivity)
    rw [←pow_add,Nat.sub_add_cancel (by omega : k ≤ t)]; exact hwidth
  have width0 := (show 0 < (2:ℝ)^(t-k) by positivity).trans_le hw
  let E := (Y-X)/R
  have hE : 0 ≤ E := div_nonneg width0.le hr.le
  have hX' : (2:ℝ)^(2*t-1) ≤ X*(1:ℕ) := by
    simp only [Nat.cast_one,mul_one]; refine le_trans (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) ?_
    rw [Nat.mul_comm 2 t,pow_mul]; exact hX
  have hY' : Y*(1:ℕ) ≤ (2:ℝ)^(2*t+5) := by
    simp only [Nat.cast_one,mul_one]; refine hY.trans_eq ?_; rw [pow_add,Nat.mul_comm 2 t,pow_mul]; ring
  have hbnd (i : ℕ) (hi : i < u) (j : ℕ) (hj : j < v) :
      |∑ p ∈ Ioc (2^i) (2*2^i), ∑ d ∈ Ioc (2^j) (2*2^j), delta X Y a b p d| ≤ E := by
    by_cases h : admissible t (k+k) (i+1) (j+1)
    · have hq := dyadic_scaled (fun _ => 0) (by omega : 800 ≤ k) hres (by decide : 0<1) (one_le_pow₀ (by decide)) hX' hY' hw h
        (P:=Ioc (2^i) (2*2^i)) (D:=Ioc (2^j) (2*2^j)) (fun p hp =>
          ⟨(one_le_pow₀ (n:=i) (by decide : 1 ≤ (2:ℕ))).trans_lt (mem_Ioc.mp hp).1, (pow_succ' (2:ℕ) i ▸ (mem_Ioc.mp hp).2)⟩)
        (fun d hd => mem_Icc.mpr ⟨Nat.zero_lt_of_lt (mem_Ioc.mp hd).1, (pow_succ' (2:ℕ) j ▸ (mem_Ioc.mp hd).2)⟩)
        (fun p _ => ha p) hb
      simp only [add_zero] at hq
      exact (le_div_iff₀ hr).mpr (by rw [mul_comm]; exact hq)
    · have H : ¬(3*(i+1)+4*(j+1)+6*(k+k)+2 ≤ 4*t ∧ (i+1)+(k+k) ≤ t+1) := fun he => h (Or.inl he)
      have hi' : 9800*k ≤ i := by omega
      have hj' : 2490*k ≤ j := by omega
      have ht' : t ≤ 10130*k := by omega
      have hn := dyadic_critical a b hk ht₀ ht' hX hY hwidth hi' (by omega : i ≤ 9997*k) hj' (by omega : j ≤ 2620*k) (fun u _ => ha u) (fun v _ => hb v)
      apply hn.trans; apply (div_le_div_iff₀ (by positivity) hr).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hresR width0.le]
  have hmid : |∑ p ∈ Ioc 1 (2^u), ∑ d ∈ Ioc 1 (2^v),delta X Y a b p d| ≤ (u:ℝ)*v*E := by
    rw [boxes]
    have he : (u:ℝ)*v*E = ∑ _i ∈ range u, ∑ _j ∈ range v,E := by simp [mul_assoc]
    rw [he]; refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i hi => ?_))
    simp_rw [boxes (delta X Y a b _) v]
    rw [sum_comm]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j hj => hbnd i (mem_range.mp hi) j (mem_range.mp hj)))
  have hunit (m : ℕ) (hm : m ≤ 9997*k) : (2:ℝ)^m ≤ E := by
    apply (le_div_iff₀ hr).mpr
    have hrq : (R:ℝ) ≤ (2:ℝ)^(k/3) := by exact_mod_cast hRsmall
    calc
      _ ≤ (2:ℝ)^m*2^(k/3) := mul_le_mul_of_nonneg_left hrq (by positivity)
      _ ≤ _ := by rw [←pow_add]; exact (pow_le_pow_right₀ (by norm_num) (by omega : m+k/3 ≤ t-k)).trans hw
  have hi (m : ℕ) : Icc 1 ((2:ℕ)^m) = insert 1 (Ioc 1 (2^m)) := by ext x; simp only [mem_insert,mem_Icc,mem_Ioc]; have := one_le_pow₀ (n:=m) (by decide : 1 ≤ (2:ℕ)); omega
  have hone (m : ℕ) (f : ℕ→ℝ) (hf : ∀n, |f n| ≤ 1) : |∑d∈Ioc 1 (2^m), f d| ≤ (2:ℝ)^m := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => 1) fun d _ => hf d).trans ?_)
    simp only [sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one]; exact_mod_cast Nat.sub_le (2^m) 1
  have hone' : |∑d∈Icc 1 (2^v), delta X Y a b 1 d| ≤ E := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g:=fun _ => (1:ℝ)) fun d _ => one_delta (ha 1) (hb d)).trans ?_)
    simp only [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat]
    exact hunit v (by omega)
  have hsum : |∑ p ∈ Icc 1 (2^u), ∑ d ∈ Icc 1 (2^v),delta X Y a b p d| ≤ ((u:ℝ)*v+2)*E := by
    rw [hi u,sum_insert (by simp : 1 ∉ Ioc 1 (2^u:ℕ))]
    refine (abs_add_le _ _).trans ((add_le_add_left hone' _).trans ?_)
    simp_rw [hi v,sum_insert (by simp : 1 ∉ Ioc 1 (2^v:ℕ))]; rw [sum_add_distrib]
    refine (add_le_add_right ((abs_add_le _ _).trans (add_le_add ((hone u _ (fun n => one_delta (ha n) (hb 1))).trans (hunit u hu)) hmid)) E).trans_eq ?_
    ring
  have hut : (u:ℝ) ≤ t := by exact_mod_cast (by omega : u ≤ t)
  have hvt : (v:ℝ) ≤ t := by exact_mod_cast (by omega : v ≤ t)
  have hc : (u:ℝ)*v+2 ≤ ((t:ℝ)+1)^2 := by nlinarith only [mul_le_mul hut hvt (Nat.cast_nonneg _) (Nat.cast_nonneg _),show (1:ℝ) ≤ t by exact_mod_cast ht]
  calc
    _ ≤ (t:ℝ)^40005*(((t:ℝ)+1)^2*E) := mul_le_mul_of_nonneg_left (hsum.trans (mul_le_mul_of_nonneg_right hc hE)) (by positivity)
    _ = _ := by dsimp [E]; rw [show (R:ℝ)=((t:ℝ)+1)^2*t^40005 by dsimp [R]; push_cast; rfl]; field_simp

end
end Legendre.SquareShift
