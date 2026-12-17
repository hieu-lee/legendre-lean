import Legendre.Parity.Scale

/-!
For unsplit short divisors d, the cofactor b runs through an ordinary
interval. Set the frequency cutoff according to the scale of the extra
cofactor divisor q. The error then retains a full harmonic saving in q.
-/

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Legendre.PrimeTransfer
open Legendre.Reciprocal

variable {k t r a B d i j M : ℕ} {X Y Z : ℝ}

private def span (k t j : ℕ) := t-j-200*k

private theorem short_freq (s : Scale k t X Y) (hj : j ≤ 160*k)
    (hi : span k t j ≤ i) (hi' : i ≤ 1140*k) (hM : M ≤ 2^(i+1))
    (hd : 2^j ≤ d) (hd' : d ≤ 2^(j+190*k+1))
    (hl : X ≤ Z) (hu : Z ≤ Y)
    (h : ℕ) (hh : h ∈ Icc 1 (2^(i-span k t j))) :
    ‖∑ b ∈ Ioc (2^i) M, e (h * (Z / ((d:ℝ)*b)))‖ ≤ 33*(2:ℝ)^(span k t j) := by
  let U := (2:ℕ)^i
  let W := (2:ℝ)^(span k t j)
  let L : ℝ := h*Z/(U*d)
  have hk := s.large
  have ht := s.lo
  have ht' := s.hi
  have hU : 0 < U := by unfold U; positivity
  have hU' : (0:ℝ) < U := by exact_mod_cast hU
  have hW : 0 < W := by unfold W; positivity
  have hd0 : (2:ℝ)^j ≤ d := by exact_mod_cast hd
  have hd2 : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd0
  have hd1 : (d:ℝ) ≤ 2^(j+190*k+1) := by exact_mod_cast hd'
  unfold span at hi
  have hh0 : (1:ℝ) ≤ h := by exact_mod_cast (mem_Icc.mp hh).1
  have hh1 : (h:ℝ) ≤ 2^(i-span k t j) := by exact_mod_cast (mem_Icc.mp hh).2
  have hZ : (2:ℝ)^(2*t-1) ≤ Z := s.left.trans hl
  have hZ' := hu.trans s.right
  have hZ0 := (show 0 ≤ (2:ℝ)^(2*t-1) by positivity).trans hZ
  have he : (∑ b ∈ Ioc (2^i) M, e (h * (Z / ((d:ℝ)*b)))) =
      ∑ b ∈ Ioc U M, e (L * U / b) := by
    refine sum_congr rfl fun b hb => ?_
    have hb' : (0:ℝ) < b := by exact_mod_cast hU.trans (mem_Ioc.mp hb).1
    congr 1
    unfold L
    field_simp
  rw [he]
  refine frequency_band (W:=W) (L:=L) hU le_rfl (by rwa [← pow_succ']) hW ?_ ?_ ?_
  · unfold W U span
    push_cast
    rw [show (32:ℝ) = 2^5 by norm_num,← pow_add,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · unfold L
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (U:ℝ)*(U*2^(j+190*k+1)) := by gcongr
      _ ≤ W * 2^(2*t-1) := by
        unfold U W span
        push_cast
        rw [←pow_add,←pow_add,←pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ _ := mul_le_mul_of_nonneg_left (hZ.trans
        (le_mul_of_one_le_left hZ0 hh0)) hW.le
  · unfold L
    rw [div_le_iff₀ (by positivity)]
    calc
      h*Z ≤ (2:ℝ)^(i-span k t j)*2^(2*t+5) := mul_le_mul hh1 hZ' hZ0 (by positivity)
      _ ≤ W^2 * (U*2^j) := by
        unfold U W span
        push_cast
        rw [←pow_add,←pow_mul,←pow_add,←pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by unfold span at *; omega)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd0 hU'.le) (sq_nonneg _)

private theorem short_endpoint (s : Scale k t X Y) (hj : j ≤ 160*k)
    (hi : span k t j ≤ i) (hi' : i ≤ 1140*k) (hM : M ≤ 2^(i+1))
    (hd : 2^j ≤ d) (hd' : d ≤ 2^(j+190*k+1)) (hl : X ≤ Z) (hu : Z ≤ Y) :
    |∑ b ∈ Ioc (2^i) M, (Int.fract (Z / ((d:ℝ)*b)) - 1/2)| ≤
      1024*2^(span k t j)*((t:ℝ)+1) := by
  have hf := short_freq s hj hi hi' hM hd hd' hl hu
  have hs := saw_bound (H:=2^(i-span k t j)) (by positivity)
    (B:=33*(2:ℝ)^(span k t j)) (by positivity)
    (S:=Ioc (2^i) M) (w:=fun _ => 1) (x:=fun b => Z/((d:ℝ)*b)) (fun _ _ => by norm_num)
    (by simpa only [Complex.ofReal_one,one_mul] using hf)
    (by simpa only [abs_one,Complex.ofReal_one,one_mul] using hf)
  simp only [one_mul] at hs
  have hk := s.large
  have ht := s.lo
  have hc : ((Ioc (2^i) M).card:ℝ)/((2^(i-span k t j):ℕ):ℝ) ≤ 2^(span k t j) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast (show (Ioc (2^i) M).card ≤ 2^(span k t j)*2^(i-span k t j) by
      rw [Nat.card_Ioc,←pow_add]
      rw [pow_succ'] at hM
      rw [Nat.add_sub_of_le hi]
      omega)
  have hh : harmonic (2^(i-span k t j)) ≤ (t:ℝ)+1 :=
    (harmonic_dyadic _).trans (by exact_mod_cast (show i-span k t j+1 ≤ t+1 by unfold span; omega))
  refine hs.trans (le_trans (mul_le_mul_of_nonneg_left hh (by positivity)) ?_)
  exact mul_le_mul_of_nonneg_right (by linarith only [hc,show (0:ℝ) ≤ 2^(span k t j) by positivity]) (by positivity)

private noncomputable def allowance (k t j : ℕ) : ℝ := 2048*2^(span k t j)*((t:ℝ)+1)

private theorem allowance_low (k t j : ℕ) : (2:ℝ)^(span k t j) ≤ allowance k t j := by
  unfold allowance
  exact (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ 2048 by norm_num)).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _)))

private theorem short_box (s : Scale k t X Y) (hj : j ≤ 160*k)
    (hi : i ≤ 1140*k) (hM : M ≤ 2^(i+1))
    (hd : 2^j ≤ d) (hd' : d ≤ 2^(j+190*k+1)) :
    |∑ b ∈ Ioc (2^i) M, err X Y (d*b)| ≤ allowance k t j := by
  rcases le_or_gt (span k t j) i with hl|hl
  · have he (b : ℕ) : err X Y (d*b) =
        (Int.fract (Y/((d:ℝ)*b))-1/2) - (Int.fract (X/((d:ℝ)*b))-1/2) := by
      rw [err,Nat.cast_mul]
      ring
    simp_rw [he]
    rw [sum_sub_distrib]
    have hxy := sub_nonneg.mp s.length.le
    refine (abs_sub _ _).trans ((add_le_add (short_endpoint s hj hl hi hM hd hd' hxy le_rfl)
      (short_endpoint s hj hl hi hM hd hd' le_rfl hxy)).trans_eq ?_)
    unfold allowance
    ring
  · refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b _ => err_unit X Y (d*b)).trans
      (le_trans ?_ (allowance_low k t j)))
    rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one]
    exact_mod_cast (Nat.sub_le M (2^i)).trans
      (hM.trans (Nat.pow_le_pow_right (by decide) (by omega : i+1 ≤ span k t j)))

private theorem short_row (s : Scale k t X Y) (hj : j ≤ 160*k)
    (ha : a ≤ 1140*k) (hM : M ≤ 2^a)
    (hd : 2^j ≤ d) (hd' : d ≤ 2^(j+190*k+1)) :
    |∑ b ∈ Icc 1 M, err X Y (d*b)| ≤ ((a:ℝ)+1)*allowance k t j := by
  have he (m : ℕ) : Icc 1 m = Ioc 0 m := by
    ext b
    rw [mem_Icc,mem_Ioc]
    omega
  rw [he]
  have hw : 1 ≤ allowance k t j :=
    (one_le_pow₀ (by norm_num)).trans (allowance_low k t j)
  induction a generalizing M with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun b _ => err_unit X Y (d*b)).trans
      (le_trans ?_ hw))
    rw [sum_const,Nat.card_Ioc,nsmul_eq_mul,mul_one,Nat.sub_zero]
    exact_mod_cast (show M ≤ 1 from hM)
  | succ a ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    rcases le_or_gt M (2^a) with h|h
    · exact (ih (by omega) h).trans (le_add_of_nonneg_right (zero_le_one.trans hw))
    · rw [← sum_Ioc_consecutive _ (Nat.zero_le (2^a)) h.le]
      exact (abs_add_le _ _).trans (add_le_add (ih (by omega) le_rfl)
        (short_box s hj (by omega) hM hd hd'))

private theorem short_at (s : Scale k t X Y) (h : Plan k t a r) (hB : B ≤ 2^a)
    {q : ℕ} (hq : q ∈ Icc 1 (2^r)) :
    |∑ d ∈ trunk (2^(190*k)), (μ d : ℝ) *
      ∑ b ∈ Icc 1 (B/d), err X Y (q*(d*b))| ≤
      ((2:ℝ)^(190*k) * (2*(t+1)) * (2048*(t+1)) * 2^(t-200*k+1))*(1/q) := by
  let j := Nat.log 2 q
  obtain ⟨hl,hu⟩ := mem_Icc.mp hq
  have hj : j ≤ 160*k := by
    have := Nat.log_lt_of_lt_pow (by omega : q ≠ 0)
      (hu.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self r)))
    have := h.cost
    unfold j
    omega
  have hq' := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
  have hrow (d : ℕ) (hd : d ∈ trunk (2^(190*k))) :
      |(μ d : ℝ)*∑ b ∈ Icc 1 (B/d), err X Y (q*(d*b))| ≤
      2*((t:ℝ)+1)*allowance k t j := by
    obtain ⟨hd0,hd'⟩ := mem_Icc.mp (mem_filter.mp hd).1
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _)
      (by exact_mod_cast abs_moebius_le_one (n:=d))).trans ?_
    have he : (a:ℝ)+1 ≤ 2*((t:ℝ)+1) := by
      exact_mod_cast (show a+1 ≤ 2*(t+1) by have := h.high; have := s.lo; omega)
    have h₁ : 2^j ≤ q*d := (Nat.pow_log_le_self _ (by omega : q ≠ 0)).trans
      (Nat.le_mul_of_pos_right _ hd0)
    have h₂ : q*d ≤ 2^(j+190*k+1) := by
      refine (Nat.mul_le_mul hq' hd').trans_eq ?_
      rw [←pow_add]
      unfold j
      congr 1
      omega
    simp_rw [←mul_assoc q d]
    exact (short_row s hj h.high ((Nat.div_le_self _ _).trans hB) h₁ h₂).trans
      (mul_le_mul_of_nonneg_right he (by unfold allowance; positivity))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hrow).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have hc : ((trunk (2^(190*k))).card:ℝ) ≤ 2^(190*k) := by
    exact_mod_cast (show (trunk (2^(190*k))).card ≤ 2^(190*k) by
      exact (card_filter_le _ _).trans (by rw [Nat.card_Icc,Nat.add_sub_cancel]))
  refine (mul_le_mul_of_nonneg_right hc (by unfold allowance; positivity)).trans ?_
  have hq0 : (0:ℝ) < q := by exact_mod_cast hl
  have hqW : (2:ℝ)^(span k t j) ≤ 2^(t-200*k+1)*(1/q) := by
    rw [←mul_div_assoc,mul_one,le_div_iff₀ hq0]
    exact_mod_cast (show 2^(span k t j)*q ≤ 2^(t-200*k+1) by
      refine (Nat.mul_le_mul_left _ hq').trans_eq ?_
      rw [←pow_add]
      congr 1
      have := s.lo
      unfold span j at *
      omega)
  unfold allowance
  calc
    _ ≤ (2:ℝ)^(190*k)*(2*(t+1)*(2048*(2^(t-200*k+1)*(1/q))*(t+1))) := by gcongr
    _ = _ := by ring

/-- Uniform short side with an unrestricted cofactor-divisor mask.
Summation over q loses a harmonic factor, not the divisor level. -/
theorem short_joint (s : Scale k t X Y) (h : Plan k t a r) (hB : B ≤ 2^a)
    {w : ℕ → ℝ} (hw : ∀ q ∈ Icc 1 (2^r), |w q| ≤ 1) :
    |∑ q ∈ Icc 1 (2^r), w q *
      ∑ d ∈ trunk (2^(190*k)), (μ d : ℝ) * ∑ b ∈ Icc 1 (B/d), err X Y (q*(d*b))| ≤
      (Y-X)/((t:ℝ)+1)^12 := by
  have ht := s.lo
  have hk := s.large
  have hr := h.cost
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q hq =>
    le_trans ?_ (short_at s h hB hq)).trans ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw q hq)
  rw [←mul_sum]
  have hh : harmonic (2^r) ≤ (t:ℝ)+1 :=
    (harmonic_dyadic r).trans (by exact_mod_cast (show r+1 ≤ t+1 by omega))
  refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (4096*((t:ℝ)+1)^15)*((2:ℝ)^(190*k)*2^(t-200*k+1)) := by ring
    _ ≤ (2:ℝ)^((k-k/10)/3-1)*(2^(190*k)*2^(t-200*k+1)) := by
      refine mul_le_mul_of_nonneg_right (le_trans ?_ s.reserve) (by positivity)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀
        (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by decide : 15 ≤ 20)) (by norm_num)
    _ ≤ (2:ℝ)^(t-k/10) := by
      rw [←pow_add,←pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := s.width

end Legendre.PrimeTransfer
