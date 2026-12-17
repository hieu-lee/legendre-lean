import Legendre.Parity.Short
import Legendre.Parity.Joint

/-!
Prime-only reciprocal transfer in ℓ¹ over complementary divisibility
conditions. The divisor may be any integer up to 2^r; no primality,
smoothness or coprimality hypotheses are imposed on it.
-/

open Finset
namespace Legendre.PrimeTransfer

variable {k t r a B L : ℕ} {X Y : ℝ} {w : ℕ → ℝ}

noncomputable def trace (X Y : ℝ) (q L B : ℕ) :=
  ∑ p ∈ Ioc L B with p.Prime, err X Y (q*p)

private theorem trace_unit (X Y : ℝ) (q B : ℕ) : |trace X Y q 0 B| ≤ (B:ℝ) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun p _ => err_unit X Y (q*p)).trans ?_)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast ((card_filter_le _ _).trans (by rw [Nat.card_Ioc, Nat.sub_zero]))

private theorem trace_split (X Y : ℝ) (q : ℕ) (h : L ≤ B) :
    trace X Y q 0 B = trace X Y q 0 L + trace X Y q L B := by
  simp only [trace,sum_filter]
  exact (sum_Ioc_consecutive _ (Nat.zero_le _) h).symm

private theorem small_sum (s : Scale k t X Y) (h : Plan k t a r)
    (hw : ∀ q ∈ Icc 1 (2^r), |w q| ≤ 1) {f : ℕ → ℝ}
    (hf : ∀ q, |f q| ≤ (2:ℝ)^(edge k a)+1) :
    |∑ q ∈ Icc 1 (2^r), w q * f q| ≤ (Y-X)/((t:ℝ)+1)^12 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun q hq =>
    le_trans ?_ (hf q)).trans ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hw q hq)
  rw [sum_const,Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul]
  have := s.length
  have hk := s.large
  have hr := h.cost
  have he := edge_le h
  calc
    _ ≤ (2:ℝ)^r*(2^(edge k a)+2^(edge k a)) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (one_le_pow₀ (by norm_num))) (by positivity)
    _ = (2:ℝ)^(r+(edge k a+1)) := by rw [pow_add,pow_succ]; ring
    _ ≤ (2:ℝ)^(970*k) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ _ := s.tiny.trans (div_le_div_of_nonneg_left this.le (by positivity)
      (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)) (by decide : 12 ≤ 20)))

private theorem mixed_prefix (s : Scale k t X Y) (h : Plan k t a r)
    (hB : B ≤ 2^a) (hw : ∀ q ∈ Icc 1 (2^r), |w q| ≤ 1) :
    |∑ q ∈ Icc 1 (2^r), w q * trace X Y q 0 B| ≤ 3*((Y-X)/((t:ℝ)+1)^12) := by
  let z := (2:ℕ)^(edge k a)
  have := s.length
  rcases le_or_gt z B with hz|hz
  · have hs := short_joint s h hB hw
    have hl := long_joint s h hB hw
    have h₀ := small_sum s h hw (f:=fun q => trace X Y q 0 z - err X Y q)
      (fun q => (abs_sub _ _).trans (add_le_add
        ((trace_unit X Y q z).trans_eq (by unfold z; push_cast; rfl)) (err_unit X Y q)))
    have hd : 2^(190*k) ≤ z := Nat.pow_le_pow_right (by decide)
      (by unfold edge; omega)
    refine le_trans (le_of_eq (congrArg abs ?_))
      ((abs_add_le _ _).trans ((add_le_add h₀ ((abs_add_le _ _).trans (add_le_add hs hl))).trans_eq
        (by ring)))
    rw [←sum_add_distrib,←sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    have he := crossing (one_le_pow₀ (by decide)) hd hz
      (hB.trans (edge_cover k a)) (fun v => err X Y (q*v))
    rw [mul_one] at he
    rw [trace_split X Y q hz,←mul_add,←mul_add,←he]
    unfold trace
    ring
  · refine (small_sum s h hw (f:=fun q => trace X Y q 0 B) ?_).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))
    intro q
    exact (trace_unit X Y q B).trans ((show (B:ℝ) ≤ 2^(edge k a) by exact_mod_cast hz.le).trans
      (le_add_of_nonneg_right zero_le_one))

/-- The sum of *absolute* prime-only discrepancies over the complementary
divisor variable. The level is tied to the prime cap by 7a + 6r + slack ≤ 8t. -/
theorem joint_band (s : Scale k t X Y) (h : Plan k t a r)
    (hL : L ≤ B) (hB : B ≤ 2^a) :
    (∑ q ∈ Icc 1 (2^r), |trace X Y q L B|) ≤ 6*((Y-X)/((t:ℝ)+1)^12) := by
  let v q : ℝ := if 0 ≤ trace X Y q L B then 1 else -1
  have hv : ∀ q ∈ Icc 1 (2^r), |v q| ≤ 1 := by
    intro q _
    unfold v
    split <;> norm_num
  have he (q : ℕ) :
      |trace X Y q L B| = v q * trace X Y q 0 B - v q * trace X Y q 0 L := by
    rw [trace_split X Y q hL]
    unfold v
    split
    · rename_i hq
      rw [abs_of_nonneg hq]
      ring
    · rename_i hq
      rw [abs_of_neg (not_le.mp hq)]
      ring
  simp_rw [he]
  rw [sum_sub_distrib]
  exact (le_abs_self _).trans ((abs_sub _ _).trans
    ((add_le_add (mixed_prefix s h hB hv) (mixed_prefix s h (hL.trans hB) hv)).trans_eq (by ring)))

end Legendre.PrimeTransfer
