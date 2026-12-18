import Legendre.TripleChild

/-! # Summation by parts over the cofactor widths

At a given width, the upper envelope of the charges increases by
a nonnegative amount. Charge this increment to all remaining prime
shells together, using the cumulative logarithmic mass bound.
-/
namespace Legendre.Triple.Block
open Finset Rough Repeated WeightedShell WeightedLabels Profile

private def rate (k b u p : ℕ) : ℚ :=
  (tally k b (min u (fee b p))).1 * (Nat.log 2 p / (p:ℚ))

private theorem step (k b u : ℕ) :
    (tally k b (u+1)).1 = max (tally k b u).1 (quote k b (u+1)) ∧
    (tally k b (u+1)).2 = (tally k b u).2 + (tally k b (u+1)).1 := by
  rw [tally]
  cases tally k b u
  exact ⟨rfl,rfl⟩

private theorem telescoping (k b u : ℕ) (hu : u ≤ b-k) :
    (∑ p ∈ shell k b, rate k b u p) ≤ (tally k b u).2 +
      ((b:ℚ)-k-u+7/5)*(tally k b u).1 := by
  induction u with
  | zero => simp [rate,tally]
  | succ u ih =>
    let d : ℚ := ((tally k b (u+1)).1:ℚ) - (tally k b u).1
    have hd : 0 ≤ d := sub_nonneg.mpr (by rw [(step k b u).1]; exact_mod_cast le_max_left _ _)
    have hsplit : (∑ p ∈ shell k b, rate k b (u+1) p) =
        (∑ p ∈ shell k b, rate k b u p) +
          d*(∑ p ∈ (shell k b).filter (u+1 ≤ fee b ·), Nat.log 2 p / (p:ℚ)) := by
      rw [mul_sum,sum_filter,← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      unfold rate
      by_cases hp : u+1 ≤ fee b p
      · rw [ite_eq_left hp, min_eq_left hp, min_eq_left (by omega : u ≤ fee b p)]
        unfold d
        ring
      rw [ite_eq_right hp, min_eq_right (by omega : fee b p ≤ u+1),
        min_eq_right (by omega : fee b p ≤ u),add_zero]
    have hm : (∑ p ∈ (shell k b).filter (u+1 ≤ fee b ·), Nat.log 2 p / (p:ℚ)) ≤
        ((b-u:ℕ):ℚ)-k+7/5 := by
      refine FactorShell.log_mass (by omega) ?_
      intro p hp
      obtain ⟨hs,hf⟩ := mem_filter.mp hp
      obtain ⟨hp0,hp1⟩ := mem_filter.mp hs
      refine ⟨hp1,(mem_Ioc.mp hp0).1,?_⟩
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le.trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold fee at hf; omega))
    rw [Nat.cast_sub (by omega : u ≤ b)] at hm
    rw [hsplit]
    refine (add_le_add (ih (by omega)) (mul_le_mul_of_nonneg_left hm hd)).trans_eq ?_
    rw [(step k b u).2,Nat.cast_add,Nat.cast_add_one]
    unfold d
    ring

private theorem pay {n k b p : ℕ} (h : sane k b) (hn : 2^b ≤ n)
    (hp : p ∈ shell k b) :
    (((clean n (2^k)).filter (p ∣ ·)).card:ℚ)*(1000*(fee b p:ℚ)) ≤
      rate k b (b-k) p * main n k := by
  have hn0 := lt_of_lt_of_le (by positivity : 0 < 2^b) hn
  have hm := main_pos hn0 k
  have hj : k ≤ Nat.log 2 p :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  unfold rate
  rw [min_eq_right (by unfold fee; omega : fee b p ≤ b-k)]
  by_cases hv : 0 < fee b p
  case neg =>
    rw [show fee b p = 0 by omega,Nat.cast_zero,mul_zero,mul_zero]
    positivity
  have hg : quote k b (fee b p) ≤ (tally k b (fee b p)).1 := by
    obtain ⟨v,hv'⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
    rw [hv',(step k b v).1]
    exact le_max_right _ _
  refine (child h hn hp).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) hm.le

theorem bill {n k b : ℕ} (h : sane k b) (hn : 2^b ≤ n) :
    feeOK n k b ((total k b:ℚ)/5000) := by
  have hn0 := lt_of_lt_of_le (by positivity : 0 < 2^b) hn
  have hm := main_pos hn0 k
  have hkb : k ≤ b := by unfold sane at h; omega
  have hq := telescoping k b (b-k) le_rfl
  rw [Nat.cast_sub hkb] at hq
  have hq' : (∑ p ∈ shell k b, rate k b (b-k) p) ≤ (total k b:ℚ)/5 := by
    refine hq.trans_eq ?_
    unfold total
    push_cast
    ring
  have he := sum_le_sum (s := shell k b) (fun p hp => pay h hn hp)
  unfold feeOK
  rw [incidence,Nat.cast_sum]
  have hs : (∑ p ∈ shell k b,
      (((clean n (2^k)).filter (p ∣ ·)).card:ℚ)*(1000*(fee b p:ℚ))) =
      1000*(∑ p ∈ shell k b, (((clean n (2^k)).filter (p ∣ ·)).card * fee b p : ℕ) : ℚ) := by
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    push_cast
    ring
  rw [hs,← sum_mul] at he
  linarith only [he.trans (mul_le_mul_of_nonneg_right hq' hm.le)]

end Legendre.Triple.Block
