import Legendre.FourBudget

/-!
# Four nested upper bounds for the same cofactor family

Charge only the increment in the sieve error at each inner cutoff.
Summing in prime order then costs four positive shell budgets.
-/
namespace Legendre.Four
open Finset Rough Repeated WeightedLabels WeightedShell

private def extra (i p : ℕ) (u : ℚ) : ℚ := if 2^i < p then u else 0

private theorem extra_sum {k i : ℕ} (hi : k ≤ i) (b : ℕ) (u : ℚ) :
    ∑ p ∈ shell k b, extra i p u * (fee b p / (p:ℚ)) = u * budget (shell i b) b := by
  have he : shell i b = (shell k b).filter (2^i < ·) := by
    ext p
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hi
    simp only [shell,mem_filter,mem_Ioc]
    exact ⟨fun hp => ⟨⟨⟨h.trans_lt hp.1.1,hp.1.2⟩,hp.2⟩,hp.1.1⟩,
      fun hp => ⟨⟨hp.2,hp.1.1.2⟩,hp.1.2⟩⟩
  rw [budget,he,mul_sum,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold extra
  split_ifs <;> simp

private def blend (x y z w : ℚ) := 1012/1000*x + 63/1000*y + 375/1000*z + 23/10*w

private theorem combine {n k b a c d : ℕ} (ha : k ≤ a) (hc : a ≤ c) (hd : c ≤ d)
    (h0 : upperOK n k a (1012/1000)) (h1 : upperOK n k c (1075/1000))
    (h2 : upperOK n k d (145/100)) (h3 : upperOK n k b (375/100)) :
    feeOK n k b (blend (budget (shell k b) b) (budget (shell a b) b)
      (budget (shell c b) b) (budget (shell d b) b)) := by
  let rate (p : ℕ) := 1012/1000 + extra a p (63/1000) + extra c p (375/1000) +
    extra d p (23/10)
  have he : blend (budget (shell k b) b) (budget (shell a b) b)
      (budget (shell c b) b) (budget (shell d b) b) =
      ∑ p ∈ shell k b, rate p * ((fee b p:ℚ) / p) := by
    simp only [rate,add_mul,sum_add_distrib,extra_sum ha,extra_sum (ha.trans hc),
      extra_sum ((ha.trans hc).trans hd),← mul_sum]
    rfl
  unfold feeOK
  rw [incidence,he,Nat.cast_sum,sum_mul]
  refine sum_le_sum fun p hp => ?_
  have hsub {i : ℕ} (hi : p ≤ 2^i) : p ∈ shell k i :=
    mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp (mem_filter.mp hp).1).1,hi⟩,
      (mem_filter.mp hp).2⟩
  have hp0 : (((clean n (2^k)).filter (p ∣ ·)).card:ℚ) ≤ rate p * main n k / p := by
    have h1' := Nat.pow_le_pow_right (by decide : 0 < 2) hc
    have h2' := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    by_cases h : 2^d < p
    · have hrate : rate p = 375/100 := by
        simp only [rate,extra,if_pos h,if_pos (h2'.trans_lt h),
          if_pos ((h1'.trans h2').trans_lt h)]
        norm_num
      rw [hrate]
      exact h3 p hp
    by_cases hh : 2^c < p
    · have hrate : rate p = 145/100 := by
        simp only [rate,extra,if_neg h,if_pos hh,if_pos (h1'.trans_lt hh)]
        norm_num
      rw [hrate]
      exact h2 p (hsub (not_lt.mp h))
    by_cases hhh : 2^a < p
    · have hrate : rate p = 1075/1000 := by
        simp only [rate,extra,if_neg h,if_neg hh,if_pos hhh]
        norm_num
      rw [hrate]
      exact h1 p (hsub (not_lt.mp hh))
    · have hrate : rate p = 1012/1000 := by
        simp only [rate,extra,if_neg h,if_neg hh,if_neg hhh,add_zero]
      rw [hrate]
      exact h0 p (hsub (not_lt.mp hhh))
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right hp0 (Nat.cast_nonneg _)).trans_eq ?_
  ring

private def quotes : ℕ → ℚ × ℚ × ℚ × ℚ
  | 8 => (20795/10000, 13863/10000, 6932/10000, 2877/10000)
  | 9 => (21973/10000, 10987/10000, 5878/10000, 2514/10000)
  | 10 => (23026/10000, 9163/10000, 5109/10000, 2232/10000)
  | 11 => (23980/10000, 7885/10000, 4520/10000, 2007/10000)
  | 12 => (24850/10000, 6932/10000, 4055/10000, 1824/10000)
  | 13 => (25650/10000, 6191/10000, 3678/10000, 1671/10000)
  | 14 => (26391/10000, 5597/10000, 3365/10000, 1542/10000)
  | _ => (0,0,0,0)

private abbrev valid (u : ℕ) : Prop :=
  quoteOK ((u:ℚ)/1) (quotes u).1 ∧
  quoteOK ((u:ℚ)/((u-6:ℕ):ℚ)) (quotes u).2.1 ∧
  quoteOK ((u:ℚ)/((u-4:ℕ):ℚ)) (quotes u).2.2.1 ∧
  quoteOK ((u:ℚ)/((u-2:ℕ):ℚ)) (quotes u).2.2.2

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private theorem quotes_valid : ∀ u : Fin 15, 8 ≤ u.val → valid u.val := by
  decide +kernel

/-- Total logarithmic charge per unit of reference sifted mass. -/
def price (u k : ℕ) := blend (bill u 1 k (quotes u).1)
  (bill u (u-6) k (quotes u).2.1) (bill u (u-4) k (quotes u).2.2.1)
  (bill u (u-2) k (quotes u).2.2.2)

private theorem paid {n k u : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hu : 8 ≤ u) (hu' : u ≤ 14)
    (h : feeOK n k (u*k) (blend (budget (shell k (u*k)) (u*k))
      (budget (shell ((u-6)*k) (u*k)) (u*k))
      (budget (shell ((u-4)*k) (u*k)) (u*k))
      (budget (shell ((u-2)*k) (u*k)) (u*k)))) :
    feeOK n k (u*k) (price u k) := by
  have hv : valid u := quotes_valid ⟨u,by omega⟩ hu
  obtain ⟨hq0,hq1,hq2,hq3⟩ := hv
  have h0 := aligned_bill hk (by decide : 0 < 1) (by omega : 1 ≤ u) (Q := (quotes u).1) (by simpa using hq0)
  rw [one_mul] at h0
  have h1 := aligned_bill hk (by omega : 0 < u-6) (by omega) hq1
  have h2 := aligned_bill hk (by omega : 0 < u-4) (by omega) hq2
  have h3 := aligned_bill hk (by omega : 0 < u-2) (by omega) hq3
  exact h.trans (mul_le_mul_of_nonneg_right
    (by unfold price blend; linarith only [h0,h1,h2,h3]) (main_pos hn k).le)

theorem ladder {n k u t : ℕ} (hn : 2^t ≤ n) (hk : 5 ≤ k)
    (hu : 8 ≤ u) (hu' : u ≤ 14) (hw : Sharp.budget k + u*k ≤ t+1) :
    (1-1/256)*main n k ≤ (pool n k).card ∧ feeOK n k (u*k) (price u k) := by
  have hs (i : ℕ) (hi : i ≤ 8) : Sharp.budget k + k*i + (u-i)*k ≤ t+1 := by
    rw [add_assoc,mul_comm k i,← add_mul,Nat.add_sub_of_le (hi.trans hu)]
    exact hw
  have hp := geometric hk (t := 8) le_rfl (η := 1/256) (by decide +kernel)
  have he0 := geometric hk (t := 6) le_rfl (η := 1012/1000-1) (by decide +kernel)
  have he1 := geometric hk (t := 4) le_rfl (η := 1075/1000-1) (by decide +kernel)
  have he2 := geometric hk (t := 2) le_rfl (η := 145/100-1) (by decide +kernel)
  have he3 := geometric hk (t := 0) le_rfl (η := 375/100-1) (by decide +kernel)
  have h0 := children hn (hs 6 (by decide)) he0
  have h1 := children hn (hs 4 (by decide)) he1
  have h2 := children hn (hs 2 (by decide)) he2
  have h3 := children hn (hs 0 (by decide)) he3
  have ha : k ≤ (u-6)*k := by simpa using Nat.mul_le_mul_right k (by omega : 1 ≤ u-6)
  have hc : (u-6)*k ≤ (u-4)*k := Nat.mul_le_mul_right k (by omega)
  have hd : (u-4)*k ≤ (u-2)*k := Nat.mul_le_mul_right k (by omega)
  have hn0 := lt_of_lt_of_le (by positivity : 0 < 2^t) hn
  exact ⟨parent hn ((Nat.le_add_right _ _).trans (hs 8 (by decide))) hp,
    paid hn0 (by omega) hu hu' (combine ha hc hd h0 h1 h2 h3)⟩

/-- The selected proportional ratio has enough margin in both the
coefficient and the additive term, uniformly in the initial cutoff. -/
theorem price_thirteen (k : ℕ) :
    price 13 k < (98/100:ℚ)*(23*k+40) := by
  norm_num [price,bill,quotes,blend]
  linarith only [Nat.cast_nonneg (α := ℚ) k]

end Legendre.Four
