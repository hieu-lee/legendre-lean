import Legendre.SignedSieve
import Legendre.TripleSieve

/-!
# A two-piece majorant for the logarithmic charge

When a prime divisor consumes j+1 binary digits, the remaining width
is exactly the integer Richert fee. Below 28/5 scales the hyperbolic
factor cancels that fee; above that threshold a secant majorizes its cost.
-/
namespace Legendre.Triple
open Finset Rough Repeated WeightedShell WeightedLabels Profile

private theorem secant {s : ℚ} (h : 28/5 ≤ s) (h' : s ≤ 143/20) :
    (1+256/(s/(7/5))^5)*s ≤ 7 + 9/20*(s-28/5) := by
  have hs : 0 < s := by linarith
  have h0 : 0 ≤ -(11/20)*s^4+7/5*s^3+196/25*s^2+5488/125*s+153664/625 := by
    have hu : 0 ≤ 143/20-s := sub_nonneg.mpr h'
    linarith only [hu,mul_nonneg hu hs.le,mul_nonneg hu (pow_nonneg hs.le 2),
      mul_nonneg hu (pow_nonneg hs.le 3)]
  have h1 := mul_nonneg (sub_nonneg.mpr h) h0
  field_simp
  linarith only [h1]

private theorem cap {v l w : ℚ} (hl : 0 < l) (hv : 0 < v) (hu : v ≤ 143/20*l)
    (hw : v-28/5*l ≤ w) (hw0 : 0 ≤ w) :
    (1+upper (v/(7/5*l)))*v ≤ 7*l + 9/20*w := by
  rw [upper]
  split_ifs with h
  · have he : (1+(5/(v/(7/5*l))-1))*v = 7*l := by field_simp; ring
    rw [he]
    linarith
  have h6 : 28/5 ≤ v/l := (le_div_iff₀ hl).mpr
    (by linarith only [(lt_div_iff₀ (by positivity : 0 < 7/5*l)).mp (not_le.mp h)])
  have h9 : v/l ≤ 143/20 := (div_le_iff₀ hl).mpr hu
  have hs := mul_le_mul_of_nonneg_right (secant h6 h9) hl.le
  rw [mul_assoc,div_mul_cancel₀ _ hl.ne',add_mul (7:ℚ),mul_assoc (9/20:ℚ),sub_mul,
    div_mul_cancel₀ _ hl.ne',show v/l/(7/5) = v/(7/5*l) by ring] at hs
  exact hs.trans (by linarith)

def cost (l t : ℕ) : ℚ :=
  (7*l)*(∑ p ∈ shell (l+1) t, 1/(p:ℚ)) + 9/20*budget (shell (l+1) t) (t-28*l/5)

private theorem child {n l t p : ℕ} (hl : 40 ≤ l) (ht : t ≤ 8*l+7) (hn : 2^t ≤ n)
    (hp : p ∈ shell (l+1) t) :
    (((clean n (2^(l+1))).filter (p ∣ ·)).card:ℚ)*(fee t p) ≤
      (7*l*(1/(p:ℚ)) + 9/20*(fee (t-28*l/5) p/(p:ℚ))) * main n (l+1) := by
  have hn0 := lt_of_lt_of_le (by positivity : 0 < 2^t) hn
  have hm := main_pos hn0 (l+1)
  have hp0 := (mem_filter.mp hp).2.pos
  have hq0 : 0 < (p:ℚ) := by exact_mod_cast hp0
  by_cases hv : 0 < fee t p
  case neg =>
    rw [show fee t p = 0 by omega,Nat.cast_zero,mul_zero]
    positivity
  have hj : l+1 ≤ Nat.log 2 p :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  have hv0 : 0 < (fee t p:ℚ) := by exact_mod_cast hv
  have hv1 : (fee t p:ℚ) ≤ 143/20*l := by
    have hh : 20*(fee t p:ℚ) ≤ 143*l :=
      by exact_mod_cast (show 20*fee t p ≤ 143*l by unfold fee; omega)
    linarith
  have hv2 : (fee t p:ℚ)-28/5*l ≤ fee (t-28*l/5) p := by
    have hh : 5*(fee t p:ℚ) ≤ 5*fee (t-28*l/5) p + 28*l :=
      by exact_mod_cast (show 5*fee t p ≤ 5*fee (t-28*l/5) p + 28*l by unfold fee; omega)
    linarith
  have hcap := cap (by exact_mod_cast (show 0 < l by omega) : 0 < (l:ℚ))
    hv0 hv1 hv2 (Nat.cast_nonneg _)
  have hx : (2:ℚ)^(fee t p) ≤ 2*n/p := by
    rw [le_div_iff₀ hq0]
    have h1 : 2^(fee t p)*p ≤ 2*n := calc
      _ ≤ 2^(fee t p)*2^(Nat.log 2 p+1) :=
        Nat.mul_le_mul_left _ (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
      _ = 2^(t+1) := by
        rw [← pow_add]
        congr 1
        unfold fee at *
        omega
      _ ≤ 2*n := by rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ hn
    exact_mod_cast h1
  have h1 := (signed (by omega : 7 ≤ l+1) _ _ _ _ hv (aligned_div (aligned_square n) hp0) hx).1
  have h2 : (((clean n (2^(l+1))).filter (p ∣ ·)).card:ℚ) ≤
      (sift (through (2^(l+1))) (n^2/p) ((n^2+2*n)/p)).card := by
    have hsub : clean n (2^(l+1)) ⊆ sift (through (2^(l+1))) (n^2) (n^2+2*n) :=
      filter_subset _ _
    exact_mod_cast (card_le_card (filter_subset_filter (p ∣ ·) hsub)).trans (quotient_card hp0)
  rw [discrepancy,Nat.cast_add_one,add_sub_cancel_right] at h1
  have hh : (((clean n (2^(l+1))).filter (p ∣ ·)).card:ℚ) ≤
      (1+upper (fee t p/(7/5*(l:ℚ))))*(main n (l+1)/p) := by
    unfold main
    simp only [div_eq_mul_inv] at h1 ⊢
    linarith only [h1,h2]
  refine (mul_le_mul_of_nonneg_right hh hv0.le).trans ?_
  have h3 := mul_le_mul_of_nonneg_right hcap (div_pos hm hq0).le
  simp only [div_eq_mul_inv] at h3 ⊢
  linarith only [h3]

theorem charge {n l t : ℕ} (hl : 40 ≤ l) (ht : t ≤ 8*l+7) (hn : 2^t ≤ n) :
    feeOK n (l+1) t (cost l t) := by
  unfold feeOK cost
  rw [incidence, Nat.cast_sum,budget,mul_sum,mul_sum,← sum_add_distrib,sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [Nat.cast_mul]
  exact child hl ht hn hp

end Legendre.Triple
