import Legendre.SignedSieve
import Legendre.TripleSieve

/-!
# A two-piece majorant for the logarithmic charge

When a prime divisor consumes j+1 binary digits, the remaining width
is exactly the integer Richert fee. Below six scales the hyperbolic
factor cancels that fee; above six scales a secant majorizes its cost.
-/
namespace Legendre.Triple
open Finset Rough Repeated WeightedShell WeightedLabels Profile

private theorem secant {s : ℚ} (h : 6 ≤ s) (h' : s ≤ 9) :
    (1+256/(s/(3/2))^5)*s ≤ 15/2 + 3/5*(s-6) := by
  have hs : 0 < s := by linarith
  have h0 : 0 ≤ -4*s^4+15*s^3+90*s^2+540*s+3240 := by
    have hu : 0 ≤ 9-s := sub_nonneg.mpr h'
    linarith only [hu,mul_nonneg hu hs.le,mul_nonneg hu (pow_nonneg hs.le 2),
      mul_nonneg hu (pow_nonneg hs.le 3)]
  have h1 := mul_nonneg (sub_nonneg.mpr h) h0
  field_simp
  linarith only [h1]

private theorem cap {v l w : ℚ} (hl : 0 < l) (hv : 0 < v) (hu : v ≤ 9*l)
    (hw : v-6*l ≤ w) (hw0 : 0 ≤ w) :
    (1+upper (v/(3/2*l)))*v ≤ 15/2*l + 3/5*w := by
  rw [upper]
  split_ifs with h
  · have he : (1+(5/(v/(3/2*l))-1))*v = 15/2*l := by field_simp; ring
    rw [he]
    linarith
  have h6 : 6 ≤ v/l := (le_div_iff₀ hl).mpr
    (by linarith only [(lt_div_iff₀ (by positivity : 0 < 3/2*l)).mp (not_le.mp h)])
  have h9 : v/l ≤ 9 := (div_le_iff₀ hl).mpr hu
  have hs := mul_le_mul_of_nonneg_right (secant h6 h9) hl.le
  rw [mul_assoc,div_mul_cancel₀ _ hl.ne',add_mul (15/2:ℚ),mul_assoc (3/5:ℚ),sub_mul,
    div_mul_cancel₀ _ hl.ne',show v/l/(3/2) = v/(3/2*l) by ring] at hs
  exact hs.trans (by linarith)

def cost (l t : ℕ) : ℚ :=
  (15/2*l)*(∑ p ∈ shell (l+1) t, 1/(p:ℚ)) + 3/5*budget (shell (l+1) t) (t-6*l)

private theorem child {n l t p : ℕ} (hl : 9 ≤ l) (ht : t ≤ 10*l) (hn : 2^t ≤ n)
    (hp : p ∈ shell (l+1) t) :
    (((clean n (2^(l+1))).filter (p ∣ ·)).card:ℚ)*(fee t p) ≤
      (15/2*l*(1/(p:ℚ)) + 3/5*(fee (t-6*l) p/(p:ℚ))) * main n (l+1) := by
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
  have hv1 : (fee t p:ℚ) ≤ 9*l :=
    by exact_mod_cast (show fee t p ≤ 9*l by unfold fee; omega)
  have hv2 : (fee t p:ℚ)-6*l ≤ fee (t-6*l) p := by
    rw [sub_le_iff_le_add]
    exact_mod_cast (show fee t p ≤ fee (t-6*l) p + 6*l by unfold fee; omega)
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
  have h1 := (signed (by omega : 10 ≤ l+1) _ _ _ _ hv (aligned_div (aligned_square n) hp0) hx).1
  have h2 : (((clean n (2^(l+1))).filter (p ∣ ·)).card:ℚ) ≤
      (sift (through (2^(l+1))) (n^2/p) ((n^2+2*n)/p)).card := by
    have hsub : clean n (2^(l+1)) ⊆ sift (through (2^(l+1))) (n^2) (n^2+2*n) :=
      filter_subset _ _
    exact_mod_cast (card_le_card (filter_subset_filter (p ∣ ·) hsub)).trans (quotient_card hp0)
  rw [discrepancy,Nat.cast_add_one,add_sub_cancel_right] at h1
  have hh : (((clean n (2^(l+1))).filter (p ∣ ·)).card:ℚ) ≤
      (1+upper (fee t p/(3/2*(l:ℚ))))*(main n (l+1)/p) := by
    unfold main
    simp only [div_eq_mul_inv] at h1 ⊢
    linarith only [h1,h2]
  refine (mul_le_mul_of_nonneg_right hh hv0.le).trans ?_
  have h3 := mul_le_mul_of_nonneg_right hcap (div_pos hm hq0).le
  simp only [div_eq_mul_inv] at h3 ⊢
  linarith only [h3]

theorem charge {n l t : ℕ} (hl : 9 ≤ l) (ht : t ≤ 10*l) (hn : 2^t ≤ n) :
    feeOK n (l+1) t (cost l t) := by
  unfold feeOK cost
  rw [incidence, Nat.cast_sum,budget,mul_sum,mul_sum,← sum_add_distrib,sum_mul]
  refine sum_le_sum fun p hp => ?_
  rw [Nat.cast_mul]
  exact child hl ht hn hp

end Legendre.Triple
