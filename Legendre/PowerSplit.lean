import Legendre.Balanced

/-!
# A quantitative tradeoff for unbalanced prime factors

Reserve the top dyadic bins for exclusion. The remaining labels either
are prime or factor as p q with both p and q separated from n by fixed
powers. All exponents and density constants are rational integers.
-/

open Finset
namespace Legendre.Two
open Legendre.WeightedLabels

/-- A prime or a product of two primes separated in opposite directions
by the exponent 1/a around the central scale n. -/
def PowerSplit (n a m : ℕ) : Prop :=
  m.Prime ∨ ∃ p ∈ m.primeFactors, ∃ q ∈ m.primeFactors,
    p*q=m ∧ p^a < n^(a-1) ∧ n^(a+1) < q^a

instance (n a m : ℕ) : Decidable (PowerSplit n a m) := by
  unfold PowerSplit
  infer_instance

def splitValues (n a : ℕ) := (good n).filter (PowerSplit n a)

private def lowerBin (t a : ℕ) := t - t/a - 1
private def upperBin (t : ℕ) := t - t/10000 + 1

private theorem lower_bound {t a : ℕ} (ht : 0 < t) (ha : 1 < a) :
    lowerBin t a * a < t*(a-1) := by
  have hd := Nat.div_lt_self ht ha
  have he : lowerBin t a + t/a + 1 = t := by unfold lowerBin; omega
  have hs : (lowerBin t a + t/a + 1)*a = t*a := congrArg (· * a) he
  rw [add_mul,add_mul,one_mul] at hs
  have hi := Nat.lt_div_mul_add (a:=t) (show 0 < a by omega)
  rw [Nat.mul_sub,mul_one]
  omega

private theorem surviving_pair {n m a : ℕ} (hn : 0 < n) (ht : 0 < Nat.log 2 n)
    (ha : 1 < a) (hm : m ∈ good n)
    (hf : ∀ p ∈ shell (lowerBin (Nat.log 2 n) a) (upperBin (Nat.log 2 n)), ¬p ∣ m) :
    PowerSplit n a m := by
  rcases split_label hn hm with h | ⟨q,hq,he,hsmall,_⟩
  · exact Or.inl h
  have hl := (mem_Ioo.mp (mem_filter.mp hm).1).1
  have hm' : 1 < m := (Nat.one_le_pow _ _ hn).trans_lt hl
  have hm0 : m ≠ 0 := by omega
  have hp := Nat.minFac_prime hm'.ne'
  let t := Nat.log 2 n
  have hcut : m.minFac ≤ 2^upperBin t := by
    rw [Strip.full_radius hn] at hsmall
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^(t/10000) by positivity)
    rw [←pow_add,show t/10000+upperBin t=t+1 by unfold upperBin;omega]
    exact hsmall.trans (Nat.lt_pow_succ_log_self (by decide) _).le
  have hbin : m.minFac ≤ 2^(lowerBin t a) := by
    by_contra! h
    exact hf _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hcut⟩,hp⟩) (Nat.minFac_dvd m)
  have hc : m.minFac^a < n^(a-1) := by
    refine (Nat.pow_le_pow_left hbin a).trans_lt (lt_of_lt_of_le ?_
      (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn.ne') (a-1)))
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_lt_pow_of_lt (by decide) (lower_bound ht ha)
  refine Or.inr ⟨_,Nat.mem_primeFactors.mpr ⟨hp,Nat.minFac_dvd m,hm0⟩,q,
    Nat.mem_primeFactors.mpr ⟨hq,he ▸ dvd_mul_left q m.minFac,hm0⟩,he,hc,?_⟩
  by_contra! hsmall'
  have htop : m^a ≤ (n^2)^a := by
    calc
      _ = m.minFac^a*q^a := by rw [←mul_pow,he]
      _ ≤ n^(a-1)*n^(a+1) := Nat.mul_le_mul hc.le hsmall'
      _ = _ := by rw [←pow_add,←pow_mul]; congr 1; omega
  exact (Nat.pow_lt_pow_left hl (by omega : a ≠ 0)).not_ge htop

private theorem bin_price (t a : ℕ) :
    a*10000*(5*(upperBin t-lowerBin t a)+7) ≤ 5*(10000-a)*t + 22*a*10000 := by
  by_cases h : lowerBin t a ≤ upperBin t
  · have hh : upperBin t-lowerBin t a + t/10000 ≤ t/a+2 := by
      unfold lowerBin upperBin at *
      omega
    linarith only [Nat.mul_le_mul_left (a*10000) hh,
      Nat.mul_le_mul_left 10000 (Nat.mul_div_le t a),
      Nat.mul_le_mul_left a (Nat.lt_div_mul_add (a:=t) (by decide : 0 < 10000)),
      Nat.mul_le_mul_right t (by omega : 10000 ≤ a+(10000-a))]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    linarith only [Nat.zero_le a,Nat.zero_le ((10000-a)*t)]

/-- For positive integers a,b with
1/b + (160/7)·max(1/a − 1/10000, 0) < 4/7, at least n/(b floor(log₂ n))
values in each window past the explicit threshold are prime or split as
p q with p < n^(1−1/a), q > n^(1+1/a). Each is squarefree with all
prime factors greater than n^(1/3). The second threshold term covers
rounding at the two ends of the interval of deleted bins. -/
theorem power_split {a b : ℕ} (hc : 160*b*(10000-a)+7*a*10000 < 4*a*b*10000)
    (n : ℕ) (hn : max effective
      (704*a*b*10000 / (4*a*b*10000 - (160*b*(10000-a)+7*a*10000)) + 1) ≤ Nat.log 2 n) :
    n ≤ b*Nat.log 2 n*(splitValues n a).card := by
  obtain ⟨heff,ht⟩ := max_le_iff.mp hn
  have ht' : 0 < Nat.log 2 n := lt_of_lt_of_le (by decide : 0 < effective) heff
  have hn' : 0 < n := Nat.pos_of_ne_zero (by intro h; simp [h] at ht')
  have ha : 1 < a := by
    by_contra! h
    linarith only [hc,Nat.mul_le_mul_right b h,
      Nat.mul_le_mul_left b (by omega : 9999 ≤ 10000-a),Nat.zero_le a,Nat.zero_le b]
  let t := Nat.log 2 n
  have hsub : avoiding n (shell (lowerBin t a) (upperBin t)) ⊆ splitValues n a := by
    intro m hm
    obtain ⟨hg,hf⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hg,surviving_pair hn' ht' ha hg hf⟩
  have h := avoiding_shells_cost n heff {0} (fun _ => lowerBin t a)
    (fun _ => upperBin t) (fun _ _ => Nat.succ_le_succ (Nat.sub_le _ _))
  rw [singleton_biUnion,sum_singleton] at h
  have hprice : 704*a*b*10000 +
      (160*b*(10000-a)+7*a*10000)*t ≤ 4*a*b*10000*t := by
    have hh := (Nat.div_lt_iff_lt_mul (Nat.sub_pos_of_lt hc)).mp
      (show 704*a*b*10000 / (4*a*b*10000 - (160*b*(10000-a)+7*a*10000)) < t from ht)
    rw [Nat.mul_sub] at hh
    rw [mul_comm _ t,mul_comm (4*a*b*10000) t]
    omega
  refine le_trans ?_ (Nat.mul_le_mul_left _ (card_le_card hsub))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 7*a*10000*t by unfold t; positivity)
  unfold t at *
  linarith only [Nat.mul_le_mul_left (a*b*10000) h,
    Nat.mul_le_mul_left (32*n*b) (bin_price (Nat.log 2 n) a),
    Nat.mul_le_mul_left n hprice]

end Legendre.Two
