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
private def bins (t a : ℕ) := Icc (lowerBin t a) t

private theorem lower_bound {t a : ℕ} (ht : 0 < t) (ha : 1 < a) :
    lowerBin t a * a < t*(a-1) := by
  have hd := Nat.div_lt_self ht ha
  have he : lowerBin t a + t/a + 1 = t := by unfold lowerBin; omega
  have hs : (lowerBin t a + t/a + 1)*a = t*a := congrArg (· * a) he
  rw [add_mul,add_mul,one_mul] at hs
  have hi := Nat.lt_div_mul_add (a:=t) (show 0 < a by omega)
  rw [Nat.mul_sub,mul_one]
  omega

private theorem smaller_prime {n p a : ℕ} (hn : 0 < n) (ht : 0 < Nat.log 2 n)
    (ha : 1 < a) (hp : p.Prime) (hu : p ≤ n)
    (hf : p ∉ (bins (Nat.log 2 n) a).biUnion (fun j => shell j (j+1))) :
    p^a < n^(a-1) := by
  let t := Nat.log 2 n
  let l := lowerBin t a
  have hl : p ≤ 2^l := by
    by_contra! h
    let j := Nat.log 2 (p-1)
    have hp0 := hp.one_lt
    have hj₁ : l ≤ j := Nat.le_log_of_pow_le (by decide) (by omega)
    have hj₂ : j ≤ t := Nat.log_mono_right (by omega)
    have hp₁ : 2^j ≤ p-1 := Nat.pow_log_le_self _ (by omega)
    have hp₂ : p-1 < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
    exact hf (mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨hj₁,hj₂⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,hp⟩⟩)
  refine (Nat.pow_le_pow_left hl a).trans_lt (lt_of_lt_of_le ?_
    (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hn.ne') (a-1)))
  rw [←pow_mul,←pow_mul]
  exact Nat.pow_lt_pow_of_lt (by decide) (lower_bound ht ha)

private theorem surviving_pair {n m a : ℕ} (hn : 0 < n) (ht : 0 < Nat.log 2 n)
    (ha : 1 < a) (hm : m ∈ good n)
    (hf : ∀ p ∈ (bins (Nat.log 2 n) a).biUnion (fun j => shell j (j+1)), ¬p ∣ m) :
    PowerSplit n a m := by
  obtain ⟨hI,hg⟩ := mem_filter.mp hm
  obtain ⟨hl,hu⟩ := mem_Ioo.mp hI
  have hm' : 1 < m := (Nat.one_le_pow _ _ hn).trans_lt hl
  have hm0 : 0 < m := by omega
  by_cases h : m.Prime
  · exact Or.inl h
  have hp := Nat.minFac_prime hm'.ne'
  have hd := Nat.minFac_dvd m
  have hp' : m.minFac ≤ n := by
    have hs := (Nat.minFac_sq_le_self hm0 h).trans_lt hu
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hs)
  have hc := smaller_prime hn ht ha hp hp' (fun hs => hf _ hs hd)
  have hmem := (Nat.mem_primeFactorsList hm0.ne').mpr ⟨hp,hd⟩
  have he := List.prod_erase hmem
  rw [Nat.prod_primeFactorsList hm0.ne'] at he
  have hlen := List.length_erase_of_mem hmem
  have hsize := hg.2.1
  cases hh : m.primeFactorsList.erase m.minFac with
  | nil =>
    rw [hh,List.prod_nil,mul_one] at he
    exact (h (he ▸ hp)).elim
  | cons q l =>
    rw [hh,List.length_cons] at hlen
    have hl0 : l = [] := List.length_eq_zero_iff.mp (by omega)
    rw [hh,hl0,List.prod_cons,List.prod_nil,mul_one] at he
    have hq : q ∈ m.primeFactorsList :=
      List.erase_subset (a:=m.minFac) (by rw [hh]; exact List.mem_cons_self)
    refine Or.inr ⟨_,Nat.mem_primeFactors.mpr ⟨hp,hd,hm0.ne'⟩,q,
      Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq,he,hc,?_⟩
    by_contra! hsmall
    have htop : m^a ≤ (n^2)^a := by
      calc
        _ = m.minFac^a * q^a := by rw [← mul_pow,he]
        _ ≤ n^(a-1)*n^(a+1) := Nat.mul_le_mul hc.le hsmall
        _ = _ := by rw [←pow_add,←pow_mul]; congr 1; omega
    exact (Nat.pow_lt_pow_left hl (by omega : a ≠ 0)).not_ge htop

private theorem eligibility {t a : ℕ} (ht : 1000 ≤ t) (ha : 1212 < a) :
    ∀ j ∈ bins t a, j ≤ t ∧ (230 ≤ 202 ∨ 201*t^2 ≤ j^2*202) := by
  intro j hj
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  refine ⟨hu,Or.inr ?_⟩
  have hh : 499*t ≤ 500*j := by
    have hv : 1000 ≤ a := by omega
    have hs := Nat.div_le_div_left (a:=t) hv (by decide : 0 < 1000)
    unfold lowerBin at hl
    omega
  linarith only [Nat.pow_le_pow_left hh 2, Nat.zero_le (j^2)]

private theorem split_price {t n a b y : ℕ} (ha : 1212 < a) (ht : 2424*a*b ≤ t)
    (ht' : 0 < t) (hc : 1212*b+6*a < a*b)
    (h : n*t ≤ 6*t^2*y + 6*n*202*(bins t a).card) :
    n ≤ b*t*y := by
  have hh : (bins t a).card ≤ t/a+2 := by
    rw [bins,Nat.card_Icc,lowerBin]
    generalize t/a = q
    omega
  have he : a*(bins t a).card ≤ t+2*a := by
    refine (Nat.mul_le_mul_left _ hh).trans ?_
    rw [mul_add,mul_comm a 2]
    exact Nat.add_le_add_right (Nat.mul_div_le t a) _
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 6*a*t by positivity)
  have hc' : 1212*b+6*a+1 ≤ a*b := hc
  linarith only [Nat.mul_le_mul_left (a*b) h, Nat.mul_le_mul_left (1212*n*b) he,
    Nat.mul_le_mul_left (n*t) hc', Nat.mul_le_mul_left n ht]

/-- For every pair of positive integers a,b with 1/b + 202/a < 1/6,
at least n/(b floor(log₂ n)) values in every sufficiently large window
are prime or split as p q with p < n^(1−1/a), q > n^(1+1/a). Each
is squarefree with all prime factors greater than n^(1/3). -/
theorem power_split {a b : ℕ} (hc : 1212*b+6*a < a*b) :
    ∃ N : ℕ, ∀ n ≥ N, n ≤ b*Nat.log 2 n*(splitValues n a).card := by
  obtain ⟨T,h⟩ := avoiding_shells_cost
  refine ⟨2^(T+1000+2424*a*b),?_⟩
  intro n hn
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have ha : 1212 < a := by
    by_contra! h
    have := Nat.mul_le_mul_right b h
    omega
  have hsub : avoiding n ((bins (Nat.log 2 n) a).biUnion fun j => shell j (j+1)) ⊆
      splitValues n a := by
    intro m hm
    obtain ⟨hg,hf⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hg,surviving_pair hn' (by omega) (by omega) hg hf⟩
  have hcost := h n (by omega) _ _ (eligibility (by omega) ha)
  exact (split_price ha (by omega) (by omega) hc hcost).trans
    (Nat.mul_le_mul_left _ (card_le_card hsub))

end Legendre.Two
