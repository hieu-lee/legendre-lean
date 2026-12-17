import Legendre.TripleAbel
import Legendre.TripleBudget

/-! # Explicit counts of squarefree three-almost-primes in every square window

After the existing small prime certificates end, the same charge
argument gives a quantitative result: at least n/(8⌊log₂ n⌋)
squarefree labels have at most three prime factors, each greater
than the eighth root of n.
-/
namespace Legendre.Triple
open Finset Rough Repeated WeightedShell WeightedLabels Profile Block

/-- All qualifying integers in the open square window. -/
def good (n : ℕ) :=
  (Ioo (n^2) ((n+1)^2)).filter (fun m =>
    Squarefree m ∧ n < m.minFac^8 ∧ m.primeFactorsList.length ≤ 3)

private theorem subset_good {n t k : ℕ} (hn : 1 ≤ n) (hu : n < 2^(t+1)) (hk : t < 8*k) :
    selected n k ⊆ good n := by
  intro m hm
  obtain ⟨hs,hf⟩ := mem_filter.mp hm
  obtain ⟨hs,hsq⟩ := mem_filter.mp hs
  obtain ⟨hi,havoid⟩ := mem_filter.mp hs
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hi
  have hp := Nat.minFac_prime (by nlinarith : m ≠ 1)
  have hl : 2^k < m.minFac := by
    by_contra! hle
    exact havoid m.minFac (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hle⟩,hp⟩) (Nat.minFac_dvd m)
  have hsize : n < (2^k)^8 := by
    rw [← pow_mul, mul_comm k]
    exact hu.trans_le (Nat.pow_le_pow_right (by decide) hk)
  exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,by nlinarith⟩,hsq,
    hsize.trans_le (Nat.pow_le_pow_left hl.le _),hf⟩

private theorem to_count {n t k : ℕ} {δ : ℚ} (hn : 1 ≤ n)
    (hu : n < 2^(t+1)) (hk : t < 8*k)
    (hδ : 1 ≤ 16*(t:ℚ)*δ*density (through (2^k)))
    (hs : δ*main n k ≤ ((selected n k).card:ℚ)) :
    n ≤ 8*t*(good n).card := by
  have he : δ*main n k ≤ ((good n).card:ℚ) :=
    hs.trans (by exact_mod_cast card_le_card (subset_good hn hu hk))
  have h : (n:ℚ) ≤ 8*t*(good n).card := by
    unfold main at he
    linarith only [mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg t)]
  exact_mod_cast h

private theorem block_count {n t k b e : ℕ} (h : valid k b e) (hb : b ≤ t) (he : t ≤ e)
    (hn : 2^t ≤ n) (hu : n < 2^(t+1)) : n ≤ 8*t*(good n).card := by
  obtain ⟨hs,_,hk,hr,hδ,hp⟩ := h
  have hn0 := lt_of_lt_of_le (by positivity : 0 < 2^t) hn
  have hn' := (Nat.pow_le_pow_right (by decide : 0 < 2) hb).trans hn
  have hr' : (n+1)^2 ≤ 2^(2*(e+1)) := by
    rw [mul_comm 2,pow_mul]
    exact Nat.pow_le_pow_left (hu.trans_le (Nat.pow_le_pow_right (by decide)
      (Nat.succ_le_succ he))) 2
  refine to_count (δ := reserve k / 1000) hn0 hu (he.trans_lt hk) ?_
    (select hn0 hr' (root hn' hs) (bill hs hn') hr ?_)
  · have hh : (62500:ℚ) ≤ t*(base k:ℚ)*reserve k := by
      exact_mod_cast hδ.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hb))
    linarith only [hh,mul_le_mul_of_nonneg_left (base_le hs)
      (by positivity : 0 ≤ (t:ℚ)*reserve k)]
  · have hq : (total k b:ℚ) + 5*reserve k*((4*b-2*(e+1):ℕ):ℚ) ≤
        5*(gain k:ℚ)*((4*b-2*(e+1):ℕ):ℚ) := by exact_mod_cast hp
    rw [Nat.cast_sub hr.le] at hq
    push_cast at hq ⊢
    linarith only [hq]

private theorem large_count {n t l : ℕ} (hl : 40 ≤ l) (ht : 8*l ≤ t) (ht' : t ≤ 8*l+7)
    (hn : 2^t ≤ n) (hu : n < 2^(t+1)) : n ≤ 8*t*(good n).card := by
  have hn0 := lt_of_lt_of_le (by positivity : 0 < 2^t) hn
  have hr : (n+1)^2 ≤ 2^(2*(t+1)) := by
    rw [mul_comm 2,pow_mul]
    exact Nat.pow_le_pow_left hu 2
  have hL := root_large hn (by omega : 8 ≤ l+1) (by omega)
  rw [show gain (l+1) = 962 by unfold gain; split_ifs <;> omega] at hL
  refine to_count (δ := 12/1000) (k := l+1) hn0 hu (by omega) ?_
    (select hn0 hr hL (charge hl ht' hn) (by omega) ?_)
  · have h0 := scale_floor (by omega : 7 ≤ l+1)
    rw [Nat.cast_add_one,add_sub_cancel_right] at h0
    have hh : 8*(l:ℚ) ≤ t := by exact_mod_cast ht
    have hd : 0 < density (through (2^(l+1))) :=
      density_pos (fun _ f => (mem_filter.mp f).2)
    linarith only [h0,mul_le_mul_of_nonneg_right hh hd.le]
  · push_cast
    convert (profit hl ht ht').le using 1
    ring

/-- Explicit lower count in each square window, starting at index 65,536. -/
theorem many_squarefree_P3 (n : ℕ) (hn : 65536 ≤ n) :
    n ≤ 8*Nat.log 2 n*(good n).card := by
  let t := Nat.log 2 n
  have ht : 16 ≤ t := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have hlo : 2^t ≤ n := Nat.pow_log_le_self _ (by omega)
  have hhi : n < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  by_cases ht' : t < 320
  · obtain ⟨k,b,e,hv,hb,he⟩ := calibrated ht ht'
    exact block_count hv hb he hlo hhi
  exact large_count (l := t/8) (by omega) (by omega) (by omega) hlo hhi

/-- Every open square window contains a squarefree number with at most
three prime factors, all strictly larger than the eighth root of its index. -/
theorem squarefree_P3 (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ Squarefree m ∧ n < m.minFac^8 ∧
      m.primeFactorsList.length ≤ 3 := by
  by_cases h : n ≤ 65536
  · obtain ⟨p,hp,lo,hi,_⟩ := Legendre.holdsWithin_up_to_65536 n hn h
    refine ⟨p,lo,hi,?_,?_,?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList hp.ne_zero,
        Nat.primeFactorsList_prime hp]
      simp
    · rw [hp.minFac_eq]
      exact ((Nat.le_self_pow (by decide : 2 ≠ 0) n).trans_lt lo).trans_le
        (Nat.le_pow (by decide))
    · rw [Nat.primeFactorsList_prime hp]
      simp
  have hh := many_squarefree_P3 n (by omega)
  have hp : 0 < (good n).card := Nat.pos_of_ne_zero (fun he => by rw [he,mul_zero] at hh; omega)
  obtain ⟨m,hm⟩ := card_pos.mp hp
  obtain ⟨hi,hs⟩ := mem_filter.mp hm
  exact ⟨m,(mem_Ioo.mp hi).1,(mem_Ioo.mp hi).2,hs⟩

end Legendre.Triple
