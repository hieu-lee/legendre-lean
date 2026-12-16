import Legendre.Sharp
import Legendre.Repeated

/-!
# Squarefree almost-primes at a ninth-root threshold

The rational sieve in Legendre.Sharp and the simultaneous cofactor
bound in Legendre.Repeated give one squarefree integer in every strict
square interval, with least prime factor exceeding the ninth root of
the index and at most seventeen prime factors with multiplicity.
-/

open Finset Legendre.Rough
open Legendre.Repeated (clean joint_bound lost_covered)

namespace Legendre.Sharp

/-- Sieve survivors at the ninth-root cutoff. -/
theorem sharp_square_lower {n k : ℕ} (hn : 32768 ≤ n) (hk : 5 ≤ k)
    (ht : k = 5 ∨ 2 ^ (9 * (k-1)) ≤ 2 * n) :
    4 * n ≤ 2 ^ k * (sift (through (2 ^ k)) (n^2) (n^2 + 2*n)).card := by
  rcases ht with e|ht
  · subst k
    have ha : aligned (n^2) (n^2 + 2*n) (2 * (n:ℚ)) := by
      refine ⟨Nat.le_add_right _ _, ?_⟩
      push_cast
      ring_nf
      norm_num
    have hp : primes (through 32) := fun _ h => (mem_filter.mp h).2
    have hd := error_crude hp ha
    rw [show (through 32).card = 11 by decide +kernel, error, abs_le] at hd
    have hv : (1:ℚ)/8 ≤ density (through 32) := by decide +kernel
    have hn' : 32768 ≤ (n:ℚ) := by exact_mod_cast hn
    have h : 4 * (n:ℚ) ≤ 32 * (sift (through 32) (n^2) (n^2 + 2*n)).card := by
      linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)]
    change 4*n ≤ 32 * (sift (through 32) (n^2) (n^2 + 2*n)).card
    exact_mod_cast h
  let S := through (2^k)
  have hz : 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hv : 4 ≤ (2:ℚ) ^ k * density S := by
    simpa only [S, Nat.cast_pow, Nat.cast_ofNat] using density_four hz
  have hm : 7*k-10+k*2 ≤ 9 * (k-1) := by omega
  have ha : aligned (n^2) (n^2 + 2*n) (2 * (n:ℚ)) := by
    refine ⟨Nat.le_add_right _ _, ?_⟩
    push_cast
    ring_nf
    norm_num
  have h1 := sift_geometric hk 2 _ _ _ ha
    (by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hm).trans ht)
    S (fun p hp => ⟨(mem_filter.mp hp).2, (mem_Ioc.mp (mem_filter.mp hp).1).2⟩)
  have hx : (11:ℚ)/2 * error S (n^2) (n^2+2*n) (2*n) ≤
      (11:ℚ)/4 * (2*n) * density S := by
    refine (mul_le_mul_of_nonneg_right ?_ (show 0 ≤ error S (n^2) (n^2+2*n) (2*n)
      from abs_nonneg _)).trans h1
    norm_num
  unfold error at hx
  have hd : (n:ℚ) * density S ≤ (sift S (n^2) (n^2 + 2*n)).card := by
    linarith only [hx,neg_le_abs (((sift S (n^2) (n^2 + 2*n)).card:ℚ) - 2 * n * density S)]
  have h : 4 * (n:ℚ) ≤ (2:ℚ)^k * (sift S (n^2) (n^2 + 2*n)).card := by
    linarith [mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n),
      mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (2:ℚ)^k)]
  exact_mod_cast h

/-- Quantitative lower bound after removing every second-layer loss. -/
theorem squarefree_count {n k : ℕ} (hn : 32768 ≤ n) (hk : 5 ≤ k)
    (ht : k = 5 ∨ 2 ^ (9 * (k-1)) ≤ 2 * n) :
    n ≤ 2 ^ k * (clean n (2 ^ k)).card + (2 ^ k)^3 := by
  have h1 := sharp_square_lower hn hk ht
  have h2 := joint_bound n (2 ^ k) (by positivity)
  have h3 := (card_le_card (lost_covered n (2^k))).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have h4 := Nat.mul_le_mul_left (2^k) h3
  nlinarith

/-- The dyadic cutoff used for large square windows. -/
def level (n : ℕ) : ℕ := max 5 (Nat.log 2 (2*n) / 9 + 1)

private theorem level_bounds {n : ℕ} (hn : 32768 < n) :
    5 ≤ level n ∧ (level n = 5 ∨ 2 ^ (9 * (level n - 1)) ≤ 2*n) ∧
      (2 ^ level n)^3 < n ∧ n < (2 ^ level n)^9 := by
  have hl : 5 ≤ level n := le_max_left _ _
  have ht : level n = 5 ∨ 2 ^ (9 * (level n - 1)) ≤ 2*n := by
    by_cases h : Nat.log 2 (2*n) / 9 + 1 ≤ 5
    · exact Or.inl (max_eq_left h)
    · apply Or.inr
      apply Nat.pow_le_of_le_log (by omega)
      rw [level, max_eq_right (by omega), Nat.add_sub_cancel]
      exact Nat.mul_div_le _ _
  refine ⟨hl,ht,?_,?_⟩
  · rcases ht with e|ht
    · rw [e]
      exact hn
    · have h1 : level n * 3 + 2 ≤ 9 * (level n - 1) := by omega
      have h2 := (Nat.pow_le_pow_right (by decide : 0 < 2) h1).trans ht
      rw [pow_add, pow_mul] at h2
      omega
  · have h1 : Nat.log 2 (2*n) / 9 + 1 ≤ level n := le_max_right _ _
    have h2 : (Nat.log 2 (2*n)).succ ≤ level n * 9 := by omega
    rw [← pow_mul]
    exact (show n ≤ 2*n by omega).trans_lt ((Nat.lt_pow_succ_log_self
      (by decide : 1 < 2) (2*n)).trans_le (Nat.pow_le_pow_right (by decide) h2))

private theorem witness_properties {n k m : ℕ} (hn : 1 ≤ n) (hk : 5 ≤ k)
    (hu : n < (2 ^ k)^9) (hm : m ∈ clean n (2^k)) :
    n ^ 2 < m ∧ m < (n + 1)^2 ∧ Squarefree m ∧ n < m.minFac^9 ∧
      m.primeFactorsList.length ≤ 17 := by
  obtain ⟨h1,hs⟩ := mem_filter.mp hm
  obtain ⟨h1,h2⟩ := mem_filter.mp h1
  obtain ⟨lo,hi⟩ := mem_Ioc.mp h1
  have hm1 : 1 < m := by nlinarith
  have hm0 : m ≠ 0 := by omega
  have hp (p : ℕ) (hpp : Nat.Prime p) (hd : p ∣ m) : 2^k < p := by
    by_contra! h
    exact h2 p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpp.pos,h⟩,hpp⟩) hd
  have hmin := hp _ (Nat.minFac_prime hm1.ne') (Nat.minFac_dvd m)
  have hu' : m < (n+1)^2 := by nlinarith
  refine ⟨lo,hu',hs,hu.trans_le (Nat.pow_le_pow_left hmin.le _),?_⟩
  have hl := List.pow_card_le_prod m.primeFactorsList (2^k) (fun p h =>
    (hp p ((Nat.mem_primeFactorsList hm0).mp h).1 ((Nat.mem_primeFactorsList hm0).mp h).2).le)
  rw [Nat.prod_primeFactorsList hm0] at hl
  have h1 : (2^k)^m.primeFactorsList.length < (2^k)^18 := by
    calc
      _ < (n+1)^2 := hl.trans_lt hu'
      _ ≤ ((2^k)^9)^2 := Nat.pow_le_pow_left hu _
      _ = _ := by rw [← pow_mul]
  have hbase : 1 < 2^k := by
    exact (by decide : 1 < 2^5).trans_le (Nat.pow_le_pow_right (by decide) hk)
  exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ hbase).mp h1)

/-- An unconditional squarefree almost-prime in *every* square window.
The exponent on the least factor and the number of prime factors are
both explicit. The factor count is with multiplicity. -/
theorem squarefree_almost_prime (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1)^2 ∧ Squarefree m ∧ n < m.minFac^9 ∧
      m.primeFactorsList.length ≤ 17 := by
  by_cases h : n ≤ 32768
  · obtain ⟨p,hp,lo,hi⟩ := Legendre.holdsAt_up_to_65536 n hn (by omega)
    refine ⟨p,lo,hi,?_,?_,?_⟩
    · rw [Nat.squarefree_iff_nodup_primeFactorsList hp.ne_zero,
        Nat.primeFactorsList_prime hp]
      simp
    · rw [hp.minFac_eq]
      exact ((Nat.le_self_pow (by decide : 2 ≠ 0) n).trans_lt lo).trans_le
        (Nat.le_pow (by decide))
    · rw [Nat.primeFactorsList_prime hp]
      simp
  obtain ⟨hl,ht,hc,hu⟩ := level_bounds (not_le.mp h)
  have h1 := squarefree_count (by omega : 32768 ≤ n) hl ht
  have pos : 0 < (clean n (2 ^ level n)).card := by
    by_contra! h0
    rw [show (clean n (2 ^ level n)).card = 0 by omega, mul_zero] at h1
    omega
  obtain ⟨m,hm⟩ := card_pos.mp pos
  exact ⟨m,witness_properties hn hl hu hm⟩

end Legendre.Sharp
