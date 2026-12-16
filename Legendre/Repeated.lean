import Legendre.Rough
import Legendre.Finite
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Second-layer losses in a square interval

The interval labels are m = n²+1, ..., n²+2n. We count the joint
incidences (d,r) with m = r d² and d > z. Projection to r is injective:
two different squares times the same cofactor cannot fit in this window.
This bounds all large-base incidences simultaneously; direct interval
counts and a telescoping inequality handle the remaining bases.

This is an elementary finite analogue of keeping separate the first
and repeated valuation layers, as in the two-layer comparison in
*Absolute spectral height inequalities on the projective line*, §1.1.
No spectral, analytic or external conjectural input is used.

Combining the loss bound with the elementary sieve of Legendre.Rough
gives a squarefree almost-prime in every square window. The conclusion
concerns almost-primes, not necessarily primes.
-/

open Finset
namespace Legendre.Repeated

/-- All occurrences of d² dividing a number strictly between n² and (n+1)²,
tracked with their cofactor. The base d runs from z+1 to u. -/
def hits (n z u : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ioc z u).sigma fun d => Ioc (n^2 / d^2) ((n^2 + 2*n) / d^2)

theorem mem_hits {n z u d r : ℕ} : (⟨d,r⟩ : Σ _ : ℕ, ℕ) ∈ hits n z u ↔
    z < d ∧ d ≤ u ∧ n^2 < r * d^2 ∧ r * d^2 ≤ n^2 + 2*n := by
  simp only [hits, mem_sigma, mem_Ioc]
  by_cases hd : 0 < d
  · rw [Nat.div_lt_iff_lt_mul (pow_pos hd 2), Nat.le_div_iff_mul_le (pow_pos hd 2)]
    omega
  · omega

/-- Projecting all second-layer occurrences in a square window to their
cofactors is injective, even without the primality condition on d. -/
theorem cofactor_unique {d e r n : ℕ} (h1 : n^2 < r * d^2) (h2 : r * e^2 ≤ n^2 + 2*n) :
    e ≤ d := by
  by_contra! h
  have hr : 0 < r := by
    by_contra! hr
    rw [show r = 0 by omega, zero_mul] at h1
    omega
  have h3 : n < r * d := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact h1.trans_le (Nat.mul_le_mul_right _ (Nat.le_pow (by decide)))
  have h4 : r * (d+1)^2 ≤ r * e^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
  nlinarith

private theorem large_card {z : ℕ} (hz : 0 < z) (n : ℕ) :
    (hits n (n/z) n).card ≤ z^2 := by
  rw [← card_range (z^2)]
  refine card_le_card_of_injOn (fun a => a.2) ?_ ?_
  · rintro ⟨d,r⟩ h
    obtain ⟨lo,_,_,hi⟩ := mem_hits.mp h
    have h1 := (Nat.div_lt_iff_lt_mul hz).mp lo
    have h2 := Nat.pow_le_pow_left h1 2
    rw [mul_pow] at h2
    apply mem_range.mpr
    change r < z^2
    by_contra! h
    have := Nat.mul_le_mul_right (d^2) h
    nlinarith
  · rintro ⟨d,r⟩ hd ⟨e,s⟩ he h
    change r = s at h
    subst s
    obtain ⟨_,_,hd1,hd2⟩ := mem_hits.mp hd
    obtain ⟨_,_,he1,he2⟩ := mem_hits.mp he
    rw [le_antisymm (cofactor_unique he1 hd2) (cofactor_unique hd1 he2)]

private theorem div_step (a d : ℕ) (hd : 0 < d) :
    a / (d+1)^2 + a / (d+1) ≤ a / d := by
  have h : a / (d+1)^2 * (d+1) ≤ a / (d+1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mpr
    rw [mul_assoc, ← pow_two]
    exact Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le hd).mpr
  nlinarith [Nat.div_mul_le_self a (d+1), Nat.zero_le (a / (d+1)^2)]

private theorem medium_card {n z u : ℕ} (hz : 0 < z) (hu : z ≤ u) :
    (hits n z u).card + 2*n/u ≤ u + 2*n/z := by
  induction u,hu using Nat.le_induction with
  | base => simp [hits]
  | succ u hu ih =>
    have e : Ioc z (u+1) = insert (u+1) (Ioc z u) := by
      ext d
      simp only [mem_Ioc, mem_insert]
      omega
    rw [hits, card_sigma, e, sum_insert (by simp), Nat.card_Ioc]
    rw [hits, card_sigma] at ih
    rw [Nat.add_div (by positivity : 0 < (u+1)^2)]
    have h := div_step (2*n) u (by omega)
    have hpos := Nat.zero_le (2*n / (u+1)^2)
    split <;> omega

/-- A simultaneous second-layer loss bound across all square bases d > z.
Multiple square divisors count separately. -/
theorem joint_bound (n z : ℕ) (hz : 0 < z) :
    z * (hits n z n).card ≤ 3*n + z^3 := by
  have sub : hits n z n ⊆ hits n z (n/z) ∪ hits n (n/z) n := by
    rintro ⟨d,r⟩ h
    rw [mem_hits] at h
    rw [mem_union, mem_hits, mem_hits]
    omega
  have hc := (card_le_card sub).trans (card_union_le _ _)
  have hl := large_card hz n
  have hm : (hits n z (n/z)).card ≤ n/z + 2*n/z := by
    by_cases h : z ≤ n/z
    · have h1 := medium_card (n := n) hz h
      exact (Nat.le_add_right _ _).trans h1
    · have he : Ioc z (n/z) = ∅ := Ioc_eq_empty_of_le (by omega)
      simp [hits, he]
  have h : (hits n z n).card ≤ n/z + 2*n/z + z^2 := by omega
  have h1 := Nat.mul_le_mul_left z h
  nlinarith [Nat.mul_div_le n z, Nat.mul_div_le (2*n) z]

open Legendre.Rough

/-- Sifted squarefree integers strictly between consecutive squares. -/
def clean (n z : ℕ) : Finset ℕ :=
  (sift (through z) (n^2) (n^2 + 2*n)).filter Squarefree

private def reconstruct (a : Σ _ : ℕ, ℕ) := a.2 * a.1^2

private theorem lost_covered (n z : ℕ) :
    sift (through z) (n^2) (n^2 + 2*n) ⊆ clean n z ∪ (hits n z n).image reconstruct := by
  intro m hm
  by_cases hs : Squarefree m
  · exact mem_union_left _ (mem_filter.mpr ⟨hm,hs⟩)
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hdiv⟩ := hs
  obtain ⟨hi,havoid⟩ := mem_filter.mp hm
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hi
  have pm : p ∣ m := dvd_trans (dvd_mul_right _ _) hdiv
  have h1 : z < p := by
    by_contra! h
    exact havoid p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,h⟩,hp⟩) pm
  have h2 : p ≤ n := by
    have hu := Nat.le_of_dvd ((Nat.zero_le _).trans_lt lo) hdiv
    by_contra! h
    nlinarith
  obtain ⟨r, hr⟩ := hdiv
  rw [← pow_two, mul_comm] at hr
  refine mem_union_right _ (mem_image.mpr ⟨⟨p,r⟩,
    mem_hits.mpr ⟨h1,h2,by rw [← hr]; exact lo,by rw [← hr]; exact hi⟩, hr.symm⟩)

/-- The squarefree survivor count, with an explicit error for second-layer
losses at all remaining primes simultaneously. -/
theorem squarefree_lower_adaptive {n k : ℕ} (hn : 32768 ≤ n) (hk : 5 ≤ k)
    (ht : k = 5 ∨ 2 ^ (17 * (k-1)) ≤ 2 * n) :
    n ≤ 2 ^ k * (clean n (2 ^ k)).card + (2 ^ k)^3 := by
  have h1 := square_lower_adaptive hn hk ht
  have h2 := joint_bound n (2 ^ k) (by positivity)
  have h3 := (card_le_card (lost_covered n (2^k))).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have h4 := Nat.mul_le_mul_left (2^k) h3
  nlinarith

/-- A homogeneous form independent of the width schedule. -/
theorem squarefree_lower {n k : ℕ} (hn : 32768 ≤ n) (hk : 5 ≤ k)
    (ht : k = 5 ∨ 2 ^ (k * 25) ≤ 2 * n) :
    n ≤ 2 ^ k * (clean n (2 ^ k)).card + (2 ^ k)^3 := by
  exact squarefree_lower_adaptive hn hk (ht.imp_right fun h =>
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 17*(k-1) ≤ k*25 by omega)).trans h)

/-- The dyadic cutoff used for large square windows. -/
def level (n : ℕ) : ℕ := max 5 (Nat.log 2 (2*n) / 17 + 1)

private theorem level_bounds {n : ℕ} (hn : 32768 < n) :
    5 ≤ level n ∧ (level n = 5 ∨ 2 ^ (17 * (level n - 1)) ≤ 2*n) ∧
      (2 ^ level n)^3 < n ∧ n < (2 ^ level n)^17 := by
  have hl : 5 ≤ level n := le_max_left _ _
  have ht : level n = 5 ∨ 2 ^ (17 * (level n - 1)) ≤ 2*n := by
    by_cases h : Nat.log 2 (2*n) / 17 + 1 ≤ 5
    · exact Or.inl (max_eq_left h)
    · apply Or.inr
      apply Nat.pow_le_of_le_log (by omega)
      rw [level, max_eq_right (by omega), Nat.add_sub_cancel]
      exact Nat.mul_div_le _ _
  refine ⟨hl,ht,?_,?_⟩
  · rcases ht with e|ht
    · rw [e]
      exact hn
    · have h1 : level n * 3 + 2 ≤ 17 * (level n - 1) := by omega
      have h2 := (Nat.pow_le_pow_right (by decide : 0 < 2) h1).trans ht
      rw [pow_add, pow_mul] at h2
      omega
  · have h1 : Nat.log 2 (2*n) / 17 + 1 ≤ level n := le_max_right _ _
    have h2 : (Nat.log 2 (2*n)).succ ≤ level n * 17 := by omega
    rw [← pow_mul]
    exact (show n ≤ 2*n by omega).trans_lt ((Nat.lt_pow_succ_log_self
      (by decide : 1 < 2) (2*n)).trans_le (Nat.pow_le_pow_right (by decide) h2))

private theorem witness_properties {n k m : ℕ} (hn : 1 ≤ n) (hk : 5 ≤ k)
    (hu : n < (2 ^ k)^17) (hm : m ∈ clean n (2^k)) :
    n ^ 2 < m ∧ m < (n + 1)^2 ∧ Squarefree m ∧ n < m.minFac^17 ∧
      m.primeFactorsList.length ≤ 33 := by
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
  have h1 : (2^k)^m.primeFactorsList.length < (2^k)^34 := by
    calc
      _ < (n+1)^2 := hl.trans_lt hu'
      _ ≤ ((2^k)^17)^2 := Nat.pow_le_pow_left hu _
      _ = _ := by rw [← pow_mul]
  have hbase : 1 < 2^k := by
    exact (by decide : 1 < 2^5).trans_le (Nat.pow_le_pow_right (by decide) hk)
  exact Nat.le_of_lt_succ ((pow_lt_pow_iff_right₀ hbase).mp h1)

/-- An unconditional squarefree almost-prime in *every* square window.
The exponent on the least factor and the number of prime factors are
both explicit. The factor count is with multiplicity. -/
theorem squarefree_almost_prime (n : ℕ) (hn : 1 ≤ n) :
    ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1)^2 ∧ Squarefree m ∧ n < m.minFac^17 ∧
      m.primeFactorsList.length ≤ 33 := by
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
  have h1 := squarefree_lower_adaptive (by omega : 32768 ≤ n) hl ht
  have pos : 0 < (clean n (2 ^ level n)).card := by
    by_contra! h0
    rw [show (clean n (2 ^ level n)).card = 0 by omega, mul_zero] at h1
    omega
  obtain ⟨m,hm⟩ := card_pos.mp pos
  exact ⟨m,witness_properties hn hl hu hm⟩

end Legendre.Repeated
