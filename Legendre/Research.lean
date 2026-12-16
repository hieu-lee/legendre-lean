import Legendre.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unconditional results about square windows

A prime belongs to the open interval indexed by its integer square root.
Euclid's theorem already gives arbitrarily late successful windows.

The main quantitative result here is `many_primes_in_some_window`: if
`2 ≤ x ≤ 2^r` and `(k+1)(r+1) < x`, then some `n ∈ [x,2x)` has more than
`k` distinct primes strictly between its square and the next square. The
argument uses only integer arithmetic, central binomial coefficients and
the elementary primorial bound. No prime number theorem is needed.

This is a statement about *some* windows in each such block, not all of them.
-/

namespace Legendre

open Finset Nat

/-- A prime cannot be the lower endpoint of its square window. -/
theorem sqrt_sq_lt_prime {p : ℕ} (hp : Nat.Prime p) : p.sqrt ^ 2 < p := by
  apply lt_of_le_of_ne (Nat.sqrt_le' p)
  intro heq
  rw [Nat.pow_two] at heq
  have hm : Nat.Prime (p.sqrt * p.sqrt) := heq.symm ▸ hp
  rcases Nat.prime_mul_iff.mp hm with ⟨h, e⟩ | ⟨h, e⟩ <;> exact h.ne_one e

/-- The window occupied by a given prime is uniquely determined by its square root. -/
theorem prime_window_iff_sqrt {n p : ℕ} (hp : Nat.Prime p) :
    n ^ 2 < p ∧ p < (n + 1) ^ 2 ↔ n = p.sqrt := by
  constructor
  · exact fun h => Nat.eq_sqrt'.mpr ⟨h.1.le, h.2⟩
  · rintro rfl
    exact ⟨sqrt_sq_lt_prime hp, Nat.lt_succ_sqrt' p⟩

/-- Every prime gives an unconditional successful window. -/
theorem holdsAt_sqrt_prime {p : ℕ} (hp : Nat.Prime p) : HoldsAt p.sqrt :=
  ⟨p, hp, (prime_window_iff_sqrt hp).mpr rfl⟩

/-- For every cutoff there is a strictly later successful window.
This does not imply that every window is successful. -/
theorem exists_holdsAt_gt (N : ℕ) : ∃ n : ℕ, N < n ∧ HoldsAt n := by
  obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes ((N + 1) ^ 2)
  exact ⟨p.sqrt, Nat.le_sqrt'.mpr hbound, holdsAt_sqrt_prime hp⟩

/-- Distinct primes in a single open square window. -/
def windowPrimes (n : ℕ) : Finset ℕ :=
  (Ioo (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime

/-- Distinct primes in the block of windows with indices in `[x, 2*x)`. -/
def bandPrimes (x : ℕ) : Finset ℕ :=
  (Ioo (x ^ 2) ((2 * x) ^ 2)).filter Nat.Prime

theorem mem_windowPrimes {n p : ℕ} :
    p ∈ windowPrimes n ↔ Nat.Prime p ∧ n = p.sqrt := by
  rw [windowPrimes, mem_filter, mem_Ioo, and_comm]
  exact and_congr_right (fun hp => prime_window_iff_sqrt hp)

theorem holdsAt_iff_windowPrimes_nonempty {n : ℕ} :
    HoldsAt n ↔ (windowPrimes n).Nonempty := by
  constructor
  · rintro ⟨p, hp, lo, hi⟩
    exact ⟨p, mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo, hi⟩, hp⟩⟩
  · rintro ⟨p, h⟩
    obtain ⟨hp, heq⟩ := mem_windowPrimes.mp h
    exact ⟨p, hp, (prime_window_iff_sqrt hp).mpr heq⟩

/-- The block splits exactly into its open square windows: internal
square endpoints are never prime. -/
theorem band_card_eq_sum (x : ℕ) :
    (bandPrimes x).card = ∑ n ∈ Ico x (2 * x), (windowPrimes n).card := by
  have maps : Set.MapsTo Nat.sqrt (↑(bandPrimes x)) (↑(Ico x (2 * x))) := by
    intro p hp
    change p ∈ (Ioo (x ^ 2) ((2 * x) ^ 2)).filter Nat.Prime at hp
    obtain ⟨lo, hi⟩ := mem_Ioo.mp (mem_filter.mp hp).1
    exact mem_Ico.mpr ⟨Nat.le_sqrt'.mpr lo.le, Nat.sqrt_lt'.mpr hi⟩
  rw [card_eq_sum_card_fiberwise maps]
  refine sum_congr rfl fun n hn => congrArg Finset.card ?_
  ext p
  rw [mem_filter, mem_windowPrimes]
  constructor
  · rintro ⟨hp, heq⟩
    exact ⟨(mem_filter.mp hp).2, heq.symm⟩
  · rintro ⟨hp, heq⟩
    obtain ⟨lo, hi⟩ := mem_Ico.mp hn
    rw [heq] at lo hi
    exact ⟨mem_filter.mpr ⟨mem_Ioo.mpr
      ⟨(Nat.pow_le_pow_left lo 2).trans_lt (sqrt_sq_lt_prime hp),
       Nat.sqrt_lt'.mp hi⟩, hp⟩, heq.symm⟩

/-- The prime 2 and the odd primes up to `2*x` inject into `[0,x)`. -/
private theorem small_prime_card {S : Finset ℕ} {x : ℕ}
    (hs : ∀ p ∈ S, Nat.Prime p ∧ p ≤ 2 * x) : S.card ≤ x := by
  rw [← card_range x]
  refine card_le_card_of_injOn (fun p : ℕ => (p - 1) / 2) ?_ ?_
  · intro p hp
    obtain ⟨h, hup⟩ := hs p hp
    have := h.two_le
    exact mem_range.mpr (by dsimp; omega)
  · intro p hp q hq he
    have pp := (hs p hp).1
    have pq := (hs q hq).1
    have := pp.two_le
    have := pq.two_le
    have := pp.eq_two_or_odd
    have := pq.eq_two_or_odd
    dsimp at he
    omega

private theorem factor_block_le {S : Finset ℕ} {t b : ℕ}
    (ht : 0 < 2 * t) (hS : S.card ≤ b) :
    (∏ p ∈ S, p ^ t.centralBinom.factorization p) ≤ (2 * t) ^ b := by
  calc
    _ ≤ ∏ _p ∈ S, 2 * t := prod_le_prod' fun _ _ => Nat.pow_factorization_choose_le ht
    _ = (2 * t) ^ S.card := prod_const _
    _ ≤ _ := Nat.pow_le_pow_right ht hS

/-- Bound the contribution of the primes up to `2*x` by their number,
those up to `x²` by their product, and all remaining primes by their number. -/
private theorem central_bound {x t : ℕ} (hx : 2 ≤ x) (ht : t = 2 * x ^ 2) :
    t.centralBinom ≤ (2 * t) ^ x * (4 ^ (x ^ 2) * (2 * t) ^ (bandPrimes x).card) := by
  have htpos : 0 < 2 * t := by nlinarith
  have he : 2 * t = (2 * x) ^ 2 := by rw [ht]; ring
  let S := (range (2 * t + 1)).filter Nat.Prime
  let f := fun p : ℕ => p ^ t.centralBinom.factorization p
  have hf : (∏ p ∈ S, f p) = t.centralBinom := by
    refine Eq.trans ?_ (Nat.prod_pow_factorization_centralBinom t)
    refine prod_filter_of_ne fun p _ h => ?_
    by_contra hp
    exact h (by dsimp [f]; rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero])
  let B := S.filter fun p => ¬ p ≤ 2 * x
  rw [← hf, ← prod_filter_mul_prod_filter_not S (· ≤ 2 * x),
    ← prod_filter_mul_prod_filter_not B (· ≤ x ^ 2)]
  refine Nat.mul_le_mul (factor_block_le htpos (small_prime_card ?_)) (Nat.mul_le_mul ?_ ?_)
  · intro p hp
    obtain ⟨hS, hle⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hS).2, hle⟩
  · let M := B.filter fun p => p ≤ x ^ 2
    have sub : M ⊆ (range (x ^ 2 + 1)).filter Nat.Prime := by
      intro p hp
      obtain ⟨hB, hle⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hle),
        (mem_filter.mp (mem_filter.mp hB).1).2⟩
    calc
      _ ≤ ∏ p ∈ M, p := by
        refine prod_le_prod' fun p hp => ?_
        have hprime := (mem_filter.mp (sub hp)).2
        have hlarge : 2 * x < p := lt_of_not_ge (mem_filter.mp (mem_filter.mp hp).1).2
        have hpow : 2 * t < p ^ 2 := by
          rw [he, Nat.pow_two, Nat.pow_two]
          exact Nat.mul_self_lt_mul_self hlarge
        exact (Nat.pow_le_pow_right hprime.pos
          (Nat.factorization_choose_le_one hpow)).trans_eq (pow_one p)
      _ ≤ primorial (x ^ 2) :=
        prod_le_prod_of_subset_of_one_le' sub fun _ h _ => (mem_filter.mp h).2.pos
      _ ≤ _ := primorial_le_4_pow _
  · apply factor_block_le htpos
    apply card_le_card
    intro p hp
    obtain ⟨hB, hgt⟩ := mem_filter.mp hp
    obtain ⟨hR, hprime⟩ := mem_filter.mp (mem_filter.mp hB).1
    have hle : p ≤ (2 * x) ^ 2 := he ▸ Nat.lt_succ_iff.mp (mem_range.mp hR)
    have hne : p ≠ (2 * x) ^ 2 := by
      intro hs
      have hh := sqrt_sq_lt_prime hprime
      rw [hs, Nat.sqrt_eq'] at hh
      exact lt_irrefl _ hh
    exact mem_filter.mpr ⟨mem_Ioo.mpr ⟨lt_of_not_ge hgt, lt_of_le_of_ne hle hne⟩, hprime⟩

/-- An elementary lower bound for the number of primes in `(x², (2x)²)`. -/
theorem band_lower_bound {x r : ℕ} (hx : 2 ≤ x) (hxr : x ≤ 2 ^ r) :
    x ^ 2 < (r + 1) * (1 + x + (bandPrimes x).card) := by
  let t := 2 * x ^ 2
  have ht : 4 ≤ t := by dsimp [t]; nlinarith
  let d := (bandPrimes x).card
  have hbase : 2 * t ≤ 4 ^ (r + 1) := by
    calc
      _ = 4 * x ^ 2 := by dsimp [t]; ring
      _ ≤ 4 * (2 ^ r) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hxr _)
      _ = 4 ^ (r + 1) := by
        rw [← Nat.pow_mul, Nat.mul_comm r 2, Nat.pow_mul, Nat.pow_succ' (m := 4) (n := r)]
  have h : 4 ^ t < 4 ^ ((r + 1) * (1 + x + d) + x ^ 2) := by
    calc
      _ < t * t.centralBinom := Nat.four_pow_lt_mul_centralBinom t ht
      _ ≤ (2 * t) * ((2 * t) ^ x * (4 ^ (x ^ 2) * (2 * t) ^ d)) :=
        Nat.mul_le_mul (by omega) (central_bound hx rfl)
      _ = (2 * t) ^ (1 + x + d) * 4 ^ (x ^ 2) := by rw [pow_add, pow_add, pow_one]; ring
      _ ≤ (4 ^ (r + 1)) ^ (1 + x + d) * 4 ^ (x ^ 2) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hbase _)
      _ = _ := by rw [← pow_mul, ← pow_add]
  have he : t < (r + 1) * (1 + x + d) + x ^ 2 :=
    lt_of_not_ge fun hge => (Nat.pow_le_pow_right (by decide : 0 < 4) hge).not_gt h
  change x ^ 2 < (r + 1) * (1 + x + d)
  dsimp [t] at he
  omega

/-- For *every* block satisfying this explicit size condition, some single
square window in the block contains more than `k` distinct primes. -/
theorem many_primes_in_some_window {x r k : ℕ}
    (hx : 2 ≤ x) (hxr : x ≤ 2 ^ r) (hk : (k + 1) * (r + 1) < x) :
    ∃ n : ℕ, x ≤ n ∧ n < 2 * x ∧ k < (windowPrimes n).card := by
  by_contra hc
  have hcap : (bandPrimes x).card ≤ x * k := by
    rw [band_card_eq_sum]
    calc
      _ ≤ ∑ _n ∈ Ico x (2 * x), k := by
        refine sum_le_sum fun n hn => le_of_not_gt fun h => ?_
        exact hc ⟨n, (mem_Ico.mp hn).1, (mem_Ico.mp hn).2, h⟩
      _ = x * k := by rw [sum_const, Nat.nsmul_eq_mul, Nat.card_Ico, show 2 * x - x = x by omega]
  have hlo := band_lower_bound hx hxr
  have hr : r + 1 ≤ x := (Nat.le_mul_of_pos_left _ (Nat.succ_pos k)).trans hk.le
  have hmain := Nat.mul_le_mul_left x (show (k + 1) * (r + 1) + 1 ≤ x from hk)
  have hcap' := Nat.mul_le_mul_left (r + 1) hcap
  nlinarith only [hlo, hr, hmain, hcap']

private theorem square_le_two_pow (r : ℕ) (hr : 4 ≤ r) : r ^ 2 ≤ 2 ^ r := by
  induction r, hr using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    rw [pow_succ (2 : ℕ) r]
    nlinarith

/-- Arbitrarily far out there are square windows with arbitrarily many
distinct primes. In particular no fixed bound on the number of primes per
window can hold beyond any cutoff. -/
theorem exists_many_primes_gt (N k : ℕ) :
    ∃ n : ℕ, N < n ∧ k < (windowPrimes n).card := by
  let r := N + k + 4
  have hr : 4 ≤ r := by dsimp [r]; omega
  have hk : (k + 1) * (r + 1) < 2 ^ r := by
    apply lt_of_lt_of_le _ (square_le_two_pow r hr)
    have h : k + 2 ≤ r := by dsimp [r]; omega
    nlinarith
  have hnr : N < r := by dsimp [r]; omega
  have hrx : r < 2 ^ r := Nat.lt_two_pow_self
  obtain ⟨n, hxn, _, hcard⟩ := many_primes_in_some_window (by omega) le_rfl hk
  exact ⟨n, (hnr.trans hrx).trans_le hxn, hcard⟩

end Legendre
