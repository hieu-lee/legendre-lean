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

Two quantitative estimates are useful at different scales:
* `many_primes_in_some_window`: if `2 ≤ x ≤ 2^r` and `(k+1)(r+1) < x`,
  then some `n ∈ [x,2x)` has more than `k` distinct primes in its window.
* `prime_rich_short_block`: for every `x ≥ 4096`, some `n ∈ [x,4x/3)`
  has more than `x / (10 (⌊log₂ x⌋ + 2))` distinct primes in its window.

The proofs use only integer arithmetic, binomial coefficients and the
elementary primorial bound. No prime number theorem is needed.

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

/-- Distinct primes across all square windows with indices in `[x,y)`. -/
def blockPrimes (x y : ℕ) : Finset ℕ :=
  (Ioo (x ^ 2) (y ^ 2)).filter Nat.Prime

/-- The dyadic block of square-window indices. -/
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
theorem block_card_eq_sum (x y : ℕ) :
    (blockPrimes x y).card = ∑ n ∈ Ico x y, (windowPrimes n).card := by
  have maps : Set.MapsTo Nat.sqrt (↑(blockPrimes x y)) (↑(Ico x y)) := by
    intro p hp
    change p ∈ (Ioo (x ^ 2) (y ^ 2)).filter Nat.Prime at hp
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

theorem band_card_eq_sum (x : ℕ) :
    (bandPrimes x).card = ∑ n ∈ Ico x (2 * x), (windowPrimes n).card :=
  block_card_eq_sum x (2 * x)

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

/-- Split the prime powers in the central binomial coefficient into:
small primes, primes controlled by a primorial, primes dividing an auxiliary
integer `u`, and the target set `P`. Above `2*x` the exponents are at most one.
The target set need not contain primes with exponent zero. -/
private theorem central_split {x t b m u : ℕ} {P : Finset ℕ}
    (htpos : 0 < 2 * t) (hwide : 2 * t ≤ (2 * x) ^ 2) (hu : 0 < u)
    (hdiv : ∀ p : ℕ, Nat.Prime p → b < p → p ≤ m →
      t.centralBinom.factorization p ≠ 0 → p ∣ u)
    (htarget : ∀ p : ℕ, Nat.Prime p → m < p → p ≤ 2 * t → p ∈ P) :
    t.centralBinom ≤ (2 * t) ^ x * (4 ^ b * (u * (2 * t) ^ P.card)) := by
  let S := (range (2 * t + 1)).filter fun p => Nat.Prime p ∧ t.centralBinom.factorization p ≠ 0
  let f := fun p : ℕ => p ^ t.centralBinom.factorization p
  have hf : (∏ p ∈ S, f p) = t.centralBinom := by
    refine Eq.trans ?_ (Nat.prod_pow_factorization_centralBinom t)
    refine prod_filter_of_ne fun p _ h => ?_
    constructor
    · by_contra hp
      exact h (by dsimp [f]; rw [Nat.factorization_eq_zero_of_not_prime _ hp, pow_zero])
    · exact fun hz => h (by dsimp [f]; rw [hz, pow_zero])
  let B := S.filter fun p => ¬ p ≤ 2 * x
  have hB (p : ℕ) (hp : p ∈ B) : f p ≤ p := by
    have hprime := (mem_filter.mp (mem_filter.mp hp).1).2.1
    have hlarge : 2 * x < p := lt_of_not_ge (mem_filter.mp hp).2
    have hpow : 2 * t < p ^ 2 := hwide.trans_lt (by
      rw [Nat.pow_two, Nat.pow_two]
      exact Nat.mul_self_lt_mul_self hlarge)
    exact (Nat.pow_le_pow_right hprime.pos
      (Nat.factorization_choose_le_one hpow)).trans_eq (pow_one p)
  let C := B.filter fun p => ¬ p ≤ b
  rw [← hf, ← prod_filter_mul_prod_filter_not S (· ≤ 2 * x),
    ← prod_filter_mul_prod_filter_not B (· ≤ b),
    ← prod_filter_mul_prod_filter_not C (· ≤ m)]
  refine Nat.mul_le_mul (factor_block_le htpos (small_prime_card ?_))
    (Nat.mul_le_mul ?_ (Nat.mul_le_mul ?_ ?_))
  · intro p hp
    obtain ⟨hS, hle⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp hS).2.1, hle⟩
  · let M := B.filter fun p => p ≤ b
    have sub : M ⊆ (range (b + 1)).filter Nat.Prime := by
      intro p hp
      obtain ⟨hbp, hle⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr hle),
        (mem_filter.mp (mem_filter.mp hbp).1).2.1⟩
    calc
      _ ≤ ∏ p ∈ M, p := prod_le_prod' fun p hp => hB p (mem_filter.mp hp).1
      _ ≤ primorial b :=
        prod_le_prod_of_subset_of_one_le' sub fun _ h _ => (mem_filter.mp h).2.pos
      _ ≤ _ := primorial_le_4_pow _
  · let A := C.filter fun p => p ≤ m
    have hA (p : ℕ) (hp : p ∈ A) : Nat.Prime p ∧ p ∣ u := by
      obtain ⟨hc, hpm⟩ := mem_filter.mp hp
      obtain ⟨hbp, hgt⟩ := mem_filter.mp hc
      obtain ⟨hp', hne⟩ := (mem_filter.mp (mem_filter.mp hbp).1).2
      exact ⟨hp', hdiv p hp' (lt_of_not_ge hgt) hpm hne⟩
    calc
      _ ≤ ∏ p ∈ A, p := prod_le_prod' fun p hp => hB p (mem_filter.mp (mem_filter.mp hp).1).1
      _ ≤ u := Nat.le_of_dvd hu (prod_primes_dvd _ (fun p hp => (hA p hp).1.prime)
        (fun p hp => (hA p hp).2))
  · apply factor_block_le htpos
    apply card_le_card
    intro p hp
    obtain ⟨hc, hgt⟩ := mem_filter.mp hp
    obtain ⟨hR, hprime, _⟩ := mem_filter.mp (mem_filter.mp (mem_filter.mp hc).1).1
    exact htarget p hprime (lt_of_not_ge hgt) (Nat.lt_succ_iff.mp (mem_range.mp hR))

private theorem strict_prime_endpoint {p y : ℕ} (hp : Nat.Prime p) (h : p ≤ y ^ 2) :
    p < y ^ 2 :=
  lt_of_le_of_ne h fun he => Nat.Prime.not_prime_pow (x := y) (n := 2) (by decide) (he ▸ hp)

private theorem central_bound {x t : ℕ} (hx : 2 ≤ x) (ht : t = 2 * x ^ 2) :
    t.centralBinom ≤ (2 * t) ^ x * (4 ^ (x ^ 2) * (2 * t) ^ (bandPrimes x).card) := by
  have htpos : 0 < 2 * t := by nlinarith
  have he : 2 * t = (2 * x) ^ 2 := by rw [ht]; ring
  have htarget (p : ℕ) (hp : Nat.Prime p) (hlo : x ^ 2 < p) (hu : p ≤ 2 * t) :
      p ∈ bandPrimes x :=
    mem_filter.mpr ⟨mem_Ioo.mpr ⟨hlo, strict_prime_endpoint hp (hu.trans_eq he)⟩, hp⟩
  simpa only [one_mul] using
    (central_split (b := x ^ 2) (u := 1) htpos he.le (by decide)
      (fun p _ hlo hhi _ => False.elim (hlo.not_ge hhi)) htarget)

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

/-! ## Prime-rich windows in a shorter block

In `C(2t,t)`, primes in `(2t/3,t]` do not occur. Taking `t` just below
`x²` leaves an extra interval `(t,x²]`; its prime product divides
`C(x²,t)`. A single term of `(7+1)^(x²)` now gives enough saving.
-/

private theorem weighted_choose {m t : ℕ} (ht : t ≤ m) :
    7 ^ t * m.choose t ≤ 8 ^ m := by
  have h := single_le_sum
    (f := fun i : ℕ => 7 ^ i * (1 : ℕ) ^ (m - i) * (m.choose i : ℕ))
    (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_iff.mpr ht))
  rw [show (8 : ℕ) = 7 + 1 by decide, add_pow]
  simpa only [one_pow, mul_one, Nat.cast_id] using h

/-- An elementary logarithm-free count inequality for a square block.
The helper parameter `t` may be chosen anywhere between `x²/2` and `x²`
subject to the upper endpoint constraint. -/
theorem short_block_lower_bound {x y t r : ℕ}
    (ht : 4 ≤ t) (htx : t ≤ x ^ 2) (hxt : x ^ 2 ≤ 2 * t)
    (hty : 2 * t ≤ y ^ 2) (htr : 2 * t ≤ 2 ^ r) :
    24 * t < 5 * r * (1 + x + (blockPrimes x y).card) +
      10 * (2 * t / 3) + 15 * x ^ 2 := by
  let d := (blockPrimes x y).card
  let b := 2 * t / 3
  have hdiv (p : ℕ) (hp : Nat.Prime p) (hlo : b < p) (hhi : p ≤ x ^ 2)
      (hf : t.centralBinom.factorization p ≠ 0) : p ∣ (x ^ 2).choose t := by
    have hg : t < p := by
      apply lt_of_not_ge
      intro hle
      exact hf (Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul
        (by omega) hle ((Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).mp hlo |>.trans_eq
          (Nat.mul_comm p 3)))
    exact hp.dvd_choose hg (by omega) hhi
  have htarget (p : ℕ) (hp : Nat.Prime p) (hlo : x ^ 2 < p) (hu : p ≤ 2 * t) :
      p ∈ blockPrimes x y :=
    mem_filter.mpr ⟨mem_Ioo.mpr ⟨hlo, strict_prime_endpoint hp (hu.trans hty)⟩, hp⟩
  have hcent := central_split (x := x) (by omega : 0 < 2 * t) (by nlinarith)
    (Nat.choose_pos htx) hdiv htarget
  have hb : 7 ^ t * 4 ^ t < (2 ^ r) ^ (1 + x + d) * (4 ^ b * 8 ^ (x ^ 2)) := by
    calc
      _ < 7 ^ t * (t * t.centralBinom) := Nat.mul_lt_mul_of_pos_left
        (Nat.four_pow_lt_mul_centralBinom t ht) (Nat.pow_pos (by decide))
      _ ≤ 7 ^ t * ((2 * t) * ((2 * t) ^ x *
            (4 ^ b * ((x ^ 2).choose t * (2 * t) ^ d)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) hcent)
      _ = (2 * t) ^ (1 + x + d) * (4 ^ b * (7 ^ t * (x ^ 2).choose t)) := by
        rw [pow_add, pow_add, pow_one]
        ring
      _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_left htr _)
        (Nat.mul_le_mul_left _ (weighted_choose htx))
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = (2 ^ 24) ^ t := Nat.pow_mul _ _ _
    _ ≤ ((7 * 4) ^ 5) ^ t := Nat.pow_le_pow_left (by decide) _
    _ = (7 ^ t * 4 ^ t) ^ 5 := by
      rw [← Nat.pow_mul, Nat.mul_comm 5 t, Nat.pow_mul, mul_pow]
    _ < ((2 ^ r) ^ (1 + x + d) * (4 ^ b * 8 ^ (x ^ 2))) ^ 5 :=
      Nat.pow_lt_pow_left hb (by decide)
    _ = _ := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, show (8 : ℕ) = 2 ^ 3 by decide,
        ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_mul]
      change 2 ^ _ = 2 ^ (5 * r * (1 + x + d) + 10 * b + 15 * x ^ 2)
      congr 1
      ring

private theorem log_charge (l : ℕ) (hl : 12 ≤ l) : 200 * (l + 2) ≤ 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ (2 : ℕ) l]
    omega

/-- A lower bound on prime mass in every block of square-window indices
`x ≤ n < 4x/3`, with a fully explicit starting point. -/
theorem short_block_prime_mass {x : ℕ} (hx : 4096 ≤ x) :
    x * (x + 2) < 30 * (Nat.log 2 x + 2) * (blockPrimes x ((4 * x + 2) / 3)).card := by
  let l := Nat.log 2 x
  let a := 10 * (l + 2)
  let r := 2 * (l + 2)
  let t := 8 * x ^ 2 / 9
  let y := (4 * x + 2) / 3
  have hs : 4096 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hx 2
  have ht : 4 ≤ t := by dsimp [t]; omega
  have htx : t ≤ x ^ 2 := by dsimp [t]; omega
  have hxt : x ^ 2 ≤ 2 * t := by dsimp [t]; omega
  have hy : 4 * x ≤ 3 * y := by dsimp [y]; omega
  have hty : 2 * t ≤ y ^ 2 := by
    have ht9 : 9 * t ≤ 8 * x ^ 2 := by dsimp [t]; omega
    nlinarith only [Nat.pow_le_pow_left hy 2, ht9]
  have htr : 2 * t ≤ 2 ^ r := by
    have hxe : x < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) x
    dsimp [r]
    rw [Nat.mul_comm 2 (l + 2), Nat.pow_mul, pow_succ (2 : ℕ) (l + 1)]
    nlinarith only [htx, Nat.pow_le_pow_left hxe.le 2, hs]
  have ha : 20 * a ≤ x := by
    have hl : 12 ≤ l := Nat.le_log_of_pow_le (by decide) hx
    have h := (log_charge l hl).trans (Nat.pow_log_le_self 2 (by omega : x ≠ 0))
    dsimp [a]
    omega
  have hlo := short_block_lower_bound ht htx hxt hty htr
  rw [show 5 * r = a by dsimp [a, r]; omega] at hlo
  have h1 := Nat.mul_le_mul_right (1 + x) ha
  have h2 : 8 * x ^ 2 ≤ 9 * t + 8 := by dsimp [t]; omega
  have h3 : 3 * (2 * t / 3) ≤ 2 * t := by omega
  have h4 : 4096 * x ≤ x * x := Nat.mul_le_mul_right x hx
  change x * (x + 2) < 30 * (l + 2) * (blockPrimes x y).card
  rw [show 30 * (l + 2) = 3 * a by dsimp [a]; omega]
  nlinarith only [h1, hlo, h2, h3, h4, hx]

/-- Every block of square-window indices `x ≤ n < 4x/3` starting at
`x ≥ 4096` has a single window containing more than
`x / (10 (⌊log₂ x⌋ + 2))` distinct primes. -/
theorem prime_rich_short_block {x : ℕ} (hx : 4096 ≤ x) :
    ∃ n : ℕ, x ≤ n ∧ 3 * n < 4 * x ∧
      x / (10 * (Nat.log 2 x + 2)) < (windowPrimes n).card := by
  let a := 10 * (Nat.log 2 x + 2)
  let k := x / a
  let y := (4 * x + 2) / 3
  by_contra hc
  have hd : (blockPrimes x y).card ≤ (y - x) * k := by
    rw [block_card_eq_sum]
    calc
      _ ≤ ∑ _n ∈ Ico x y, k := by
        refine sum_le_sum fun n hn => le_of_not_gt fun h => ?_
        obtain ⟨hl, hu⟩ := mem_Ico.mp hn
        exact hc ⟨n, hl, by dsimp [y] at hu; omega, h⟩
      _ = (y - x) * k := by rw [sum_const, Nat.nsmul_eq_mul, Nat.card_Ico]
  have hk : a * k ≤ x := Nat.mul_div_le x a
  have hy : 3 * (y - x) ≤ x + 2 := by dsimp [y]; omega
  have hlo := short_block_prime_mass hx
  rw [show 30 * (Nat.log 2 x + 2) = 3 * a by dsimp [a]; omega] at hlo
  change x * (x + 2) < 3 * a * (blockPrimes x y).card at hlo
  nlinarith only [hlo, Nat.mul_le_mul_left (3 * a) hd, Nat.mul_le_mul hk hy]

end Legendre
