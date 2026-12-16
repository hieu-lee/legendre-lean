import Legendre.Chebyshev
import Legendre.Height

/-!
# Large prime contacts with explicit cofactor control

Combine the height of the normalized square window with its radical.
The finite places below the cutoff are charged only once, using a
factorial-ratio upper bound on their product. Instead of spending the
full prime-power charge on all the other places, the estimate for
repeated contact is paid once for the entire binomial coefficient.

The result concerns prime *factors* of integers inside every window.
The cofactor is bounded explicitly; it need not equal one.
-/

namespace Legendre.Contact

open Nat Finset Height Chebyshev

private theorem radical_split {n : ℕ} (hn : 0 < n) (L : ℕ) :
    radical (normalized n) ≤ primorial L *
      (2 ^ (2 * (Nat.log 2 n + 1))) ^ (largePlaces n L).card := by
  let S := (normalized n).primeFactors
  have hp (p : ℕ) (h : p ∈ S) : Nat.Prime p := (Nat.mem_primeFactors.mp h).1
  have sub : S.filter (· ≤ L) ⊆ (range (L + 1)).filter Nat.Prime := by
    intro p h
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp h).2),
      hp p (mem_filter.mp h).1⟩
  have hhi (p : ℕ) (h : p ∈ S) : p ≤ 2 ^ (2 * (Nat.log 2 n + 1)) := by
    obtain ⟨hp', hdiv, hne⟩ := Nat.mem_primeFactors.mp h
    have hv := (hp'.dvd_iff_one_le_factorization hne).mp hdiv
    calc
      _ = p ^ 1 := (pow_one _).symm
      _ ≤ p ^ (normalized n).factorization p := Nat.pow_le_pow_right hp'.pos hv
      _ ≤ n ^ 2 + 2 * n := Nat.pow_factorization_choose_le (by omega)
      _ ≤ (n + 1) ^ 2 := by nlinarith
      _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ 2 :=
        Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n) 2
      _ = _ := by rw [← pow_mul, Nat.mul_comm _ 2]
  change (∏ p ∈ S, p) ≤ _
  rw [← prod_filter_mul_prod_filter_not S (· ≤ L)]
  apply Nat.mul_le_mul (prod_le_prod_of_subset_of_one_le' sub fun _ h _ => (mem_filter.mp h).2.pos)
  simp only [not_le]
  calc
    _ ≤ ∏ _p ∈ largePlaces n L, 2 ^ (2 * (Nat.log 2 n + 1)) :=
      prod_le_prod' fun p h => hhi p (mem_filter.mp h).1
    _ = _ := prod_const _

/-- All repeated prime powers of the normalized window cost at most
`3n+6` bits beyond the product of its distinct prime divisors. -/
theorem normalized_contact {n : ℕ} (hn : 8192 ≤ n) :
    normalized n ≤ 2 ^ (3 * n + 6) * radical (normalized n) := by
  let x := (n + 2) / 2
  have hx : 4096 ≤ x := by dsimp [x]; omega
  have hw : n ^ 2 + 2 * n ≤ (2 * x) ^ 2 := by
    have hnx : n + 1 ≤ 2 * x := by dsimp [x]; omega
    nlinarith only [Nat.pow_le_pow_left hnx 2]
  apply (binomial_height_radical (k := 2 * n) hx hw).trans
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by dsimp [x]; omega))

/-- The coefficient of the place cutoff in this comparison is `8/10`.
The logarithmic and constant errors are explicit. -/
theorem contact_bound {n : ℕ} (hn : 8192 ≤ n) (L : ℕ) :
    10 * n * Nat.log 2 n ≤ 15 * n + 8 * L + 200 * Nat.log 2 (L + 1) + 462 +
      10 * (Nat.log 2 n + 1) * (largePlaces n L).card := by
  let l := Nat.log 2 n
  let d := (largePlaces n L).card
  have h : (2 ^ l) ^ (2 * n) ≤
      2 ^ (3 * n + 6) * (primorial L * (2 ^ (2 * (l + 1))) ^ d) := by
    calc
      _ ≤ n ^ (2 * n) := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
      _ ≤ normalized n := normalized_lower n
      _ ≤ 2 ^ (3 * n + 6) * radical (normalized n) := normalized_contact hn
      _ ≤ _ := Nat.mul_le_mul_left _ (radical_split (by omega : 0 < n) L)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    _ = ((2 ^ l) ^ (2 * n)) ^ 5 := by
      rw [← pow_mul, ← pow_mul]
      change 2 ^ (10 * n * l) = _
      congr 1; ring
    _ ≤ (2 ^ (3 * n + 6) * (primorial L * (2 ^ (2 * (l + 1))) ^ d)) ^ 5 :=
      Nat.pow_le_pow_left h 5
    _ ≤ (2 ^ (3 * n + 6)) ^ 5 *
        (2 ^ (8 * L + 200 * Nat.log 2 (L + 1) + 432) * ((2 ^ (2 * (l + 1))) ^ d) ^ 5) := by
      rw [mul_pow, mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (primorial_power_bound L))
    _ = _ := by
      rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      change 2 ^ _ = 2 ^ (15 * n + 8 * L + 200 * Nat.log 2 (L + 1) + 462 +
        10 * (l + 1) * d)
      congr 1; ring

/-- The factor threshold grows like `(5/8)n log₂ n`. -/
def cutoff (n : ℕ) := (5 * Nat.log 2 n - 21) * n / 8

private theorem log_charge (l : ℕ) (hl : 13 ≤ l) :
    400 * (l + 1) + 462 < 2 ^ l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih =>
    rw [pow_succ (2 : ℕ) l]
    omega

private theorem le_cutoff {n : ℕ} (hn : 8192 ≤ n) : n ≤ cutoff n := by
  have hl : 13 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have h := Nat.mul_le_mul_right n (by omega : 8 ≤ 5 * Nat.log 2 n - 21)
  unfold cutoff
  omega

private theorem many_places_below_cutoff {n L : ℕ} (hn : 8192 ≤ n)
    (hL : L ≤ cutoff n) : n < 2 * (largePlaces n L).card := by
  let l := Nat.log 2 n
  have hl : 13 ≤ l := Nat.le_log_of_pow_le (by decide) hn
  have hc : 400 * (l + 1) + 462 < n :=
    (log_charge l hl).trans_le (Nat.pow_log_le_self _ (by omega))
  have hcap : 8 * L + 21 * n ≤ 5 * l * n := by
    have hu : 8 * L ≤ (5 * l - 21) * n := by
      change L ≤ (5 * l - 21) * n / 8 at hL
      omega
    rw [show 5 * l = (5 * l - 21) + 21 by omega, Nat.add_mul]
    exact Nat.add_le_add_right hu _
  have hlog : Nat.log 2 (L + 1) ≤ 2 * (l + 1) := by
    have hs : L + 1 ≤ (n + 1) ^ 2 := by
      have hln : l ≤ n := Nat.log_le_self _ _
      nlinarith only [hcap, Nat.mul_le_mul_right n hln, hn, Nat.zero_le L]
    have he : n + 1 ≤ 2 ^ (l + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hp := hs.trans (Nat.pow_le_pow_left he 2)
    have h := Nat.log_mono_right (b := 2) hp
    rwa [← pow_mul, Nat.log_pow (by decide), Nat.mul_comm (l + 1) 2] at h
  have hmain := contact_bound hn L
  by_contra hbad
  have hu := Nat.mul_le_mul_left (l + 1) (le_of_not_gt hbad)
  dsimp [l] at hc hu hcap hlog
  nlinarith only [hc, hu, hcap, hlog, hmain]

/-- More than `n/2` distinct large prime factors of the normalized height. -/
theorem many_large_places {n : ℕ} (hn : 8192 ≤ n) :
    n < 2 * (largePlaces n (cutoff n)).card :=
  many_places_below_cutoff hn le_rfl

/-- More than a quarter of all `2n` integers in each window have a
prime divisor greater than `⌊(5⌊log₂ n⌋ − 21)n / 8⌋`. -/
theorem many_large_factors {n : ℕ} (hn : 8192 ≤ n) :
    n < 2 * (largeLabels n (cutoff n)).card :=
  (many_large_places hn).trans_le
    (Nat.mul_le_mul_left _ (places_le_labels (le_cutoff hn)))

/-- The simpler threshold `n⌊log₂ n⌋/2` holds from `2^21` onward. -/
theorem half_log_large_factors {n : ℕ} (hn : 2097152 ≤ n) :
    n < 2 * (largeLabels n (n * Nat.log 2 n / 2)).card := by
  have hl : 21 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hL : n * Nat.log 2 n / 2 ≤ cutoff n := by
    have hmul := Nat.mul_le_mul_right n
      (by omega : 4 * Nat.log 2 n ≤ 5 * Nat.log 2 n - 21)
    rw [Nat.mul_assoc, Nat.mul_comm (Nat.log 2 n) n] at hmul
    unfold cutoff
    omega
  have hlow : n ≤ n * Nat.log 2 n / 2 := by
    have := Nat.mul_le_mul_left n hl
    omega
  exact (many_places_below_cutoff (by omega : 8192 ≤ n) hL).trans_le
    (Nat.mul_le_mul_left _ (places_le_labels hlow))

/-- Integers of the square window with an explicitly bounded prime cofactor:
`m = k p` and `(5⌊log₂ n⌋ − 21) k < 8(n+2)`. -/
def smallCofactorLabels (n : ℕ) : Finset ℕ :=
  (Ioo (n ^ 2) ((n + 1) ^ 2)).filter fun m =>
    ∃ p ∈ m.primeFactors, (5 * Nat.log 2 n - 21) * (m / p) < 8 * (n + 2)

/-- A positive fraction of every square window admits a cofactor
of order `n/log n` or smaller, with an explicit constant. -/
theorem many_small_cofactors {n : ℕ} (hn : 8192 ≤ n) :
    n < 2 * (smallCofactorLabels n).card := by
  apply (many_large_factors hn).trans_le
  apply Nat.mul_le_mul_left _
  apply card_le_card
  intro m hm
  obtain ⟨hi, p, hp, hlarge⟩ := mem_filter.mp hm
  refine mem_filter.mpr ⟨hi, p, hp, ?_⟩
  have hdiv := (Nat.mem_primeFactors.mp hp).2.1
  have hmpos : 0 < m := (Nat.mem_primeFactors.mp hp).2.2.bot_lt
  have he : p * (m / p) = m := Nat.mul_div_cancel' hdiv
  have hk : 0 < m / p := Nat.pos_of_mul_pos_left (he.symm ▸ hmpos)
  have hc : (5 * Nat.log 2 n - 21) * n < p * 8 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mp hlarge
  have htop : m ≤ n * (n + 2) := by
    have := (mem_Ioo.mp hi).2
    nlinarith
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  calc
    _ = (5 * Nat.log 2 n - 21) * n * (m / p) := by ring
    _ < p * 8 * (m / p) := Nat.mul_lt_mul_of_pos_right hc hk
    _ = 8 * m := by rw [Nat.mul_comm p 8, Nat.mul_assoc, he]
    _ ≤ 8 * (n * (n + 2)) := Nat.mul_le_mul_left _ htop
    _ = _ := by ring


end Legendre.Contact
