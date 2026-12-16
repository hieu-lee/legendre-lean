import Legendre.Research
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum

/-!
# Local valuation losses on common square-window labels

For the common labels `m = n²+1,...,n²+2n`, use the normalized diagonal
determinant `B = (∏ m)/(2n)!`.  It is integral.  The normalization removes the
baseline local collisions of any interval of this length. At every finite
prime the residual order is the number of carries in a binomial coefficient.
The product of these local contributions is exactly the global height `B`.

This is a finite integer comparison inspired by the common-label and
rank/height principles of *Simultaneous adelic comparison and arithmetic
tensor geometry*, §A.3. No external tensor or analytic theorem is assumed.
The conclusion concerns large **prime factors**, not necessarily prime labels.
-/

namespace Legendre.Height

open Finset Nat

/-- Height of the window after subtracting the common factorial baseline. -/
def normalized (n : ℕ) := (n ^ 2 + 2 * n).choose (2 * n)

/-- Distinct finite places above `L` contributing to the normalized height. -/
def largePlaces (n L : ℕ) :=
  (normalized n).primeFactors.filter fun p => L < p

/-- The window labels divisible by at least one prime above `L`. -/
def largeLabels (n L : ℕ) : Finset ℕ :=
  (Ioo (n ^ 2) ((n + 1) ^ 2)).filter fun m => ∃ p ∈ m.primeFactors, L < p

theorem normalized_identity (n : ℕ) :
    (2 * n)! * normalized n = ∏ i ∈ range (2 * n), (n ^ 2 + 1 + i) := by
  rw [normalized, ← Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_prod_range]

private lemma pair_bound {n a b : ℕ} (ha : a ≤ n) (hs : a + b = 2 * n + 1) :
    a * b * n ^ 2 ≤ (n ^ 2 + a) * (n ^ 2 + b) := by
  have hb : n + 1 ≤ b := by omega
  have hab : a * b ≤ n * (n + 1) := by
    nlinarith only [ha, Nat.mul_le_mul_right (b - (n + 1)) ha,
      Nat.sub_add_cancel hb, congrArg (fun x => n * x) hs,
      congrArg (fun x => a * x) (Nat.sub_add_cancel hb),
      congrArg (fun x => n * x) (Nat.sub_add_cancel hb)]
  nlinarith only [Nat.mul_le_mul_right (n ^ 2) hab, congrArg (fun x => n ^ 2 * x) hs,
    Nat.zero_le (a * b), Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)]

/-- A lower bound for the global height by pairing opposite labels. -/
theorem normalized_lower (n : ℕ) : n ^ (2 * n) ≤ normalized n := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (2 * n))
  rw [normalized_identity, Nat.factorial_eq_prod_range_add_one]
  rw [show 2 * n = n + n by omega, prod_range_add, prod_range_add]
  rw [← prod_range_reflect (fun i => n + i + 1) n,
    ← prod_range_reflect (fun i => n ^ 2 + 1 + (n + i)) n,
    ← prod_mul_distrib, ← prod_mul_distrib]
  rw [show n ^ (n + n) = ∏ _i ∈ range n, n ^ 2 by
    rw [prod_const, card_range, ← pow_mul, two_mul], ← prod_mul_distrib]
  refine prod_le_prod' fun i hi => ?_
  have hi' := mem_range.mp hi
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
    pair_bound (n := n) (a := i + 1) (b := n + (n - 1 - i) + 1) (by omega) (by omega)

private lemma height_cap {n : ℕ} (hn : 0 < n) (p : ℕ) :
    p ^ (normalized n).factorization p ≤ 4 ^ (Nat.log 2 n + 1) := by
  have hn' := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  calc
    _ ≤ n ^ 2 + 2 * n := Nat.pow_factorization_choose_le (by omega)
    _ ≤ (n + 1) ^ 2 := by nlinarith
    _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.pow_le_pow_left hn' 2
    _ = _ := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]

private lemma sqrt_budget {n : ℕ} (hn : 36 ≤ n) :
    (Nat.log 2 n + 1) * n.sqrt ≤ n := by
  have hs : 6 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  have hpow (s : ℕ) (h : 6 ≤ s) : (s + 1) ^ 2 ≤ 2 ^ s := by
    induction s, h using Nat.le_induction with
    | base => decide
    | succ s hs ih =>
      rw [Nat.pow_succ 2 s]
      nlinarith
  have hlog := Nat.log_lt_of_lt_pow (by omega : n ≠ 0)
    ((Nat.lt_succ_sqrt' n).trans_le (hpow _ hs))
  exact (Nat.mul_le_mul_right _ hlog).trans (Nat.sqrt_le n)

private lemma medium_cap {n p : ℕ} (hp : Nat.Prime p) (h : n.sqrt < p) :
    p ^ (normalized n).factorization p ≤ p ^ 3 := by
  have hpp : n + 1 ≤ p ^ 2 := Nat.sqrt_lt'.mp h
  have h4 : n ^ 2 + 2 * n < p ^ 4 := by
    calc
      _ < (n + 1) ^ 2 := by nlinarith
      _ ≤ (p ^ 2) ^ 2 := Nat.pow_le_pow_left hpp _
      _ = p ^ 4 := by rw [← Nat.pow_mul]
  have hlog : Nat.log p (n ^ 2 + 2 * n) ≤ 3 := by
    by_cases hz : n = 0
    · simp [hz]
    exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow (by omega) h4)
  exact Nat.pow_le_pow_right hp.pos (Nat.factorization_choose_le_log.trans hlog)

private lemma outer_cap {n p : ℕ} (hp : Nat.Prime p) (h : n < p) :
    p ^ (normalized n).factorization p ≤ p := by
  have hsq : n ^ 2 + 2 * n < p ^ 2 := by nlinarith
  exact (Nat.pow_le_pow_right hp.pos (Nat.factorization_choose_le_one hsq)).trans_eq (pow_one _)

private lemma prime_product {S : Finset ℕ} {a : ℕ}
    (h : ∀ p ∈ S, Nat.Prime p ∧ p ≤ a) : ∏ p ∈ S, p ≤ primorial a := by
  have hsub : S ⊆ (range (a + 1)).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpr,hpa⟩ := h p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpr⟩
  exact prod_le_prod_of_subset_of_one_le' hsub (fun _ hp _ => (mem_filter.mp hp).2.pos)

private lemma local_compare {n L p : ℕ} (hn : 36 ≤ n) (hL : n ≤ L) (hp : Nat.Prime p) :
    p ^ (normalized n).factorization p ≤
      (if p ≤ n.sqrt then 4 ^ (Nat.log 2 n + 1) else 1) *
      (if p ≤ n then p ^ 2 else 1) *
      (if p ≤ L then p else 1) *
      (if L < p then p else 1) := by
  by_cases hs : p ≤ n.sqrt
  · have hsmall : p ≤ n := hs.trans (Nat.sqrt_le_self n)
    have hpl := hsmall.trans hL
    rw [if_pos hs, if_pos hsmall, if_pos hpl, if_neg (not_lt.mpr hpl), mul_one]
    exact ((height_cap (by omega : 0 < n) p).trans
      (Nat.le_mul_of_pos_right _ (pow_pos hp.pos 2))).trans (Nat.le_mul_of_pos_right _ hp.pos)
  rw [if_neg hs, one_mul]
  by_cases hm : p ≤ n
  · have hpl := hm.trans hL
    rw [if_pos hm, if_pos hpl, if_neg (not_lt.mpr hpl), mul_one, ← Nat.pow_succ]
    exact medium_cap hp (by omega)
  rw [if_neg hm, one_mul]
  by_cases ho : p ≤ L
  · rw [if_pos ho, if_neg (not_lt.mpr ho), mul_one]
    exact outer_cap hp (by omega)
  rw [if_neg ho, if_pos (by omega : L < p), one_mul]
  exact outer_cap hp (by omega)

/-- All finite-place losses are compared to a single global height.
Small places share a square-root budget, medium places cost two extra
primorial layers, and each remaining large place costs at most one label. -/
theorem normalized_upper_with_primorial {n L : ℕ} (hn : 36 ≤ n) (hL : n ≤ L) :
    normalized n ≤ 4 ^ n * primorial n ^ 2 * primorial L * ∏ p ∈ largePlaces n L, p := by
  let S := (normalized n).primeFactors
  have hpr : ∀ p ∈ S, Nat.Prime p := fun _ h => (Nat.mem_primeFactors.mp h).1
  have hz : normalized n ≠ 0 := Nat.choose_ne_zero (Nat.le_add_left _ _)
  have he : normalized n = ∏ p ∈ S, p ^ (normalized n).factorization p :=
    (Nat.factorization_prod_pow_eq_self hz).symm
  have hs : (S.filter fun p => p ≤ n.sqrt).card ≤ n.sqrt := by
    refine le_trans (card_le_card (t := Ioc 0 n.sqrt) ?_) (by simp)
    intro p hp
    obtain ⟨hp', hle⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨(hpr p hp').pos, hle⟩
  have hp (a : ℕ) : (∏ p ∈ S with p ≤ a, p) ≤ primorial a := by
    refine prime_product ?_
    intro p h
    obtain ⟨h',hle⟩ := mem_filter.mp h
    exact ⟨hpr _ h',hle⟩
  calc
    _ ≤ ∏ p ∈ S,
        (if p ≤ n.sqrt then 4 ^ (Nat.log 2 n + 1) else 1) *
        (if p ≤ n then p ^ 2 else 1) *
        (if p ≤ L then p else 1) *
        (if L < p then p else 1) := by
      conv_lhs => rw [he]
      exact prod_le_prod' fun p h => local_compare hn hL (hpr _ h)
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib,
        ← prod_filter, ← prod_filter, ← prod_filter, ← prod_filter, prod_const, prod_pow]
      refine Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul ?_ (Nat.pow_le_pow_left (hp n) 2)) (hp L))
      rw [← Nat.pow_mul]
      exact Nat.pow_le_pow_right (by decide)
        ((Nat.mul_le_mul_left _ hs).trans (sqrt_budget hn))

/-- A base-four budget retaining the exact cost of the large places. -/
theorem normalized_large_product {n L : ℕ} (hn : 36 ≤ n) (hL : n ≤ L) :
    normalized n ≤ 4 ^ (3 * n + L) * ∏ p ∈ largePlaces n L, p := by
  refine (normalized_upper_with_primorial hn hL).trans (Nat.mul_le_mul_right _ ?_)
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (primorial_le_4_pow n) 2)) (primorial_le_4_pow L)).trans ?_
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem normalized_upper {n L : ℕ} (hn : 36 ≤ n) (hL : n ≤ L) :
    normalized n ≤ 4 ^ (3 * n + L + (Nat.log 2 n + 1) * (largePlaces n L).card) := by
  refine (normalized_large_product hn hL).trans ?_
  rw [Nat.pow_add 4 (3 * n + L), Nat.pow_mul 4 (Nat.log 2 n + 1)]
  refine Nat.mul_le_mul_left _ ?_
  rw [← prod_const]
  refine prod_le_prod' fun p hp => ?_
  have h := (mem_filter.mp hp).1
  obtain ⟨hpr, hd, hnz⟩ := Nat.mem_primeFactors.mp h
  have he := hpr.factorization_pos_of_dvd hnz hd
  exact (Nat.le_self_pow he.ne' p).trans (height_cap (by omega : 0 < n) p)

/-- A lower bound on the number of large finite places in each square window. -/
theorem joint_height {n L : ℕ} (hn : 36 ≤ n) (hL : n ≤ L) :
    n * Nat.log 2 n ≤ 3 * n + L + (Nat.log 2 n + 1) * (largePlaces n L).card := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp
  calc
    _ = (2 ^ Nat.log 2 n) ^ (2 * n) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_mul]
      congr 1
      ring
    _ ≤ n ^ (2 * n) := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
    _ ≤ _ := (normalized_lower n).trans (normalized_upper hn hL)

/-- A contributing place is supported on an actual window label. -/
theorem place_has_label {n L p : ℕ} (h : p ∈ largePlaces n L) :
    ∃ m ∈ largeLabels n L, p ∣ m := by
  obtain ⟨hp, hL⟩ := mem_filter.mp h
  obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hp
  have hu : p ∣ ∏ i ∈ range (2 * n), (n ^ 2 + 1 + i) :=
    (normalized_identity n) ▸ dvd_mul_of_dvd_right hd (2 * n)!
  obtain ⟨i, hi, hpi⟩ := (hp.prime.dvd_finset_prod_iff _).mp hu
  have hi' := mem_range.mp hi
  refine ⟨n ^ 2 + 1 + i, mem_filter.mpr ⟨mem_Ioo.mpr ?_,
    p, Nat.mem_primeFactors.mpr ⟨hp, hpi, by omega⟩, hL⟩, hpi⟩
  constructor <;> nlinarith

/-- Distinct large places pivot on distinct labels: two different primes above
`n` cannot both divide a single integer below `(n+1)²`. -/
theorem places_le_labels {n L : ℕ} (hL : n ≤ L) :
    (largePlaces n L).card ≤ (largeLabels n L).card := by
  classical
  have hex : ∀ p : ℕ, ∃ m : ℕ, p ∈ largePlaces n L → m ∈ largeLabels n L ∧ p ∣ m := by
    intro p
    by_cases h : p ∈ largePlaces n L
    · obtain ⟨m, hm, hd⟩ := place_has_label h
      exact ⟨m,fun _ => ⟨hm,hd⟩⟩
    exact ⟨0,fun h' => (h h').elim⟩
  let f (p : ℕ) := Classical.choose (hex p)
  have hf (p : ℕ) (h : p ∈ largePlaces n L) : f p ∈ largeLabels n L ∧ p ∣ f p :=
    Classical.choose_spec (hex p) h
  refine card_le_card_of_injOn f (fun p h => (hf p h).1) ?_
  intro p hp q hq he
  change p ∈ largePlaces n L at hp
  change q ∈ largePlaces n L at hq
  obtain ⟨hpm,hpd⟩ := hf p hp
  have hqd := (hf q hq).2
  rw [← he] at hqd
  obtain ⟨hp',hlp⟩ := mem_filter.mp hp
  obtain ⟨hq',hlq⟩ := mem_filter.mp hq
  have hpp := (Nat.mem_primeFactors.mp hp').1
  have hqq := (Nat.mem_primeFactors.mp hq').1
  obtain ⟨hlo,hhi⟩ := mem_Ioo.mp (mem_filter.mp hpm).1
  by_contra hne
  have hc := (Nat.coprime_primes hpp hqq).mpr hne
  have hmul := Nat.le_of_dvd (by omega : 0 < f p) (hc.mul_dvd_of_dvd_of_dvd hpd hqd)
  have hh : (n + 1) ^ 2 ≤ p * q := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  exact (not_lt.mpr (hh.trans hmul)) hhi

/-- On each window the height not spent at small places must be carried
by actual labels with large prime factors. -/
theorem joint_label_bound {n L : ℕ} (hn : 36 ≤ n) (hL : n ≤ L) :
    n * Nat.log 2 n ≤ 3 * n + L + (Nat.log 2 n + 1) * (largeLabels n L).card :=
  (joint_height hn hL).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (places_le_labels hL)) _)

/-- More than `n/2` distinct large prime factors contribute. -/
theorem many_large_places {n : ℕ} (hn : 32768 ≤ n) :
    n < 2 * (largePlaces n (n * Nat.log 2 n / 4)).card := by
  have hlog : 15 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide)
    ((by decide : (2 : ℕ) ^ 15 ≤ 32768).trans hn)
  have hprod := Nat.mul_le_mul_left n hlog
  have hL : n ≤ n * Nat.log 2 n / 4 := by omega
  have h := joint_height (by omega : 36 ≤ n) hL
  by_contra hbad
  have hu := Nat.mul_le_mul_left (Nat.log 2 n + 1) (le_of_not_gt hbad)
  have hfloor := Nat.div_mul_le_self (n * Nat.log 2 n) 4
  nlinarith only [h, hu, hfloor, hprod, hn]

/-- A positive fraction of **every** square window, at a growing cutoff:
more than `n/2` labels have a prime factor exceeding `n ⌊log₂ n⌋ / 4`. -/
theorem many_large_factors {n : ℕ} (hn : 32768 ≤ n) :
    n < 2 * (largeLabels n (n * Nat.log 2 n / 4)).card := by
  have hlog : 15 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide)
    ((by decide : (2 : ℕ) ^ 15 ≤ 32768).trans hn)
  have hprod := Nat.mul_le_mul_left n hlog
  exact (many_large_places hn).trans_le
    (Nat.mul_le_mul_left 2 (places_le_labels (by omega)))

/-- Each factor above the indicated cutoff belongs to just one label. -/
theorem distinct_large_factors {n a b p : ℕ} (hn : 32768 ≤ n)
    (ha : a ∈ Ioo (n ^ 2) ((n + 1) ^ 2)) (hb : b ∈ Ioo (n ^ 2) ((n + 1) ^ 2))
    (hl : n * Nat.log 2 n / 4 < p) (hpa : p ∣ a) (hpb : p ∣ b) : a = b := by
  have hlog : 15 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide)
    ((by decide : (2 : ℕ) ^ 15 ≤ 32768).trans hn)
  have hprod := Nat.mul_le_mul_left n hlog
  have hp : 2 * n < p := by omega
  obtain ⟨ha',ha''⟩ := mem_Ioo.mp ha
  obtain ⟨hb',hb''⟩ := mem_Ioo.mp hb
  have he : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
  rcases lt_trichotomy a b with h | h | h
  · have := Nat.le_of_dvd (by omega : 0 < b - a) (Nat.dvd_sub hpb hpa)
    omega
  · exact h
  · have := Nat.le_of_dvd (by omega : 0 < a - b) (Nat.dvd_sub hpa hpb)
    omega

end Legendre.Height
