import Legendre.Density
import Legendre.Height

/-!
# Layered local losses and a majority of labels

A prime factor larger than `4^(r+1-q)` requires a cofactor at most
`4^q`, where `r = ⌊log₂ n⌋`. Instead of paying the full price of a
window label at each finite place, we charge each place on the nested
size layers that it actually reaches. A common-label count on each layer
is bounded by a quadratic sieve on the corresponding cofactor slices.

This yields more than `1.01 n` labels, out of `2n`, in every sufficiently
large square window with a prime factor exceeding `n ⌊log₂ n⌋ / 52`.
The argument is integral throughout except inside the rational sieve.
-/

namespace Legendre.Height

open Finset Nat

set_option exponentiation.threshold 1024

private lemma pair_div {a b c : ℕ} (ha : 0 < a) (hb : a < b) (hc : a < c)
    (hs : b + c = 3 * a + 1) (N : ℕ) :
    2 * a * (N / b + N / c) ≤ 3 * N := by
  have hbc : 2 * a * (b + c) ≤ 3 * (b * c) := by
    have hu : b ≤ 2 * a := by omega
    have hh := Nat.mul_le_mul_right (2 * a - b) (by omega : a + 1 ≤ b)
    have he := Nat.sub_add_cancel hu
    nlinarith only [hh, he, congrArg (fun x => a * x) he, congrArg (fun x => b * x) he,
      congrArg (fun x => b * x) hs, congrArg (fun x => a * x) hs, ha]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (ha.trans hb) (ha.trans hc))
  have hu := Nat.mul_le_mul_right c (Nat.div_mul_le_self N b)
  have hv := Nat.mul_le_mul_right b (Nat.div_mul_le_self N c)
  nlinarith only [Nat.mul_le_mul_right N hbc, Nat.mul_le_mul_left (2 * a) hu,
    Nat.mul_le_mul_left (2 * a) hv]

private lemma shell_div {a : ℕ} (ha : 0 < a) (N : ℕ) :
    4 * (∑ b ∈ Ioc a (2 * a), N / b) ≤ 3 * N := by
  let f (b : ℕ) := 3 * a + 1 - b
  have hmap (b : ℕ) (h : b ∈ Ioc a (2 * a)) : f b ∈ Ioc a (2 * a) := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    apply mem_Ioc.mpr
    dsimp [f]
    omega
  have hinv (b : ℕ) (h : b ∈ Ioc a (2 * a)) : f (f b) = b := by
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    dsimp [f]
    omega
  have he : (∑ b ∈ Ioc a (2 * a), N / f b) = ∑ b ∈ Ioc a (2 * a), N / b :=
    sum_nbij' f f hmap hmap hinv hinv (fun _ _ => rfl)
  have hsum : (∑ b ∈ Ioc a (2 * a), 2 * a * (N / b + N / f b)) ≤
      ∑ _b ∈ Ioc a (2 * a), 3 * N := by
    apply sum_le_sum
    intro b hb
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hb
    exact pair_div ha hl (mem_Ioc.mp (hmap b hb)).1 (by dsimp [f]; omega) N
  rw [← mul_sum, sum_add_distrib, he, sum_const, Nat.card_Ioc,
    show 2 * a - a = a by omega, Nat.nsmul_eq_mul] at hsum
  apply Nat.le_of_mul_le_mul_left _ ha
  nlinarith only [hsum]

private lemma total_div (N j : ℕ) :
    4 * (∑ d ∈ Ioc 0 (2 ^ j : ℕ), N / d) ≤ (3 * j + 4) * N := by
  induction j with
  | zero => simp [show Ioc (0 : ℕ) 1 = {1} by decide]
  | succ j ih =>
    rw [Nat.pow_succ', ← sum_Ioc_consecutive _ (Nat.zero_le _) (by omega : (2 : ℕ)^j ≤ 2 * 2^j)]
    have h := shell_div (by positivity : 0 < (2 : ℕ)^j) N
    nlinarith only [h, ih]

/-- The finite places occupying price layer `q` of the normalized height. -/
def highPlaces (n L q : ℕ) : Finset ℕ :=
  (largePlaces n L).filter (fun p => 4 ^ (Nat.log 2 n + 1 - q) < p)

private def slice (n d : ℕ) : Finset ℕ :=
  (Ioc (n ^ 2 / d) (n ^ 2 / d + (2 * n / d + 1))).filter Nat.Prime

private lemma member_slice {m n p : ℕ} (hm : m ∈ Ioo (n ^ 2) ((n + 1) ^ 2))
    (hpr : Nat.Prime p) (hdiv : p ∣ m) : p ∈ slice n (m / p) := by
  obtain ⟨hl, hu⟩ := mem_Ioo.mp hm
  let d := m / p
  have hd : 0 < d := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hpr.pos
  have he : p * d = m := Nat.mul_div_cancel' hdiv
  refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hd).mpr (by omega), ?_⟩, hpr⟩
  have h₁ := Nat.lt_div_mul_add (a := n ^ 2) hd
  have h₂ := Nat.lt_div_mul_add (a := 2 * n) hd
  change p ≤ n ^ 2 / d + (2 * n / d + 1)
  by_contra hb
  have hl' : n ^ 2 / d + (2 * n / d + 1) + 1 ≤ p := by omega
  nlinarith only [h₁, h₂, hu, he, Nat.mul_le_mul_right d hl']

private lemma square_cap (n : ℕ) :
    (n + 1) ^ 2 ≤ 4 ^ (Nat.log 2 n + 1) := by
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  calc
    _ ≤ (2 ^ (Nat.log 2 n + 1)) ^ 2 := Nat.pow_le_pow_left h 2
    _ = _ := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]

private lemma cover_layer (n L q : ℕ) :
    highPlaces n L q ⊆ (Ioc 0 (4 ^ q : ℕ)).biUnion (slice n) := by
  intro p hp
  obtain ⟨hp',hlarge⟩ := mem_filter.mp hp
  have hpr := (Nat.mem_primeFactors.mp (mem_filter.mp hp').1).1
  obtain ⟨m,hm,hpm⟩ := place_has_label hp'
  have hwindow := (mem_filter.mp hm).1
  obtain ⟨hlo,hhi⟩ := mem_Ioo.mp hwindow
  refine mem_biUnion.mpr ⟨m / p, mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hpm)
    hpr.pos, ?_⟩, member_slice hwindow hpr hpm⟩
  have he : 4 ^ (Nat.log 2 n + 1) ≤ 4 ^ q * 4 ^ (Nat.log 2 n + 1 - q) := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlo' := he.trans (Nat.mul_le_mul_left _ hlarge.le)
  exact (Nat.div_lt_iff_lt_mul hpr.pos).mpr
    ((hhi.trans_le (square_cap n)).trans_le hlo') |>.le

private lemma slice_upper {n d k : ℕ} (hk : 10 ≤ k) (hd : 0 < d)
    (h : 4 ^ (k + 1) * d ≤ n) :
    k * (slice n d).card ≤ 2 * (2 * n / d + 1) := by
  have hp : (2 : ℕ) ^ k ≤ 4 ^ (k + 1) :=
    (Nat.pow_le_pow_left (by decide : 2 ≤ 4) k).trans
      (Nat.pow_le_pow_right (by decide) (by omega))
  have hx : 2 ^ k ≤ n ^ 2 / d :=
    (Nat.le_div_iff_mul_le hd).mpr (((Nat.mul_le_mul_right d hp).trans h).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) n))
  have hH : 4 ^ (k + 1) ≤ 2 * n / d + 1 :=
    (Nat.le_div_iff_mul_le hd).mpr (h.trans (by omega : n ≤ 2 * n)) |>.trans (by omega)
  exact Legendre.Density.short_interval_upper hk hx hH

/-- Bounding the number of large finite places on one height layer,
uniformly in the prime cutoff `L`. -/
theorem layer_sieve {n q k : ℕ} (L : ℕ) (hk : 10 ≤ k) (h : 4 ^ (k + 1 + q) ≤ n) :
    k * (highPlaces n L q).card ≤ (6 * q + 6) * n := by
  rw [Nat.pow_add] at h
  have hsize : 4 ^ q ≤ n := (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4 ^ (k + 1))).trans h
  have hrecip := total_div (2 * n) (2 * q)
  rw [Nat.pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] at hrecip
  calc
    _ ≤ k * ∑ d ∈ Ioc 0 (4 ^ q : ℕ), (slice n d).card :=
      Nat.mul_le_mul_left _ ((card_le_card (cover_layer n L q)).trans card_biUnion_le)
    _ ≤ ∑ d ∈ Ioc 0 (4 ^ q : ℕ), 2 * (2 * n / d + 1) := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hd
      exact slice_upper hk hl ((Nat.mul_le_mul_left _ hu).trans h)
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, sum_const, Nat.card_Ioc, Nat.sub_zero, Nat.nsmul_eq_mul]
      nlinarith only [hrecip, hsize]

/-- Joint bound for all the nested layers, retaining the triangular saving
from the average layer depth. -/
theorem layered_sieve {n t k : ℕ} (L : ℕ) (hk : 10 ≤ k) (h : 4 ^ (k + 1 + t) ≤ n) :
    2 * k * (∑ q ∈ Ioc 0 t, (highPlaces n L q).card) ≤ (6 * t ^ 2 + 18 * t) * n := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _)]
    have hi := ih ((Nat.pow_le_pow_right (by decide : 0 < 4)
      (by omega : k + 1 + t ≤ k + 1 + (t + 1))).trans h)
    have hq := layer_sieve (q := t + 1) L hk h
    nlinarith only [hi,hq]

private def layerPrice (n t p : ℕ) :=
  Nat.log 2 n + 1 - t +
    ∑ q ∈ Ioc 0 t, if 4 ^ (Nat.log 2 n + 1 - q) < p then 1 else 0

private lemma price_covers {n t L p : ℕ} (ht : t ≤ Nat.log 2 n + 1)
    (hp : p ∈ largePlaces n L) : p ≤ 4 ^ layerPrice n t p := by
  induction t with
  | zero =>
    obtain ⟨m, hm, hd⟩ := place_has_label hp
    obtain ⟨hl,hu⟩ := mem_Ioo.mp (mem_filter.mp hm).1
    have := (Nat.le_of_dvd (by omega : 0 < m) hd).trans (hu.le.trans (square_cap n))
    simpa [layerPrice] using this
  | succ t ih =>
    by_cases h : 4 ^ (Nat.log 2 n + 1 - (t + 1)) < p
    · have he : layerPrice n (t + 1) p = layerPrice n t p := by
        unfold layerPrice
        rw [sum_Ioc_succ_top (Nat.zero_le _), ite_eq_left h]
        omega
      rw [he]
      exact ih (by omega)
    exact (le_of_not_gt h).trans (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_right _ _))

private lemma price_sum (n L t : ℕ) :
    (∑ p ∈ largePlaces n L, layerPrice n t p) =
      (Nat.log 2 n + 1 - t) * (largePlaces n L).card +
        ∑ q ∈ Ioc 0 t, (highPlaces n L q).card := by
  unfold layerPrice highPlaces
  rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, Nat.mul_comm, sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => (card_filter _ _).symm

/-- An integral comparison keeping the loss of each shared label on the
size layers that it actually reaches. -/
theorem layered_height {n L t : ℕ} (hn : 36 ≤ n) (hL : n ≤ L) (ht : t ≤ Nat.log 2 n + 1) :
    n * Nat.log 2 n ≤ 3 * n + L + (Nat.log 2 n + 1 - t) * (largePlaces n L).card +
      ∑ q ∈ Ioc 0 t, (highPlaces n L q).card := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp
  calc
    _ = (2 ^ Nat.log 2 n) ^ (2 * n) := by
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul, ← Nat.pow_mul]
      congr 1
      ring
    _ ≤ n ^ (2 * n) := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
    _ ≤ 4 ^ (3 * n + L) * ∏ p ∈ largePlaces n L, p :=
      (normalized_lower n).trans (normalized_large_product hn hL)
    _ ≤ 4 ^ (3 * n + L) * ∏ p ∈ largePlaces n L, 4 ^ layerPrice n t p :=
      Nat.mul_le_mul_left _ (prod_le_prod fun _ hp => price_covers ht hp)
    _ = _ := by
      rw [prod_pow_eq_pow_sum, price_sum, ← Nat.pow_add]
      simp only [Nat.add_assoc]

private lemma combined {n L t r A B : ℕ} (hn : 0 < n) (ht : 64 ≤ t)
    (hr : r < 16 * (t + 1)) (htr : t ≤ r + 1) (hL : 52 * L ≤ n * r)
    (hprice : n * r ≤ 3 * n + L + (r + 1 - t) * A + B)
    (hs : 27 * B ≤ (12 * t + 36) * n) :
    101 * n < 100 * A := by
  by_contra hb
  have ha := Nat.mul_le_mul_left (r + 1 - t) (le_of_not_gt hb)
  have he := congrArg (fun z => z * n) (Nat.sub_add_cancel htr)
  have hu := Nat.mul_le_mul_right n (show r + 1 ≤ 16 * (t + 1) by omega)
  have hv := Nat.mul_le_mul_right n ht
  nlinarith only [hn, hL, hprice, hs, ha, he, hu, hv]

/-- Every sufficiently large window has more than `1.01 n` distinct prime
factors above `n ⌊log₂ n⌋ / 52`, across its `2n` consecutive integers. -/
theorem majority_large_places {n : ℕ} (hn : 2 ^ 1024 ≤ n) :
    101 * n < 100 * (largePlaces n (n * Nat.log 2 n / 52)).card := by
  let r := Nat.log 2 n
  let L := n * r / 52
  let t := r / 16
  let k := 7 * t - 1
  let B := ∑ q ∈ Ioc 0 t, (highPlaces n L q).card
  have hr : 1024 ≤ r := Nat.le_log_of_pow_le (by decide) hn
  have hn36 : 36 ≤ n := (show 36 ≤ (2 : ℕ) ^ 6 by decide).trans
    ((Nat.pow_le_pow_right (by decide) (by decide : 6 ≤ 1024)).trans hn)
  clear hn
  have ht : 64 ≤ t := by dsimp [t]; omega
  have ht' : 16 * t ≤ r := by dsimp [t]; omega
  have htr : t ≤ r + 1 := by omega
  have hL : n ≤ L := by
    have := Nat.mul_le_mul_left n hr
    dsimp [L]
    omega
  have hk : 10 ≤ k := by dsimp [k]; omega
  have hbound : 4 ^ (k + 1 + t) ≤ n := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← Nat.pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by dsimp [k]; omega : 2 * (k + 1 + t) ≤ r)).trans
      (Nat.pow_log_le_self _ (by omega))
  have hs : 27 * B ≤ (12 * t + 36) * n := by
    have ht2 : 27 * t ≤ 4 * k := by dsimp [k]; omega
    have h := Nat.mul_le_mul_right B ht2
    have hb := layered_sieve L hk hbound
    change 2*k*B ≤ _ at hb
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < t)
    nlinarith only [h,hb]
  exact combined (by omega) ht (by dsimp [t]; omega) htr (Nat.mul_div_le _ _)
    (layered_height (by omega : 36 ≤ n) hL htr) hs

/-- **Strict majority in each window.** Over 50.5% of the `2n` labels have
a prime factor larger than `n ⌊log₂ n⌋ / 52`. These need not be prime labels. -/
theorem majority_large_factors {n : ℕ} (hn : 2 ^ 1024 ≤ n) :
    101 * n < 100 * (largeLabels n (n * Nat.log 2 n / 52)).card := by
  have hr : 1024 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have hprod := Nat.mul_le_mul_left n hr
  have hmaj := majority_large_places hn
  clear hn
  exact hmaj.trans_le
    (Nat.mul_le_mul_left 100 (places_le_labels (by omega)))

/-- Starting labels for two large-factor labels at prescribed separation. -/
def largeFactorPairs (n h : ℕ) :=
  let S := largeLabels n (n * Nat.log 2 n / 52)
  S.filter (fun m => m + h ∈ S)

/-- For every prescribed shift at most `n/100`, more than `n/100` pairs
with that shift have both labels in the large-factor set, in the same window. -/
theorem many_large_factor_pairs {n h : ℕ} (hn : 2 ^ 1024 ≤ n) (hh : 100 * h ≤ n) :
    n < 100 * (largeFactorPairs n h).card := by
  let S := largeLabels n (n * Nat.log 2 n / 52)
  let f (m : ℕ) := m + h
  have hi : Function.Injective f := by
    intro a b hab
    dsimp [f] at hab
    omega
  have hs : ∀ m ∈ S, n ^ 2 < m ∧ m < (n + 1) ^ 2 :=
    fun m hm => mem_Ioo.mp (mem_filter.mp hm).1
  have hu : (S ∪ S.image f).card ≤ 2 * n + h := by
    have hu' : S ∪ S.image f ⊆ Ioo (n ^ 2) ((n + 1) ^ 2 + h) := by
      intro m hm
      apply mem_Ioo.mpr
      rcases mem_union.mp hm with hm | hm
      · obtain ⟨hl,hr⟩ := hs _ hm
        omega
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
      obtain ⟨hl,hr⟩ := hs _ hb
      dsimp [f]
      omega
    refine (card_le_card hu').trans ?_
    have he : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    rw [Nat.card_Ioo, he]
    omega
  have heq : S ∩ S.image f = (largeFactorPairs n h).image f := by
    ext m
    constructor
    · intro hm
      obtain ⟨hm,hm'⟩ := mem_inter.mp hm
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hm'
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,hm⟩,rfl⟩
    · intro hm
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
      obtain ⟨hb,hf⟩ := mem_filter.mp hb
      exact mem_inter.mpr ⟨hf,mem_image.mpr ⟨b,hb,rfl⟩⟩
  have hcard := card_union_add_card_inter S (S.image f)
  rw [heq, card_image_of_injective _ hi, card_image_of_injective _ hi] at hcard
  have hmaj : 101 * n < 100 * S.card := majority_large_factors hn
  omega

/-- For nonzero separation, the two large-factor witnesses are distinct.
The linear relation uses the two actual labels in the same window. -/
theorem witnesses_for_pair {n h m : ℕ} (hn : 2 ^ 1024 ≤ n) (hh : 0 < h)
    (hm : m ∈ largeFactorPairs n h) :
    ∃ p q a b : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≠ q ∧
      n * Nat.log 2 n / 52 < p ∧ n * Nat.log 2 n / 52 < q ∧
      n ^ 2 < p * a ∧ p * a = m ∧ p * a + h = q * b ∧ q * b < (n + 1) ^ 2 := by
  obtain ⟨hl,hu⟩ := mem_filter.mp hm
  obtain ⟨hml,p,hp,hpl⟩ := mem_filter.mp hl
  obtain ⟨hmu,q,hq,hql⟩ := mem_filter.mp hu
  obtain ⟨hpr,hpd,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨hqr,hqd,_⟩ := Nat.mem_primeFactors.mp hq
  have hlo := (mem_Ioo.mp hml).1
  have hhi := (mem_Ioo.mp hmu).2
  have hne : p ≠ q := by
    rintro rfl
    have hr : 1024 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
    have hprod := Nat.mul_le_mul_left n hr
    have hpd' := Nat.dvd_sub hqd hpd
    rw [Nat.add_sub_cancel_left] at hpd'
    have hle := Nat.le_of_dvd hh hpd'
    have he : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega
  refine ⟨p,q,m / p,(m + h) / q,hpr,hqr,hne,hpl,hql,?_⟩
  rw [Nat.mul_div_cancel' hpd, Nat.mul_div_cancel' hqd]
  exact ⟨hlo,rfl,rfl,hhi⟩

end Legendre.Height
