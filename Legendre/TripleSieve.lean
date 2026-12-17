import Legendre.WeightedLabels

/-!
# Parity discount on the repeated-prime layer
Using the common cofactor projection above n/z and only odd bases
below n/z saves a factor two in the main loss term.
-/
namespace Legendre.OddLoss
open Finset Legendre.Rough Legendre.Repeated

private def oddHits (n t u : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ico t u).sigma fun e => Ioc (n^2 / (2*e+1)^2) ((n^2 + 2*n)/(2*e+1)^2)

private def label (a : Σ _ : ℕ, ℕ) := a.2 * (2*a.1+1)^2

private theorem telescoping (n e : ℕ) (he : 0 < e) :
    2*n/(2*e+1)^2 + n/(2*(e+1)) ≤ n/(2*e) := by
  have h : 2*n/(2*e+1)^2 * e ≤ n/(2*(e+1)) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*(e+1))).mpr
    nlinarith [Nat.div_mul_le_self (2*n) ((2*e+1)^2), Nat.zero_le (2*n/(2*e+1)^2)]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*e)).mpr
  nlinarith [Nat.div_mul_le_self n (2*(e+1))]

private theorem odd_card {n t u : ℕ} (ht : 0 < t) (hu : t ≤ u) :
    (oddHits n t u).card + n/(2*u) ≤ u - t + n/(2*t) := by
  induction u,hu using Nat.le_induction with
  | base => simp [oddHits]
  | succ u hu ih =>
    have e : Ico t (u+1) = insert u (Ico t u) := by
      ext d
      simp only [mem_Ico, mem_insert]
      omega
    rw [oddHits, card_sigma, e, sum_insert (by simp), Nat.card_Ioc]
    rw [oddHits, card_sigma] at ih
    rw [Nat.add_div (by positivity : 0 < (2*u+1)^2)]
    have h := telescoping n u (by omega)
    have hpos := Nat.zero_le (2*n / (2*u+1)^2)
    split <;> omega

private theorem cover {z : ℕ} (hz : 2 ≤ z) (n : ℕ) :
    sift (through z) (n^2) (n^2 + 2*n) ⊆ clean n z ∪
      (hits n (n/z) n).image reconstruct ∪
      (oddHits n (z/2) ((n/z+1)/2)).image label := by
  intro m hm
  rcases mem_union.mp (lost_covered n z hm) with h|h
  · exact mem_union_left _ (mem_union_left _ h)
  obtain ⟨⟨d,r⟩,hd,he⟩ := mem_image.mp h
  obtain ⟨lo,hi,h1,h2⟩ := mem_hits.mp hd
  by_cases hu : n/z < d
  · exact mem_union_left _ (mem_union_right _ (mem_image.mpr
      ⟨⟨d,r⟩,mem_hits.mpr ⟨hu,hi,h1,h2⟩,he⟩))
  have ho : ¬2 ∣ d := by
    intro h
    have h2 : 2 ∈ through z :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨by decide,hz⟩,Nat.prime_two⟩
    apply (mem_filter.mp hm).2 2 h2
    rw [← he]
    exact dvd_mul_of_dvd_right (dvd_pow h (by decide : 2 ≠ 0)) r
  have he' : d = 2*(d/2)+1 := by omega
  refine mem_union_right _ (mem_image.mpr ⟨⟨d/2,r⟩,?_,?_⟩)
  · rw [oddHits, mem_sigma, mem_Ico, mem_Ioc]
    change (z/2 ≤ d/2 ∧ d/2 < (n/z+1)/2) ∧ n^2 / (2*(d/2)+1)^2 < r ∧
      r ≤ (n^2+2*n)/(2*(d/2)+1)^2
    rw [← he']
    have hpos : 0 < d := by omega
    exact ⟨by omega, (Nat.div_lt_iff_lt_mul (by positivity)).mpr h1,
      (Nat.le_div_iff_mul_le (by positivity)).mpr h2⟩
  · change r * (2*(d/2)+1)^2 = m
    rw [← he']
    exact he

/-- Count bound for all square windows once the prime 2 has been sifted. -/
theorem clean_loss {z : ℕ} (hz : 2 ≤ z) (he : 2 ∣ z) (n : ℕ) :
    2*z*(sift (through z) (n^2) (n^2+2*n)).card ≤
    2*z*(clean n z).card + 3*n + 2*z^3 := by
  have h1 := (card_le_card (cover hz n)).trans (card_union_le _ _)
  have h2 := card_union_le (clean n z) ((hits n (n/z) n).image reconstruct)
  have h3 := (card_image_le (s := hits n (n/z) n) (f := reconstruct)).trans (large_card
    (by omega : 0 < z) n)
  have h4 := card_image_le (s := oddHits n (z/2) ((n/z+1)/2)) (f := label)
  have h5 : 2 * (oddHits n (z/2) ((n/z+1)/2)).card ≤ 3*(n/z) := by
    by_cases h : z/2 ≤ (n/z+1)/2
    · have h6 := odd_card (n := n) (by omega : 0 < z/2) h
      rw [Nat.mul_div_cancel' he] at h6
      have hh := Nat.zero_le (n / (2*((n/z+1)/2)))
      omega
    · have he' : Ico (z/2) ((n/z+1)/2) = ∅ := Ico_eq_empty_of_le (by omega)
      simp [oddHits,he']
  have h6 : 2*(sift (through z) (n^2) (n^2+2*n)).card ≤
      2*(clean n z).card + 3*(n/z) + 2*z^2 := by omega
  nlinarith only [Nat.mul_le_mul_left z h6,Nat.mul_div_le n z]

end Legendre.OddLoss

/-!
# Weighted selection of an almost-prime

We bound the total logarithmic charge over all squarefree sifted labels.
The final comparison excludes all labels with more than three factors.
-/

namespace Legendre.Triple

open Finset Rough Repeated OddLoss WeightedLabels WeightedShell

def pool (n k : ℕ) := sift (through (2^k)) (n^2) (n^2 + 2*n)
def main (n k : ℕ) : ℚ := 2*n * density (through (2^k))
def lowerOK (n k : ℕ) (L : ℚ) := L * main n k ≤ (clean n (2^k)).card

theorem main_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < main n k :=
  mul_pos (by positivity) (density_pos (fun _ hp => (mem_filter.mp hp).2))

def feeOK (n k b : ℕ) (D : ℚ) : Prop :=
  ((∑ m ∈ clean n (2^k), loss k b m : ℕ) : ℚ) ≤ D * main n k

/-- Existence from a calibrated mass, upper factor count and charge. -/
theorem select {n k b R r : ℕ} {L D : ℚ}
    (hn : 0 < n) (hr : (n+1)^2 ≤ 2^R) (hl : lowerOK n k L)
    (hbill : feeOK n k b D)
    (hr' : R ≤ (r+1)*b) (hs : D < L*(((r:ℚ)+1)*b - (R:ℚ))) :
    ∃ m ∈ clean n (2^k), m.primeFactorsList.length ≤ r := by
  by_contra h
  have high : ∀ m ∈ clean n (2^k), (r+1)*b ≤ loss k b m + R := by
    intro m hm
    obtain ⟨hm1,hm2⟩ := mem_filter.mp hm
    obtain ⟨hi,havoid⟩ := mem_filter.mp hm1
    have hmle : m ≤ 2^R := (mem_Ioc.mp hi).2.trans
      ((by nlinarith : n^2 + 2*n ≤ (n+1)^2).trans hr)
    have hbad : r+1 ≤ m.primeFactorsList.length :=
      lt_of_not_ge (fun he => h ⟨m,hm,he⟩)
    exact bad_cost hm2 havoid hmle hbad
  have h1 := sum_le_sum high
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h1
  have h2 : ((clean n (2^k)).card:ℚ)*(((r:ℚ)+1)*b) ≤
      ((∑ m ∈ clean n (2^k), loss k b m : ℕ) : ℚ) + (clean n (2^k)).card * (R:ℚ) := by
    exact_mod_cast h1
  have h3 := main_pos hn k
  unfold feeOK at hbill
  have hr0 : (R:ℚ) ≤ ((r:ℚ)+1)*b := by exact_mod_cast hr'
  unfold lowerOK at hl
  linarith only [h2,hbill,mul_lt_mul_of_pos_right hs h3,
    mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hr0)]

/-- Remove the repeated-prime losses from a lower sieve bound. -/
theorem to_clean {n k : ℕ} {L V δ : ℚ} (hk : 1 ≤ k)
    (hn : 16*(2^k)^3 ≤ n) (hV : V ≤ (2:ℚ)^k * density (through (2^k)))
    (hp : (1-δ)*main n k ≤ (pool n k).card)
    (hd : L ≤ 1 - δ) (hg : 25 ≤ 32*V*(1-δ-L)) :
    lowerOK n k L := by
  have hz : 2 ≤ 2^k := Nat.le_pow hk
  have he : 2 ∣ 2^k := dvd_pow_self _ (by omega)
  have h := clean_loss hz he n
  have h1 : (2:ℚ) * 2^k * (pool n k).card ≤ 2*2^k * ((clean n (2^k)).card:ℚ)
      + 3*n + 2*((2:ℚ)^k)^3 := by unfold pool; exact_mod_cast h
  have h2 : 16*((2:ℚ)^k)^3 ≤ n := by exact_mod_cast hn
  have h3 := hg.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hV (by norm_num : (0:ℚ) ≤ 32)) (sub_nonneg.mpr hd))
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg n)
  have h5 := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * (2:ℚ)^k)
  unfold lowerOK main at *
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(2:ℚ)^k)
  linarith only [h1,h2,h4,h5]

end Legendre.Triple
