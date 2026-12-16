import Legendre.Sharp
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
A charge below the five-factor threshold gives at most four factors.
-/

namespace Legendre.Four

open Finset Rough Repeated OddLoss WeightedLabels WeightedShell

def pool (n k : ℕ) := sift (through (2^k)) (n^2) (n^2 + 2*n)
def main (n k : ℕ) : ℚ := 2*n * density (through (2^k))
def lowerOK (n k : ℕ) (L : ℚ) := L * main n k ≤ (clean n (2^k)).card
def upperOK (n k b : ℕ) (U : ℚ) := ∀ p ∈ shell k b,
  (((clean n (2^k)).filter (p ∣ ·)).card : ℚ) ≤ U * main n k / p
def good (n k : ℕ) : Prop := ∃ m ∈ clean n (2^k), m.primeFactorsList.length ≤ 4

theorem main_pos {n : ℕ} (hn : 0 < n) (k : ℕ) : 0 < main n k :=
  mul_pos (by positivity) (density_pos (fun _ hp => (mem_filter.mp hp).2))

def feeOK (n k b : ℕ) (D : ℚ) : Prop :=
  ((∑ m ∈ clean n (2^k), loss k b m : ℕ) : ℚ) ≤ D * main n k

theorem total_fee {n k b : ℕ} {U : ℚ} (h : upperOK n k b U) :
    ((∑ m ∈ clean n (2^k), loss k b m : ℕ) : ℚ) ≤ U * main n k * budget (shell k b) b := by
  rw [incidence, budget, Nat.cast_sum, mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_right (h p hp) (Nat.cast_nonneg _)).trans_eq ?_
  ring

/-- Existence from a calibrated mass, upper factor count and charge. -/
theorem select {n k b R : ℕ} {L D : ℚ}
    (hn : 0 < n) (hr : (n+1)^2 ≤ 2^R) (hl : lowerOK n k L)
    (h4 : feeOK n k b D)
    (hr' : R ≤ 5*b) (hs : D < L*(5*b - (R:ℚ))) : good n k := by
  by_contra h
  have high : ∀ m ∈ clean n (2^k), 5*b ≤ loss k b m + R := by
    intro m hm
    obtain ⟨hm1,hm2⟩ := mem_filter.mp hm
    obtain ⟨hi,havoid⟩ := mem_filter.mp hm1
    have hmle : m ≤ 2^R := (mem_Ioc.mp hi).2.trans
      ((by nlinarith : n^2 + 2*n ≤ (n+1)^2).trans hr)
    have hbad : 5 ≤ m.primeFactorsList.length :=
      lt_of_not_ge (fun he => h ⟨m,hm,he⟩)
    exact bad_cost hm2 havoid hmle hbad
  have h1 := sum_le_sum high
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h1
  have h2 : ((clean n (2^k)).card:ℚ)*(5*b) ≤
      ((∑ m ∈ clean n (2^k), loss k b m : ℕ) : ℚ) + (clean n (2^k)).card * (R:ℚ) := by
    exact_mod_cast h1
  have h3 := main_pos hn k
  unfold feeOK at h4
  have hr0 : (R:ℚ) ≤ 5*b := by exact_mod_cast hr'
  unfold lowerOK at hl
  linarith only [h2,h4,mul_lt_mul_of_pos_right hs h3,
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

end Legendre.Four

/-!
# Parent and cofactor intervals for the weighted square sieve

Each dyadic estimate uses the same reference width before and after
dividing the endpoints. This keeps both floor errors inside one unit.
-/
namespace Legendre.Four

open Finset Rough Repeated WeightedLabels

/-- An error guarantee at every reference width at least `2^d`. -/
def estimate (k d : ℕ) (η : ℚ) : Prop :=
  ∀ (a b : ℕ) (x : ℚ), aligned a b x → 2^d ≤ x →
    error (through (2^k)) a b x ≤ η*x*density (through (2^k))

theorem crude {k r d : ℕ} {η V : ℚ}
    (hr : (through (2^k)).card ≤ r) (hV : V ≤ (2:ℚ)^k * density (through (2^k)))
    (hη : 0 ≤ η) (h : (2:ℚ)^r * 2^k ≤ η*2^d*V) : estimate k d η := by
  intro a b x ha hx
  have hp : primes (through (2^k)) := fun _ h => (mem_filter.mp h).2
  have h1 := (error_crude hp ha).trans (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hr)
  have h2 := h.trans (mul_le_mul_of_nonneg_left hV (by positivity))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℚ)^k)
  calc
    _ ≤ 2^r * (2:ℚ)^k := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ η * 2^d * ((2:ℚ)^k * density (through (2^k))) := h2
    _ = η * 2^d * density (through (2^k)) * (2:ℚ)^k := by ring
    _ ≤ _ := by
      have := density_pos hp
      gcongr

theorem geometric {k d t : ℕ} {η : ℚ} (hk : 5 ≤ k)
    (hd : Sharp.budget k+k*t ≤ d) (hη : (11:ℚ)/4 ≤ ((6:ℚ)/5)^(5*t)*η) : estimate k d η := by
  intro a b x ha hx
  have hx' := (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) hd).trans hx
  have hS : ∀ p ∈ through (2^k), Nat.Prime p ∧ p ≤ 2^k := fun _ h =>
    ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  have h1 := Sharp.sift_geometric_exact hk t a b x ha hx' _ hS
  have hx0 : 0 ≤ x := (by positivity : 0 ≤ (2:ℚ)^d).trans hx
  have hp := density_pos (S := through (2^k)) (fun p h => (hS p h).1)
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℚ) < (6/5)^(5*t))
  refine h1.trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη hx0) hp.le

theorem parent {n k t d : ℕ} {η : ℚ} (hn : 2^t ≤ n) (hd : d ≤ t+1)
    (h : estimate k d η) : (1-η)*main n k ≤ (pool n k).card := by
  have hx : (2:ℚ)^d ≤ 2*n := by
    have h1 : 2^d ≤ 2*n := (Nat.pow_le_pow_right (by decide : 0 < 2) hd).trans
      (by rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left _ hn)
    exact_mod_cast h1
  have h1 := h _ _ _ (aligned_square n) hx
  rw [error,abs_le] at h1
  unfold pool main
  linarith only [h1.1]

theorem children {n k b t d : ℕ} {U : ℚ} (hn : 2^t ≤ n) (hd : d+b ≤ t+1)
    (h : estimate k d (U-1)) : upperOK n k b U := by
  intro p hp
  have hp0 := (mem_filter.mp hp).2.pos
  have hp1 := (mem_Ioc.mp (mem_filter.mp hp).1).2
  have hx : (2:ℚ)^d ≤ 2*n/p := by
    apply (le_div_iff₀ (by positivity : 0 < (p:ℚ))).mpr
    have h1 : 2^d * p ≤ 2*n := calc
      _ ≤ 2^d * 2^b := Nat.mul_le_mul_left _ hp1
      _ = 2^(d+b) := (pow_add _ _ _).symm
      _ ≤ 2^(t+1) := Nat.pow_le_pow_right (by decide) hd
      _ ≤ 2*n := by rw [pow_succ,mul_comm]; exact Nat.mul_le_mul_left _ hn
    exact_mod_cast h1
  have h1 := h _ _ _ (aligned_div (aligned_square n) hp0) hx
  rw [error,abs_le] at h1
  have h2 : (((clean n (2^k)).filter (p ∣ ·)).card:ℚ) ≤
      (sift (through (2^k)) (n^2/p) ((n^2+2*n)/p)).card := by
    have hs : clean n (2^k) ⊆ sift (through (2^k)) (n^2) (n^2+2*n) :=
      filter_subset _ _
    exact_mod_cast (card_le_card (filter_subset_filter (p ∣ ·) hs)).trans
      (quotient_card hp0)
  unfold main
  simp only [div_eq_mul_inv] at h1 ⊢
  linarith only [h1.2,h2]


/-- Common comparison between a dyadic block of indices and the fee. -/
theorem finish {n t k b : ℕ} {V L D : ℚ}
    (hn : 2^t ≤ n) (hu : n < 2^(t+1)) (hk : 1 ≤ k)
    (ht : 4+3*k ≤ t) (hV : V ≤ (2:ℚ)^k * density (through (2^k)))
    (hl : L ≤ 1 - 1/256) (hg : 25 ≤ 32*V*(1-1/256-L))
    (hp : (1-1/256)*main n k ≤ (pool n k).card)
    (hfee : feeOK n k b D) (hr : 2*(t+1) ≤ 5*b)
    (hs : D < L*(5*(b:ℚ)-2*(t+1))) : good n k := by
  have hn0 := lt_of_lt_of_le (by positivity : 0 < 2^t) hn
  have hsize : 16*(2^k)^3 ≤ n := by
    refine le_trans ?_ ((Nat.pow_le_pow_right (by decide : 0 < 2) ht).trans hn)
    rw [pow_add, mul_comm 3, pow_mul]
    exact le_rfl
  have hclean := to_clean hk hsize hV hp hl hg
  have hr' : (n+1)^2 ≤ 2^(2*(t+1)) := by
    rw [mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left hu 2
  exact select hn0 hr' hclean hfee hr (by push_cast; exact hs)

end Legendre.Four
