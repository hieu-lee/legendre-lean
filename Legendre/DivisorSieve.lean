import Legendre.Aggregate
import Legendre.LinearSieve

/-!
# An aggregate linear sieve with absolute divisor remainder

For a fixed outer slice, sum the signed floor errors over the entire
slice first. Take absolute values only in the cofactor divisor. At a
sieve split the child divisors are disjoint: precisely one side carries
the new prime. Thus this recursion incurs no multiplicity loss.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough

private def labels (D d : ℕ) (S : Finset ℕ) :=
  (Icc 1 (D/d)).filter fun m => m.primeFactorsList.toFinset ⊆ S

private def expense (D : ℕ) (R : ℕ → ℚ) (d : ℕ) (S : Finset ℕ) : ℚ :=
  ∑ m ∈ labels D d S, |R (d*m)|

private theorem disjoint_children (D d : ℕ) {S : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hf : p ∉ S) :
    Disjoint (labels D d S) ((labels D (d*p) S).image (p * ·)) := by
  refine disjoint_left.mpr ?_
  intro m hm hm'
  obtain ⟨hl,hh⟩ := mem_filter.mp hm
  obtain ⟨t,_,rfl⟩ := mem_image.mp hm'
  exact hf (hh (List.mem_toFinset.mpr ((Nat.mem_primeFactorsList
    (Nat.ne_of_gt (mem_Icc.mp hl).1)).mpr ⟨hp,dvd_mul_right _ _⟩)))

private theorem labels_union (D d : ℕ) (S : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    labels D d S ∪ (labels D (d*p) S).image (p * ·) ⊆ labels D d (insert p S) := by
  intro m hm
  rcases mem_union.mp hm with hm|hm
  · obtain ⟨hi,h⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hi,h.trans (subset_insert _ _)⟩
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hm
    obtain ⟨hi,h⟩ := mem_filter.mp ht
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    rw [← Nat.div_div_eq_div_mul,Nat.le_div_iff_mul_le hp.pos,mul_comm] at hu
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hl,hu⟩, ?_⟩
    intro q hq
    have hprime := Nat.prime_of_mem_primeFactorsList (List.mem_toFinset.mp hq)
    have hd := Nat.dvd_of_mem_primeFactorsList (List.mem_toFinset.mp hq)
    rcases hprime.dvd_mul.mp hd with hq|hq
    · exact mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hprime hp).mp hq))
    · exact mem_insert_of_mem (h (List.mem_toFinset.mpr ((Nat.mem_primeFactorsList
        (Nat.ne_of_gt hl)).mpr ⟨hprime,hq⟩)))

private theorem separate (D : ℕ) (R : ℕ → ℚ) (d : ℕ) {S : Finset ℕ}
    {p : ℕ} (hp : p.Prime) (hf : p ∉ S) :
    expense D R d S + expense D R (d*p) S ≤ expense D R d (insert p S) := by
  have he : expense D R (d*p) S =
      ∑ m ∈ (labels D (d*p) S).image (p * ·), |R (d*m)| := by
    rw [sum_image]
    · simp only [expense,mul_assoc]
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [he,expense,expense,← sum_union (disjoint_children D d hp hf)]
  exact sum_le_sum_of_subset_of_nonneg (labels_union D d S hp) (fun _ _ _ => abs_nonneg _)

private def charges (n : ℕ) (P : Finset ℕ) (w : ℕ → ℚ) (d : ℕ) :=
  B n P w d ∅ - X n P w / d

private def bundle (n : ℕ) (P : Finset ℕ) (w : ℕ → ℚ) (D : ℕ)
    (hw : ∀ p ∈ P, 0 ≤ w p) : Family where
  mass := X n P w
  budget := D
  count := B n P w
  loss := expense D (charges n P w)
  mass_nonneg := mul_nonneg (by positivity)
    (sum_nonneg (fun p hp => div_nonneg (hw p hp) (Nat.cast_nonneg _)))
  count_nonneg _ _ := sum_nonneg (fun p hp => mul_nonneg (hw p hp) (Nat.cast_nonneg _))
  loss_nonneg _ _ := sum_nonneg (fun _ _ => abs_nonneg _)
  split d S hS p hp hf := by
    unfold B
    rw [← sum_add_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [← mul_add,← Nat.cast_add,← mul_assoc r d p,
      ← Nat.div_div_eq_div_mul _ (r*d) p,← Nat.div_div_eq_div_mul _ (r*d) p,
      sift_insert hS hp hf]
  separate d _ _ _ hp hf := separate _ _ d hp hf

private theorem exact_seed (n : ℕ) (P : Finset ℕ) (w : ℕ → ℚ) (D : ℕ)
    (hw : ∀ p ∈ P, 0 ≤ w p) {d : ℕ} (hd : 0 < d) {S : Finset ℕ} (hS : primes S)
    (hprod : d * (∏ p ∈ S, p) ≤ D) :
    let F := bundle n P w D hw
    |F.count d S - F.mass/d * density S| ≤ F.loss d S := by
  intro F
  induction S using Finset.induction_on generalizing d with
  | empty =>
    have h₁ : 1 ∈ labels D d ∅ := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le hd).mpr ?_⟩, ?_⟩
      · simpa only [prod_empty,mul_one,one_mul] using hprod
      · simp
    have hc := single_le_sum (f := fun m => |charges n P w (d*m)|)
      (fun _ _ => abs_nonneg _) h₁
    simp only [mul_one] at hc
    rw [density,prod_empty,mul_one]
    exact hc
  | @insert p S hf ih =>
    have hp := hS p (mem_insert_self _ _)
    have hT : primes S := fun q h => hS q (mem_insert_of_mem h)
    rw [prod_insert hf,← mul_assoc] at hprod
    have hbase := ih hd hT ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right d hp.pos)).trans hprod)
    have hchild := ih (Nat.mul_pos hd hp.pos) hT hprod
    have he : F.count d (insert p S) - F.mass/d * density (insert p S) =
        F.count d S - F.mass/d * density S -
          (F.count (d*p) S - F.mass/(d*p:ℕ) * density S) := by
      rw [← F.split d hT hp hf,density_insert hf,Nat.cast_mul,div_mul_eq_div_div]
      ring
    rw [he]
    exact (abs_sub _ _).trans ((add_le_add hbase hchild).trans (F.separate d hT hp hf))

private theorem product_bound {k cap : ℕ} (ht : k ≤ cap) {S : Finset ℕ}
    (hS : primes S) (hb : ∀ p ∈ S, p ≤ 2^k) :
    (∏ p ∈ S, p) ≤ 2^(cap*2^cap) := by
  have hc := card_le_card (show S ⊆ Ioc 0 (2^k) from
    fun p h => mem_Ioc.mpr ⟨(hS p h).pos, hb p h⟩)
  rw [Nat.card_Ioc,Nat.sub_zero] at hc
  calc
    _ ≤ ∏ _ ∈ S, 2^k := prod_le_prod (fun _ _ => Nat.zero_le _) hb
    _ = 2^(k*S.card) := by rw [prod_const, ← Nat.pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul ht (hc.trans (Nat.pow_le_pow_right (by decide) ht)))

/-- The same signed profile works with a level of distribution D rather
than an interval length. The one aggregate absolute divisor remainder is
paid only once. All outer labels and their nonnegative weights are arbitrary. -/
theorem aggregate_profile : ∃ H : ℕ, ∀ k s n D : ℕ, 40 ≤ k → 2 ≤ s →
    2^(H + k*s/40) ≤ D → ∀ (P : Finset ℕ) (w : ℕ → ℚ), (∀ p ∈ P, 0 ≤ w p) →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 2^k) →
    let M := X n P w * density S
    let E := ∑ d ∈ Icc 1 D, |B n P w d ∅ - X n P w/d|
    (1-fee true s)*M - E ≤ B n P w 1 S ∧ B n P w 1 S ≤ (1+fee false s)*M + E := by
  obtain ⟨cap,hcap⟩ : ∃ cap : ℕ, 10000000 ≤ cap := ⟨10000000, le_rfl⟩
  refine ⟨cap*2^cap, ?_⟩
  intro k s n D hk hs hD P w hw S hS
  let F := bundle n P w D hw
  have seed (l : ℕ) (_hl : 40 ≤ l) (ht : l ≤ cap) (T : Finset ℕ) (hT : primes T)
      (hb : ∀ p ∈ T, p ≤ 2 ^ l) (neg : Bool) (u d : ℕ) (_hu : 2 ≤ u) (hd : 0 < d)
      (hy : 2 ^ (cap*2^cap + l*u/40) ≤ F.budget/d) :
      |F.count d T - F.mass/d * density T| ≤
        fee neg u * (F.mass/d * density T) + F.loss d T := by
    have hc : (∏ p ∈ T, p) ≤ 2^(cap*2^cap + l*u/40) :=
      (product_bound ht hT hb).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
    have hr : 2^(cap*2^cap + l*u/40)*d ≤ D := by
      change 2 ^ (cap*2^cap + l*u/40) ≤ (D:ℚ)/d at hy
      rw [le_div_iff₀ (by positivity)] at hy
      exact_mod_cast hy
    have hprod : d * (∏ p ∈ T, p) ≤ D := by
      rw [mul_comm]
      exact (Nat.mul_le_mul_right d hc).trans hr
    exact (exact_seed n P w D hw hd hT hprod).trans
      (le_add_of_nonneg_left (mul_nonneg (fee_nonneg _ _) (mul_nonneg
        (div_nonneg F.mass_nonneg (Nat.cast_nonneg _)) (density_pos hT).le)))
  have he := F.root hcap seed hk hs (by exact_mod_cast hD : 2^(cap*2^cap+k*s/40) ≤ (D:ℚ))
    (P := S) (fun p h => (hS p h).1) (fun p h => (hS p h).2)
  have hc : F.loss 1 S ≤ ∑ d ∈ Icc 1 D, |B n P w d ∅ - X n P w/d| := by
    change expense D (charges n P w) 1 S ≤ _
    simp only [expense,labels,Nat.div_one,one_mul,charges]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  exact ⟨(sub_le_sub_left hc _).trans he.1,he.2.trans (add_le_add_right hc _)⟩

end Legendre.LinearSieve
