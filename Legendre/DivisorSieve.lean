import Legendre.Aggregate
import Legendre.EulerSieve

/-!
# An aggregate linear sieve with absolute divisor remainder

For a fixed outer slice, sum the signed floor errors over the entire
slice first. Take absolute values only in the cofactor divisor. At a
sieve split the child divisors are disjoint: precisely one side carries
the new prime. Thus this recursion incurs no multiplicity loss.
A single interval is the same family with the floor errors as loss.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough Legendre.EulerSieve

def labels (D d : ℕ) (S : Finset ℕ) :=
  (Icc 1 (D/d)).filter fun m => m.primeFactorsList.toFinset ⊆ S

def expense (D : ℕ) (R : ℕ → ℚ) (d : ℕ) (S : Finset ℕ) : ℚ :=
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

/-- The children of a split use disjoint labels, so their expenses add up. -/
theorem expense_separate (D : ℕ) (R : ℕ → ℚ) (d : ℕ) {S : Finset ℕ}
    {p : ℕ} (hp : p.Prime) (hf : p ∉ S) :
    expense D R d S + expense D R (d*p) S ≤ expense D R d (insert p S) := by
  have he : expense D R (d*p) S =
      ∑ m ∈ (labels D (d*p) S).image (p * ·), |R (d*m)| := by
    rw [sum_image]
    · simp only [expense,mul_assoc]
    · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h
  rw [he,expense,expense,← sum_union (disjoint_children D d hp hf)]
  exact sum_le_sum_of_subset_of_nonneg (labels_union D d S hp) (fun _ _ _ => abs_nonneg _)

def charges (a x : ℕ) (P : Finset ℕ) (w : ℕ → ℚ) (d : ℕ) :=
  B a x P w d ∅ - X x P w / d

def bundle (a x : ℕ) (P : Finset ℕ) (w : ℕ → ℚ) (D : ℕ)
    (hw : ∀ p ∈ P, 0 ≤ w p) : Family where
  mass := X x P w
  budget := D
  count := B a x P w
  loss := expense D (charges a x P w)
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
  separate d _ _ _ hp hf := expense_separate _ _ d hp hf

/-- One interval, with the floor errors of the divisors up to D as loss. -/
def window (a b D : ℕ) (x : ℚ) (hx : 0 ≤ x) : Family where
  mass := x
  budget := D
  count d P := (sift P (a/d) (b/d)).card
  loss := expense D (fun m => ((sift ∅ (a/m) (b/m)).card : ℚ) - x/m)
  mass_nonneg := hx
  count_nonneg _ _ := Nat.cast_nonneg _
  loss_nonneg _ _ := sum_nonneg (fun _ _ => abs_nonneg _)
  split d _ hp _ hq hf := by
    rw [← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul]
    exact_mod_cast sift_insert hp hq hf (a/d) (b/d)
  separate d _ _ _ hp hf := expense_separate _ _ d hp hf

end Legendre.LinearSieve
