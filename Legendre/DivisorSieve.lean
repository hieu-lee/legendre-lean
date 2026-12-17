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

private def charges (a x : ℕ) (P : Finset ℕ) (w : ℕ → ℚ) (d : ℕ) :=
  B a x P w d ∅ - X x P w / d

private def bundle (a x : ℕ) (P : Finset ℕ) (w : ℕ → ℚ) (D : ℕ)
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
  separate d _ _ _ hp hf := separate _ _ d hp hf

/-- The same signed profile works with a level of distribution D rather
than an interval length. The one aggregate absolute divisor remainder is
paid only once. All outer labels and their nonnegative weights are arbitrary. -/
theorem aggregate_profile_at (q : ℕ) {H k s : ℕ} {seed : Seed} (hH : Ready H k s seed) :
    ∀ a x D : ℕ, 40 ≤ k → 2 ≤ s →
    2^(H + k*s/320) ≤ D → ∀ (P : Finset ℕ) (w : ℕ → ℚ), (∀ p ∈ P, 0 ≤ w p) →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 2^k) → (∀ p ∈ S, Nat.Coprime p q) →
    let M := X x P w * density S
    let E := ∑ d ∈ Icc 1 D with Nat.Coprime d q, |B a x P w d ∅ - X x P w/d|
    (1-fine_fee true s)*M - E ≤ B a x P w 1 S ∧ B a x P w 1 S ≤ (1+fine_fee false s)*M + E := by
  intro a x D hk hs hD P w hw S hS hq
  let F := bundle a x P w D hw
  have start : F.Start seed.rate := by
    intro u d hd hy
    have hu : (1:ℚ) ≤ F.budget/d :=
      (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 2)).trans hy
    change 1 ≤ (D:ℚ)/d at hu
    rw [le_div_iff₀ (by positivity),one_mul] at hu
    have h₁ : 1 ∈ labels D d ∅ := by
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le hd).mpr ?_⟩, ?_⟩
      · rw [one_mul]; exact_mod_cast hu
      · simp
    have hc := single_le_sum (f := fun m => |charges a x P w (d*m)|)
      (fun _ _ => abs_nonneg _) h₁
    simp only [mul_one] at hc
    exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hc)).trans
      (mul_nonneg (by norm_num) (div_nonneg F.mass_nonneg (Nat.cast_nonneg _)))
  have he := F.root_at hH start hk hs (by exact_mod_cast hD : 2^(H+k*s/320) ≤ (D:ℚ))
    (P := S) (fun p h => (hS p h).1) (fun p h => (hS p h).2)
  have hc : F.loss 1 S ≤ ∑ d ∈ Icc 1 D with Nat.Coprime d q, |B a x P w d ∅ - X x P w/d| := by
    change expense D (charges a x P w) 1 S ≤ _
    simp only [expense,labels,Nat.div_one,one_mul,charges]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
    intro m hm
    obtain ⟨hi,hs⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hi,Nat.coprime_of_dvd fun p hp hd => ?_⟩
    have hm0 := Nat.ne_of_gt (mem_Icc.mp hi).1
    have hpS := hs (List.mem_toFinset.mpr ((Nat.mem_primeFactorsList hm0).mpr ⟨hp,hd⟩))
    exact hp.coprime_iff_not_dvd.mp (hq p hpS)
  exact ⟨(sub_le_sub_left hc _).trans he.1,he.2.trans (add_le_add_right hc _)⟩

/-- Uniform version for arbitrary mask sizes and precisions. -/
theorem aggregate_profile_coprime (q : ℕ) (H : ℕ) (hH : 1000000 ≤ H) :
    ∀ k s a x D : ℕ, 40 ≤ k → 2 ≤ s →
    2^(H + k*s/320) ≤ D → ∀ (P : Finset ℕ) (w : ℕ → ℚ), (∀ p ∈ P, 0 ≤ w p) →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 2^k) → (∀ p ∈ S, Nat.Coprime p q) →
    let M := X x P w * density S
    let E := ∑ d ∈ Icc 1 D with Nat.Coprime d q, |B a x P w d ∅ - X x P w/d|
    (1-fine_fee true s)*M - E ≤ B a x P w 1 S ∧ B a x P w 1 S ≤ (1+fine_fee false s)*M + E := by
  intro k s
  exact aggregate_profile_at q (seed:=.uniform) (Or.inl hH)

/-- Without a restriction on the prime mask, take the auxiliary modulus one. -/
theorem aggregate_profile (H : ℕ) (hH : 1000000 ≤ H) :
    ∀ k s a x D : ℕ, 40 ≤ k → 2 ≤ s →
    2^(H + k*s/320) ≤ D → ∀ (P : Finset ℕ) (w : ℕ → ℚ), (∀ p ∈ P, 0 ≤ w p) →
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ p ≤ 2^k) →
    let M := X x P w * density S
    let E := ∑ d ∈ Icc 1 D, |B a x P w d ∅ - X x P w/d|
    (1-fine_fee true s)*M - E ≤ B a x P w 1 S ∧ B a x P w 1 S ≤ (1+fine_fee false s)*M + E := by
  intro k s a x D hk hs hD P w hw S hS
  simpa using
    aggregate_profile_coprime 1 H hH k s a x D hk hs hD P w hw S hS
      (fun p _ => Nat.coprime_one_right p)

end Legendre.LinearSieve
