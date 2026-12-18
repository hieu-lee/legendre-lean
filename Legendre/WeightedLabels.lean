import Legendre.WeightedShell
import Legendre.Repeated

/-!
# Integral Richert charges on squarefree labels

The cutoffs 2^l and 2^b need not be tied to a specific sieve schedule.
A squarefree label has no repeated prime places. Its total multiplicity
times b is bounded by the binary logarithmic height plus its charge.
-/

namespace Legendre.WeightedLabels
open Finset Rough WeightedShell

def shell (l b : ℕ) := (Ioc (2^l) (2^b)).filter Nat.Prime

def loss (l b m : ℕ) := ∑ p ∈ (shell l b).filter (· ∣ m), fee b p

theorem incidence (l b : ℕ) (A : Finset ℕ) :
    (∑ m ∈ A, loss l b m) = ∑ p ∈ shell l b, (A.filter (p ∣ ·)).card * fee b p := by
  simp only [loss,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← sum_filter,sum_const,Nat.nsmul_eq_mul]

theorem bad_cost {m l b r R : ℕ} (hs : Squarefree m)
    (havoid : ∀ p ∈ through (2^l), ¬p ∣ m) (hm : m ≤ 2^R)
    (hbad : r ≤ m.primeFactorsList.length) :
    r*b ≤ loss l b m + R := by
  have hcard : r ≤ m.primeFactors.card := by
    rw [Nat.primeFactors,List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hs.ne_zero).mp hs)]
    exact hbad
  have hlog : (∑ p ∈ m.primeFactors, Nat.log 2 p) ≤ R := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← prod_pow_eq_pow_sum]
    refine le_trans ?_ ((Nat.prod_primeFactors_of_squarefree hs).trans_le hm)
    exact prod_le_prod₀ (fun p _ => Nat.zero_le _)
      (fun p hp => Nat.pow_log_le_self _ (Nat.mem_primeFactors.mp hp).1.ne_zero)
  have he : loss l b m = ∑ p ∈ m.primeFactors, fee b p := by
    refine sum_subset ?_ ?_
    · intro p h
      obtain ⟨hP,hdiv⟩ := mem_filter.mp h
      exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hP).2,hdiv,hs.ne_zero⟩
    · intro p h hp
      obtain ⟨hpp,hdiv,_⟩ := Nat.mem_primeFactors.mp h
      have hl : 2^l < p := by
        by_contra! hh
        exact havoid p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpp.pos,hh⟩,hpp⟩) hdiv
      have hu : 2^b < p := by
        by_contra! hh
        exact hp (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hh⟩,hpp⟩,hdiv⟩)
      exact Nat.sub_eq_zero_of_le (Nat.le_log_of_pow_le (by decide : 1 < 2) hu.le)
  rw [he]
  refine le_trans ?_ (Nat.add_le_add_left hlog _)
  rw [← sum_add_distrib]
  calc
    _ ≤ m.primeFactors.card * b := Nat.mul_le_mul_right _ hcard
    _ = ∑ _p ∈ m.primeFactors, b := by rw [sum_const,Nat.nsmul_eq_mul]
    _ ≤ _ := sum_le_sum (fun p _ => by unfold fee; omega)

/-- Total charge paid by labels with more than r prime factors. -/
theorem excess {l b r c R : ℕ} {A : Finset ℕ}
    (hcut : c+R ≤ (r+1)*b)
    (h : ∀ m ∈ A, Squarefree m ∧ (∀ p ∈ through (2^l), ¬p ∣ m) ∧ m ≤ 2^R) :
    c*(A.filter (fun m => ¬m.primeFactorsList.length ≤ r)).card ≤ ∑ m ∈ A, loss l b m := by
  let B := A.filter (fun m => ¬m.primeFactorsList.length ≤ r)
  calc
    _ = ∑ _m ∈ B, c := by rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
    _ ≤ ∑ m ∈ B, loss l b m := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hA,hbad⟩ := mem_filter.mp hm
      obtain ⟨hs,hav,hmax⟩ := h m hA
      have := bad_cost (b := b) (r := r+1) hs hav hmax (by omega)
      omega
    _ ≤ ∑ m ∈ A, loss l b m :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.zero_le _

end Legendre.WeightedLabels
