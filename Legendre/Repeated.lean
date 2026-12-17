import Legendre.Rough
import Legendre.Finite
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Second-layer losses in a square interval

The interval labels are m = n²+1, ..., n²+2n. We count the joint
incidences (d,r) with m = r d² and d > z. Projection to r is injective:
two different squares times the same cofactor cannot fit in this window.
This bounds all large-base incidences simultaneously; direct interval
counts and a telescoping inequality handle the remaining bases.

This is an elementary finite analogue of keeping separate the first
and repeated valuation layers, as in the two-layer comparison in
*Absolute spectral height inequalities on the projective line*, §1.1.
No spectral, analytic or external conjectural input is used.

The combined squarefree almost-prime bounds are in Legendre.SharpWindow and Legendre.UniformThree.
-/

open Finset
namespace Legendre.Repeated

/-- All occurrences of d² dividing a number strictly between n² and (n+1)²,
tracked with their cofactor. The base d runs from z+1 to u. -/
def hits (n z u : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Ioc z u).sigma fun d => Ioc (n^2 / d^2) ((n^2 + 2*n) / d^2)

theorem mem_hits {n z u d r : ℕ} : (⟨d,r⟩ : Σ _ : ℕ, ℕ) ∈ hits n z u ↔
    z < d ∧ d ≤ u ∧ n^2 < r * d^2 ∧ r * d^2 ≤ n^2 + 2*n := by
  simp only [hits, mem_sigma, mem_Ioc]
  by_cases hd : 0 < d
  · rw [Nat.div_lt_iff_lt_mul (pow_pos hd 2), Nat.le_div_iff_mul_le (pow_pos hd 2)]
    omega
  · omega

/-- Projecting all second-layer occurrences in a square window to their
cofactors is injective, even without the primality condition on d. -/
theorem cofactor_unique {d e r n : ℕ} (h1 : n^2 < r * d^2) (h2 : r * e^2 ≤ n^2 + 2*n) :
    e ≤ d := by
  by_contra! h
  have hr : 0 < r := by
    by_contra! hr
    rw [show r = 0 by omega, zero_mul] at h1
    omega
  have h3 : n < r * d := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
    rw [mul_pow]
    exact h1.trans_le (Nat.mul_le_mul_right _ (Nat.le_pow (by decide)))
  have h4 : r * (d+1)^2 ≤ r * e^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
  nlinarith

theorem large_card {z : ℕ} (hz : 0 < z) (n : ℕ) :
    (hits n (n/z) n).card ≤ z^2 := by
  rw [← card_range (z^2)]
  refine card_le_card_of_injOn (fun a => a.2) ?_ ?_
  · rintro ⟨d,r⟩ h
    obtain ⟨lo,_,_,hi⟩ := mem_hits.mp h
    have h1 := (Nat.div_lt_iff_lt_mul hz).mp lo
    have h2 := Nat.pow_le_pow_left h1 2
    rw [mul_pow] at h2
    apply mem_range.mpr
    change r < z^2
    by_contra! h
    have := Nat.mul_le_mul_right (d^2) h
    nlinarith
  · rintro ⟨d,r⟩ hd ⟨e,s⟩ he h
    change r = s at h
    subst s
    obtain ⟨_,_,hd1,hd2⟩ := mem_hits.mp hd
    obtain ⟨_,_,he1,he2⟩ := mem_hits.mp he
    rw [le_antisymm (cofactor_unique he1 hd2) (cofactor_unique hd1 he2)]

private theorem div_step (a d : ℕ) (hd : 0 < d) :
    a / (d+1)^2 + a / (d+1) ≤ a / d := by
  have h : a / (d+1)^2 * (d+1) ≤ a / (d+1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mpr
    rw [mul_assoc, ← pow_two]
    exact Nat.div_mul_le_self _ _
  apply (Nat.le_div_iff_mul_le hd).mpr
  nlinarith [Nat.div_mul_le_self a (d+1), Nat.zero_le (a / (d+1)^2)]

private theorem medium_card {n z u : ℕ} (hz : 0 < z) (hu : z ≤ u) :
    (hits n z u).card + 2*n/u ≤ u + 2*n/z := by
  induction u,hu using Nat.le_induction with
  | base => simp [hits]
  | succ u hu ih =>
    have e : Ioc z (u+1) = insert (u+1) (Ioc z u) := by
      ext d
      simp only [mem_Ioc, mem_insert]
      omega
    rw [hits, card_sigma, e, sum_insert (by simp), Nat.card_Ioc]
    rw [hits, card_sigma] at ih
    rw [Nat.add_div (by positivity : 0 < (u+1)^2)]
    have h := div_step (2*n) u (by omega)
    have hpos := Nat.zero_le (2*n / (u+1)^2)
    split <;> omega

/-- A simultaneous second-layer loss bound across all square bases d > z.
Multiple square divisors count separately. -/
theorem joint_bound (n z : ℕ) (hz : 0 < z) :
    z * (hits n z n).card ≤ 3*n + z^3 := by
  have sub : hits n z n ⊆ hits n z (n/z) ∪ hits n (n/z) n := by
    rintro ⟨d,r⟩ h
    rw [mem_hits] at h
    rw [mem_union, mem_hits, mem_hits]
    omega
  have hc := (card_le_card sub).trans (card_union_le _ _)
  have hl := large_card hz n
  have hm : (hits n z (n/z)).card ≤ n/z + 2*n/z := by
    by_cases h : z ≤ n/z
    · have h1 := medium_card (n := n) hz h
      exact (Nat.le_add_right _ _).trans h1
    · have he : Ioc z (n/z) = ∅ := Ioc_eq_empty_of_le (by omega)
      simp [hits, he]
  have h : (hits n z n).card ≤ n/z + 2*n/z + z^2 := by omega
  have h1 := Nat.mul_le_mul_left z h
  nlinarith [Nat.mul_div_le n z, Nat.mul_div_le (2*n) z]

open Legendre.Rough

/-- Sifted squarefree integers strictly between consecutive squares. -/
def clean (n z : ℕ) : Finset ℕ :=
  (sift (through z) (n^2) (n^2 + 2*n)).filter Squarefree

def reconstruct (a : Σ _ : ℕ, ℕ) := a.2 * a.1^2

theorem lost_covered (n z : ℕ) :
    sift (through z) (n^2) (n^2 + 2*n) ⊆ clean n z ∪ (hits n z n).image reconstruct := by
  intro m hm
  by_cases hs : Squarefree m
  · exact mem_union_left _ (mem_filter.mpr ⟨hm,hs⟩)
  rw [Nat.squarefree_iff_prime_squarefree] at hs
  push Not at hs
  obtain ⟨p,hp,hdiv⟩ := hs
  obtain ⟨hi,havoid⟩ := mem_filter.mp hm
  obtain ⟨lo,hi⟩ := mem_Ioc.mp hi
  have pm : p ∣ m := dvd_trans (dvd_mul_right _ _) hdiv
  have h1 : z < p := by
    by_contra! h
    exact havoid p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,h⟩,hp⟩) pm
  have h2 : p ≤ n := by
    have hu := Nat.le_of_dvd ((Nat.zero_le _).trans_lt lo) hdiv
    by_contra! h
    nlinarith
  obtain ⟨r, hr⟩ := hdiv
  rw [← pow_two, mul_comm] at hr
  refine mem_union_right _ (mem_image.mpr ⟨⟨p,r⟩,
    mem_hits.mpr ⟨h1,h2,by rw [← hr]; exact lo,by rw [← hr]; exact hi⟩, hr.symm⟩)

end Legendre.Repeated
