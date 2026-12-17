import Legendre.Two

open Finset
namespace Legendre.Two

/-- Only divisors above the least-factor threshold and below the central
band can ever divide a qualifying label. -/
def active (n : ℕ) (P : Finset ℕ) :=
  P.filter (fun p => n < p^3 ∧ Strip.radius n (2*n)*p ≤ n)

private theorem active_of_dvd {n p m : ℕ}
    (hm : m ∈ good n) (hp : p.Prime) (hd : p ∣ m) (hu : p ≤ Strip.radius n (2*n)*n) :
    n < p^3 ∧ Strip.radius n (2*n)*p ≤ n := by
  obtain ⟨_,_,_,hl,hsep⟩ := mem_filter.mp hm
  refine ⟨hl.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hd) _),?_⟩
  by_contra! h
  have hc : 0 < Strip.radius n (2*n) := by unfold Strip.radius; positivity
  exact hsep p (mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hc).mpr (by rwa [mul_comm]),hu⟩) hd

private theorem inactive {n : ℕ} {P S : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ Strip.radius n (2*n)*n) (hs : active n P ⊆ S) :
    (avoiding n S).card ≤ (avoiding n P).card := by
  apply card_le_card
  intro m hm
  obtain ⟨hg,hfree⟩ := mem_filter.mp hm
  refine mem_filter.mpr ⟨hg,fun p h hd => hfree p (hs ?_) hd⟩
  exact mem_filter.mpr ⟨h,active_of_dvd hg (hp p h).1 hd (hp p h).2⟩

/-- All primes through Cn may be prescribed, including any prime up to n.
Free exclusions below the least-factor floor and inside the central
band are omitted. Each active prime is charged at its own rate. -/
theorem avoiding_all_P2 (n : ℕ) (hn : effective ≤ Nat.log 2 n) :
    ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≤ Strip.radius n (2*n)*n) →
      let t := (Nat.log 2 n : ℚ)
      let L := (active n P).filter (fun p => p^4 ≤ n^3 ∧ n^31 < p^75)
      let Q := (active n P).filter (fun p => p^75 ≤ n^31)
      let U := (active n P).filter (fun p => n^3 < p^4)
      2*(n:ℚ)*(2*t-46*logMass L-25*logMass Q-80*logMass U) ≤ 7*t^2*(avoiding n P).card := by
  intro P hp t L Q U
  have hh := avoiding_squarefree_P2 n hn L Q U (by
    intro p hl
    obtain ⟨ha,hp'⟩ := mem_filter.mp hl
    exact ⟨(hp p (mem_filter.mp ha).1).1,hp'.1⟩) (by
    intro p hl
    obtain ⟨ha,hp'⟩ := mem_filter.mp hl
    exact ⟨(hp p (mem_filter.mp ha).1).1,hp'⟩) (by
    intro p hl
    obtain ⟨ha,_⟩ := mem_filter.mp hl
    obtain ⟨h,_,hu⟩ := mem_filter.mp ha
    exact ⟨(hp p h).1,hu⟩)
  refine le_trans hh (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (inactive hp ?_)) (by positivity))
  intro p h
  rcases le_or_gt (p^4) (n^3) with hl|hu
  · rcases le_or_gt (p^75) (n^31) with hq|hq
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,hq⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨h,hl,hq⟩))
  · exact mem_union_right _ (mem_filter.mpr ⟨h,hu⟩)

/-- Single-rate form, convenient for arbitrary unions of bands. -/
theorem avoiding_full (n : ℕ) (hn : effective ≤ Nat.log 2 n) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ Strip.radius n (2*n)*n) :
    let t := (Nat.log 2 n : ℚ)
    2*(n:ℚ)*(2*t-80*logMass P) ≤ 7*t^2*(avoiding n P).card := by
  intro t
  have hh := avoiding_squarefree_P2 n hn ∅ ∅ (active n P) (by simp) (by simp) (by
    intro p h
    obtain ⟨h,_,hu⟩ := mem_filter.mp h
    exact ⟨(hp p h).1,hu⟩)
  simp only [empty_union,show logMass ∅ = 0 by simp [logMass],mul_zero,sub_zero] at hh
  have hmass : logMass (active n P) ≤ logMass P := by
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  refine le_trans ?_ (hh.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (inactive hp (Finset.Subset.refl _))) (by positivity)))
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hmass (by norm_num)) _) (by positivity)

end Legendre.Two
