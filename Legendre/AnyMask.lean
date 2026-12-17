import Legendre.Two
import Legendre.FactorHits

open Finset
namespace Legendre.Two
open Rough WeightedLabels

/-- Only divisors above the least-factor threshold and below the central
band can ever divide a qualifying label. -/
def active (n : ℕ) (P : Finset ℕ) :=
  P.filter (fun p => n < p^3 ∧ Strip.radius n (2*n)*p ≤ n)

/-- Weighted mass of active upper factors, measured at the logarithmic
length of the corresponding cofactor interval. -/
def upperMass (n : ℕ) (P : Finset ℕ) : ℚ :=
  ∑ p ∈ active n P with n^3 < p^4, 1 / ((p:ℚ)*↑(Nat.log 2 n-Nat.log 2 p))

private theorem active_of_dvd {n p m : ℕ}
    (hm : m ∈ good n) (hp : p.Prime) (hd : p ∣ m) (hu : p ≤ Strip.radius n (2*n)*n) :
    n < p^3 ∧ Strip.radius n (2*n)*p ≤ n := by
  obtain ⟨_,_,_,hl,hsep⟩ := mem_filter.mp hm
  refine ⟨hl.trans_le (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hp.two_le hd) _),?_⟩
  by_contra! h
  have hc : 0 < Strip.radius n (2*n) := by unfold Strip.radius; positivity
  exact hsep p (mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hc).mpr (by rwa [mul_comm]),hu⟩) hd

private theorem upper_factor {n p : ℕ} (hn : 0 < n) (ht : 10000000000 ≤ Nat.log 2 n)
    (hp : p.Prime) (hl : n^3 < p^4) (hu : Strip.radius n (2*n)*p ≤ n) :
    6 * (((good n).filter (p ∣ ·)).card:ℚ) ≤
      35 * n * (1 / ((p:ℚ)*↑(Nat.log 2 n-Nat.log 2 p))) := by
  let t := Nat.log 2 n
  let j := Nat.log 2 p
  let v := t-j
  have hn' := Nat.pow_log_le_self 2 hn.ne'
  have hp' := Nat.pow_log_le_self 2 hp.pos.ne'
  have hp₁ := Nat.lt_pow_succ_log_self (by decide : 1 < 2) p
  rw [Strip.full_radius hn] at hu
  have hj : t/10000+j ≤ t := by
    refine Nat.le_log_of_pow_le (by decide : 1 < 2) ?_
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ hp').trans hu
  have hv : 1000000 ≤ v := by unfold v t at *; omega
  have hv' : 7*v ≤ 2*t := by
    have hh : (2^t)^3 < ((2:ℕ)^(j+1))^4 :=
      ((Nat.pow_le_pow_left hn' 3).trans_lt hl).trans (Nat.pow_lt_pow_left hp₁ (by decide))
    rw [←pow_mul,←pow_mul] at hh
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
    unfold v; omega
  have hwidth : 2^v*p ≤ 2*n := by
    refine (Nat.mul_le_mul_left _ hp₁.le).trans ?_
    rw [←pow_add,show v+(Nat.log 2 p).succ=t+1 by unfold v j at *;omega,pow_succ']
    exact Nat.mul_le_mul_left _ hn'
  have hz : 2^(v*7) ≤ n^4 := by
    refine le_trans ?_ (Nat.pow_le_pow_left hn' 4)
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold t at *;omega)
  have he := factor_hits hv hp.pos hwidth hz (A:=good n) fun m h => by
    obtain ⟨hi,_,_,hr,_⟩ := mem_filter.mp h
    refine ⟨hi,?_⟩
    refine (Nat.pow_lt_pow_left hr (by decide : 2 ≠ 0)).trans_le ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (Nat.minFac_pos m) (by decide)
  have hp₀ : (0:ℚ) < p := by exact_mod_cast hp.pos
  have hv₀ : (0:ℚ) < v := by exact_mod_cast (show 0 < v by omega)
  change _ ≤ 35 * (n:ℚ) * (1 / ((p:ℚ)*v))
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  rw [←mul_div_assoc,le_div_iff₀ hp₀] at he
  linarith only [he]

/-- Every prime through Cn may be prescribed, including any prime up to n.
Free exclusions below the least-factor floor and inside the central
band are omitted from both sums. The family may depend on the window. -/
theorem avoiding_all_P2 (n : ℕ) (heff : effective ≤ Nat.log 2 n) :
    ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p ≤ Strip.radius n (2*n)*n) →
      let t := (Nat.log 2 n : ℚ)
      let L := (active n P).filter (fun p => p^4 ≤ n^3 ∧ n^5 < p^13)
      let Q := (active n P).filter (fun p => p^13 ≤ n^5)
      (n:ℚ)*(t-48*logMass L-21*logMass Q-(70/3)*t^2*upperMass n P) ≤ 4*t^2*(avoiding n P).card := by
  intro P hp t L Q
  let U := (active n P).filter (fun p => n^3 < p^4)
  let F := fun p : ℕ => (good n).filter (p ∣ ·)
  have hn0 : 0 < n := lt_of_lt_of_le (by decide : 0 < 2)
    (Nat.log_pos_iff.mp (lt_of_lt_of_le (by decide) heff)).1
  have ht : 10000000000 ≤ Nat.log 2 n := le_trans (by decide) heff
  have hl := avoiding_squarefree_P2 n heff L Q (by
    intro p hl
    obtain ⟨ha,hp'⟩ := mem_filter.mp hl
    exact ⟨(hp p (mem_filter.mp ha).1).1,hp'.1⟩) (by
    intro p hl
    obtain ⟨ha,hp'⟩ := mem_filter.mp hl
    exact ⟨(hp p (mem_filter.mp ha).1).1,hp'⟩)
  have hcov : avoiding n (L ∪ Q) ⊆ avoiding n P ∪ U.biUnion F := by
    intro m hm
    obtain ⟨hg,hfree⟩ := mem_filter.mp hm
    by_cases h : ∀ p ∈ P, ¬p ∣ m
    · exact mem_union_left _ (mem_filter.mpr ⟨hg,h⟩)
    push Not at h
    obtain ⟨p,hp',hd⟩ := h
    have ha : p ∈ active n P := mem_filter.mpr
      ⟨hp',active_of_dvd hg (hp p hp').1 hd (hp p hp').2⟩
    have hu : n^3 < p^4 := by
      by_contra! hh
      refine hfree p (mem_union.mpr ?_) hd
      rcases le_or_gt (p^13) (n^5) with h|h
      · exact Or.inr (mem_filter.mpr ⟨ha,h⟩)
      · exact Or.inl (mem_filter.mpr ⟨ha,hh,h⟩)
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨p,mem_filter.mpr ⟨ha,hu⟩,mem_filter.mpr ⟨hg,hd⟩⟩)
  have hc : ((avoiding n (L ∪ Q)).card:ℚ) ≤
      (avoiding n P).card + ∑ p ∈ U, ((F p).card:ℚ) := by
    exact_mod_cast (card_le_card hcov).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hu : (6:ℚ)*(∑ p ∈ U, ((F p).card:ℚ)) ≤ 35*n*upperMass n P := by
    unfold upperMass
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun p h => ?_
    obtain ⟨h,h₁⟩ := mem_filter.mp h
    obtain ⟨hp',_,h₂⟩ := mem_filter.mp h
    exact upper_factor hn0 ht (hp p hp').1 h₁ h₂
  change (n:ℚ)*(t-48*logMass L-21*logMass Q) ≤ 4*t^2*(avoiding n (L ∪ Q)).card at hl
  linarith only [hl,mul_le_mul_of_nonneg_left hc (sq_nonneg t),
    mul_le_mul_of_nonneg_left hu (sq_nonneg t)]

end Legendre.Two
