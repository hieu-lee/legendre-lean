import Legendre.PrimeWindows.PrimeBudget

/-! Exact switched support and cofactor cost of the split-semiprime correction. -/
namespace Legendre.Atlas
open Finset Rough LinearSieve WeightedLabels PrimeTransfer.Graded
open scoped Classical
variable {k n a x m p q : ℕ}

namespace Switch

def smalls (k : ℕ) := shell (1801*k) (9000*k)

def cofactors (a x p : ℕ) := (Ioc (a / p) ((a+x) / p)).filter Nat.Prime

def price (k p : ℕ) : ℚ := (1999 + wt k p)/10000

theorem mem_cofactors (h : 0 < p) :
    q ∈ cofactors a x p ↔ p*q ∈ Ioc a (a+x) ∧ q.Prime := by
  simp only [cofactors,mem_filter,mem_Ioc,Nat.le_div_iff_mul_le h,Nat.div_lt_iff_lt_mul h]
  rw [Nat.mul_comm q p]

theorem price_pos (k p : ℕ) : 0 < price k p := by
  unfold price wt
  positivity

end Switch

namespace Band
open Switch
variable (b : Band k n a x)
include b

theorem small_geometry (hp : p ∈ smalls k) (hm : p*q ∈ Ioc a (a+x)) :
    n^9 < p^50 ∧ p^10 < n^9 ∧ n^11 < q^10 ∧ p < q := by
  obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  have hpP := (mem_filter.mp hp).2
  have hn := b.seg.low
  rw [add_zero] at hn
  have hm' := b.left.trans_lt (mem_Ioc.mp hm).1
  have kpos := b.pos
  have h2p : 2 < p := by
    apply lt_of_le_of_lt _ hl
    simpa using Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 1 ≤ 1801*k)
  have hc : p < 2^(9000*k) := lt_of_le_of_ne hu (by
    intro he
    have dd : 2 ∣ p := he ▸ dvd_pow_self 2 (by omega : 9000*k ≠ 0)
    exact h2p.ne ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hpP).mp dd))
  have pLow : n^9 < p^50 := calc
    n^9 ≤ (2^(Nat.log 2 n+1))^9 := Nat.pow_le_pow_left ((Nat.le_succ n).trans small) _
    _ ≤ (2^(1801*k))^50 := by
      rw [←pow_mul,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by have := b.grid; have := b.large; omega)
    _ < p^50 := Nat.pow_lt_pow_left hl (by decide)
  have pHi : p^10 < n^9 := calc
    p^10 < (2^(9000*k))^10 := Nat.pow_lt_pow_left hc (by decide)
    _ = (2^(10000*k))^9 := by rw [←pow_mul,←pow_mul]; congr 1; omega
    _ ≤ n^9 := Nat.pow_le_pow_left hn _
  have qLow : n^11 < q^10 := by
    by_contra! h
    have hr := Nat.mul_le_mul pHi.le h
    rw [←Nat.mul_pow, ←Nat.pow_add] at hr
    have hd := Nat.pow_lt_pow_left hm' (by decide : 10 ≠ 0)
    rw [←pow_mul] at hd
    exact hd.not_ge hr
  have hpn : p ≤ n := (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    (pHi.le.trans (Nat.pow_le_pow_right b.seg.pos (by decide)))
  have hnq : n < q := by
    by_contra! he
    have hh := Nat.mul_le_mul hpn he
    rw [←sq] at hh
    exact hm'.not_ge hh
  exact ⟨pLow,pHi,qLow,hpn.trans_lt hnq⟩

private theorem small_product (hp : p ∈ smalls k) (hq : q ∈ cofactors a x p) :
    p*q ∈ A a x k ∧ Split n (p*q) ∧ shortfall k (p*q) = price k p := by
  have hP := (mem_filter.mp hp).2
  obtain ⟨hi,hQ⟩ := (mem_cofactors hP.pos).mp hq
  obtain ⟨lo,up,loq,less⟩ := b.small_geometry hp hi
  obtain ⟨z,cap⟩ := mem_Ioc.mp (mem_filter.mp hp).1
  have sf := (Nat.squarefree_mul (hP.coprime_iff_not_dvd.mpr
    (fun h => less.ne ((Nat.prime_dvd_prime_iff_eq hP hQ).mp h)))).mpr
    ⟨hP.prime.irreducible.squarefree,hQ.prime.irreducible.squarefree⟩
  have hA : p*q ∈ A a x k := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hi,?_⟩,sf⟩
    intro d hd dd
    have dp := (mem_filter.mp hd).2
    have dz := (mem_Ioc.mp (mem_filter.mp hd).1).2
    rcases dp.dvd_or_dvd dd with h | h
    · exact z.not_ge (((Nat.prime_dvd_prime_iff_eq dp hP).mp h) ▸ dz)
    · exact (z.trans less).not_ge (((Nat.prime_dvd_prime_iff_eq dp hQ).mp h) ▸ dz)
  exact ⟨hA,⟨p,q,hP,hQ,rfl,lo,up,loq⟩,by rw [b.split_cutoff hA hP hQ rfl up loq,ite_eq_right cap.not_gt]; rfl⟩

private theorem switched_debt_sigma :
    (∑ pq ∈ (smalls k).sigma (cofactors a x), price k pq.1) =
    ∑ m ∈ ((A a x k).filter (Split n)).filter (fun m => 0 < shortfall k m), shortfall k m := by
  apply sum_bij (fun pq _ => pq.1 * pq.2)
  · rintro ⟨p,q⟩ hh
    obtain ⟨hp,hq⟩ := mem_sigma.mp hh
    obtain ⟨ha,hs,eq⟩ := b.small_product hp hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha,hs⟩,eq ▸ price_pos k p⟩
  · rintro ⟨p,q⟩ h₁ ⟨r,s⟩ h₂ h
    obtain ⟨hp,hq⟩ := mem_sigma.mp h₁
    obtain ⟨hr,hs⟩ := mem_sigma.mp h₂
    have P := (mem_filter.mp hp).2
    have R := (mem_filter.mp hr).2
    obtain ⟨hi,S⟩ := (mem_cofactors R.pos).mp hs
    have pd : p ∣ r*s := h ▸ dvd_mul_right p q
    have pr : p = r := by
      rcases P.dvd_or_dvd pd with d|d
      · exact (Nat.prime_dvd_prime_iff_eq P R).mp d
      · have ps := (Nat.prime_dvd_prime_iff_eq P S).mp d
        have rn := b.small_geometry hr hi
        have pn' := b.small_geometry hp ((mem_cofactors P.pos).mp hq).1
        have pn : p ≤ n := (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
          (pn'.2.1.le.trans (Nat.pow_le_pow_right b.seg.pos (by decide)))
        have sn : n < s := by
          by_contra! hsn
          have hh := Nat.pow_le_pow_left hsn 10
          exact rn.2.2.1.not_ge (hh.trans (Nat.pow_le_pow_right b.seg.pos (by decide)))
        exact False.elim ((pn.trans_lt sn).ne ps)
    subst r
    have qs : q = s := Nat.eq_of_mul_eq_mul_left P.pos h
    subst s
    rfl
  · intro m hm
    obtain ⟨hs,hcost⟩ := mem_filter.mp hm
    obtain ⟨ha,p,q,P,Q,he,hlo,hhi,hqlo⟩ := mem_filter.mp hs
    have hcut := b.split_cutoff ha P Q he hhi hqlo
    have c : p ≤ 2^(9000*k) := by
      by_contra! ho
      rw [hcut,ite_eq_left ho] at hcost
      exact lt_irrefl _ hcost
    have hpd : p ∣ m := he ▸ dvd_mul_right p q
    have pf := Nat.mem_primeFactors.mpr ⟨P,hpd,(b.chart ha).2.2.2.2.1.ne_zero⟩
    have hp : p ∈ smalls k := mem_filter.mpr ⟨mem_Ioc.mpr ⟨(b.chart ha).2.2.2.2.2 p pf,c⟩,P⟩
    have j : p*q ∈ Ioc a (a+x) := he ▸ (mem_filter.mp (mem_filter.mp ha).1).1
    exact ⟨⟨p,q⟩,mem_sigma.mpr ⟨hp,(mem_cofactors P.pos).mpr ⟨j,Q⟩⟩,he.symm⟩
  · rintro ⟨p,q⟩ hh
    obtain ⟨hp,hq⟩ := mem_sigma.mp hh
    exact (b.small_product hp hq).2.2.symm

/-- Only one small-prime coordinate is charged. The second coordinate is an
actual prime in the exact floor-quotient slice, not an unrestricted cofactor. -/
theorem switched_debt :
    (∑ m ∈ (A a x k).filter (Split n), shortfall k m) =
    ∑ p ∈ smalls k, price k p * ((cofactors a x p).card:ℚ) := by
  calc
    _ = ∑ m ∈ ((A a x k).filter (Split n)).filter (fun m => 0 < shortfall k m), shortfall k m := by
      symm
      apply sum_subset (filter_subset _ _)
      intro m hm ho
      have hh : ¬0 < shortfall k m := fun h => ho (mem_filter.mpr ⟨hm,h⟩)
      exact le_antisymm (le_of_not_gt hh) (le_max_right _ _)
    _ = _ := b.switched_debt_sigma.symm
    _ = _ := by
      rw [sum_sigma]
      simp only [sum_const,nsmul_eq_mul,mul_comm]


end Band
end Legendre.Atlas
