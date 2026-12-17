import Legendre.PrimeWindows.AtlasLocal
import Legendre.FactorClipped
import Legendre.Bridge.Allowance

/-! A logarithmic coordinate chart for rough squarefree integers in a square window. -/
namespace Legendre.Atlas
open Finset Rough LinearSieve WeightedLabels PrimeTransfer.Graded
variable {n a x k m p : ℕ}

def wt (k p : ℕ) : ℚ := (Nat.log 2 p:ℚ)/k

def vertices (k m : ℕ) :=
  (shell (1801*k) (11000*k)).filter (· ∣ m)

def paid (k m : ℕ) :=
  (shell (9000*k) (10001*k)).filter (· ∣ m)

def A (a x k : ℕ) := clipped a x (2^(1801*k))

def Rich (n m : ℕ) : Prop :=
  m.Prime ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p*q ∧
    n^9 < p^50 ∧ p^10 < n^9 ∧ n^11 < q^10

structure Band (k n a x : ℕ) : Prop where
  high : 11000000000000 ≤ Nat.log 2 n
  grid : k = Nat.log 2 n / 10000
  left : n^2 ≤ a
  right : a+x ≤ n^2+2*n
  width : n ≤ x

namespace Band
variable (b : Band k n a x)
include b

theorem large : 1000000000 ≤ k := by have := b.high; have := b.grid; omega
theorem pos : 0 < k := lt_of_lt_of_le (by decide) b.large
theorem seg : Segment k n a x 0 := by
  have ht := b.high
  have hk := b.grid
  refine ⟨?_,b.left,b.right,by simpa using b.width,by omega,by omega⟩
  apply Nat.pos_of_ne_zero
  intro h; rw [h,Nat.log_zero_right] at ht; omega

omit b in
theorem small : n+1 ≤ 2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by decide) _

theorem chart (hm : m ∈ A a x k) :
    2^(20000*k) < m ∧ m ≤ 2^(20001*k) ∧ n^2 < m ∧ m < (n+1)^2 ∧ Squarefree m ∧
    (∀ p ∈ m.primeFactors, 2^(1801*k) < p) := by
  obtain ⟨h,hf⟩ := mem_filter.mp hm
  obtain ⟨hr,ha⟩ := mem_filter.mp h
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hr
  have hm₁ := b.left.trans_lt hl
  have hm₂ : m < (n+1)^2 := by
    refine (hu.trans b.right).trans_lt ?_
    nlinarith
  refine ⟨?_,?_,hm₁,hm₂,hf,?_⟩
  · have hn := b.seg.low
    rw [add_zero] at hn
    rw [show 20000*k=10000*k*2 by omega,pow_mul]
    exact (Nat.pow_le_pow_left hn 2).trans_lt hm₁
  · refine (hm₂.le.trans (Nat.pow_le_pow_left (small (n:=n)) 2)).trans ?_
    rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := b.large; have := b.grid; omega)
  · intro p hp
    obtain ⟨hP,hdiv,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra! hle
    exact ha p (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hP.pos,hle⟩,hP⟩) hdiv

theorem heights (hm : m ∈ A a x k) :
    19999 ≤ height (wt k) m.primeFactors ∧ height (wt k) m.primeFactors ≤ 20001 := by
  obtain ⟨hl,hu,_,_,hf,ha⟩ := b.chart hm
  have hprod := Nat.prod_primeFactors_of_squarefree hf
  have hs : (∑ p ∈ m.primeFactors, Nat.log 2 p) ≤ 20001*k := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [←prod_pow_eq_pow_sum]
    refine le_trans ?_ (hprod.trans_le hu)
    exact prod_le_prod' fun p hp => Nat.pow_log_le_self _ (Nat.mem_primeFactors.mp hp).1.ne_zero
  have hc : m.primeFactors.card ≤ 11 := by
    have h₀ := sum_le_sum (s:=m.primeFactors) fun p hp =>
      Nat.le_log_of_pow_le (by decide : 1 < 2) (ha p hp).le
    rw [sum_const,Nat.nsmul_eq_mul,←mul_assoc] at h₀
    have h₁ := Nat.le_of_mul_le_mul_right (h₀.trans hs) b.pos
    omega
  have hr : 20000*k < (∑ p ∈ m.primeFactors, Nat.log 2 p) + m.primeFactors.card := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    refine hl.trans_le ?_
    have he : (∑ p ∈ m.primeFactors, Nat.log 2 p)+m.primeFactors.card =
        ∑ p ∈ m.primeFactors, (Nat.log 2 p + 1) := by simp [sum_add_distrib]
    rw [he,←prod_pow_eq_pow_sum]
    refine hprod.ge.trans ?_
    exact prod_le_prod' fun p _ => (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
  have hk : (0:ℚ) < k := by exact_mod_cast b.pos
  unfold height wt
  rw [←sum_div,le_div_iff₀ hk,div_le_iff₀ hk]
  have hl' : 19999*k ≤ ∑ p ∈ m.primeFactors, Nat.log 2 p := by have := b.large; omega
  exact ⟨by exact_mod_cast hl',by exact_mod_cast hs⟩

omit b in
theorem vertices_sub (hm : m ∈ A a x k) : vertices k m ⊆ m.primeFactors := by
  intro p hp
  obtain ⟨hP,hdiv⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hP).2,hdiv,(mem_filter.mp hm).2.ne_zero⟩

theorem vertex_range (hm : m ∈ A a x k) :
    ∀ p ∈ vertices k m, (1801:ℚ) ≤ wt k p ∧ wt k p ≤ 11000 := by
  intro p hp
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2)
    ((b.chart hm).2.2.2.2.2 p (vertices_sub hm hp)).le
  have hu := Nat.log_mono_right (b:=2) (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  rw [Nat.log_pow (by decide)] at hu
  have hk : (0:ℚ) < k := by exact_mod_cast b.pos
  rw [wt,le_div_iff₀ hk,div_le_iff₀ hk]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem missing (hm : m ∈ A a x k) (p : ℕ) (hp : p ∈ m.primeFactors)
    (hn : p ∉ vertices k m) : 11000 ≤ wt k p := by
  have hu : 2^(11000*k) < p := by
    obtain ⟨hP,hd,_⟩ := Nat.mem_primeFactors.mp hp
    by_contra! h
    exact hn (mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨(b.chart hm).2.2.2.2.2 p hp,h⟩,hP⟩,hd⟩)
  rw [wt,le_div_iff₀ (by exact_mod_cast b.pos : (0:ℚ)<k)]
  exact_mod_cast Nat.le_log_of_pow_le (by decide : 1 < 2) hu.le

theorem support (hm : m ∈ A a x k) (h : 3 ≤ m.primeFactors.card) :
    height (wt k) (vertices k m) ≤ 20001 ∧
    (3 ≤ (vertices k m).card ∧ 19999 ≤ height (wt k) (vertices k m) ∨
     2 ≤ (vertices k m).card ∧ height (wt k) (vertices k m) ≤ 9001) := by
  let I := vertices k m
  let J := m.primeFactors \ I
  have hi := vertices_sub hm
  have ht : height (wt k) I + height (wt k) J ≤ 20001 := by
    rw [add_comm,height_sdiff (wt k) hi]
    exact (b.heights hm).2
  have hj : (J.card:ℚ)*11000 ≤ height (wt k) J := by
    have hl := sum_le_sum (s:=J) fun p hp =>
      b.missing hm p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
    rw [sum_const,nsmul_eq_mul] at hl
    exact hl
  have hn : 0 ≤ height (wt k) I := sum_nonneg fun p _ => by unfold wt; positivity
  have hc : J.card ≤ 1 := by
    by_contra! hh
    have hh' : (2:ℚ) ≤ J.card := by exact_mod_cast (show 2 ≤ J.card by omega)
    linarith only [ht,hj,hn,hh']
  change height (wt k) I ≤ 20001 ∧ _
  refine ⟨by linarith only [ht,hj,Nat.cast_nonneg (α:=ℚ) J.card],?_⟩
  by_cases he : I = m.primeFactors
  · left; change 3 ≤ I.card ∧ 19999 ≤ height (wt k) I
    rw [he]; exact ⟨h,(b.heights hm).1⟩
  · right
    have hs : I.card < m.primeFactors.card := card_lt_card ⟨hi,fun hr => he (Subset.antisymm hi hr)⟩
    have hc' : J.card = m.primeFactors.card - I.card := card_sdiff_of_subset hi
    have h₁ : J.card = 1 := by omega
    rw [h₁] at hj
    change 2 ≤ I.card ∧ height (wt k) I ≤ 9001
    exact ⟨by omega,by norm_num at hj; linarith only [ht,hj]⟩

end Band
end Legendre.Atlas
