import Legendre.PrimeWindows.FaceCells
/-! An actual prime count, with only split semiprimes charged by the precise local
deficiency rather than by a full unit. -/
namespace Legendre.Atlas
open Finset Rough LinearSieve WeightedLabels PrimeTransfer.Graded
open scoped Classical
variable {n a x k m p q : ℕ}

def Split (n m : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p*q ∧
  n^9 < p^50 ∧ p^10 < n^9 ∧ n^11 < q^10

def shortfall (k m : ℕ) : ℚ := max (12999/10000 - invoice k m - 11/10*(paid k m).card) 0

namespace Band
variable (b : Band k n a x)
include b

theorem split_chart (hm : m ∈ A a x k) (hp : p.Prime) (hq : q.Prime)
    (he : m = p*q) (h1 : p^10 < n^9) (h2 : n^11 < q^10) :
    vertices k m = {p} ∧ p ≤ 2^(11000*k) := by
  have hn := b.seg.low
  rw [add_zero] at hn
  have hpN : p ≤ n := (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    (h1.le.trans (Nat.pow_le_pow_right b.seg.pos (by decide)))
  have hpB : p ≤ 2^(11000*k) := hpN.trans ((Nat.le_succ n).trans
    ((small (n:=n)).trans (Nat.pow_le_pow_right (by decide) (by have := b.large; have := b.grid; omega))))
  have hqB : 2^(11000*k) < q := by
    apply (Nat.pow_lt_pow_iff_left (by decide : 10 ≠ 0)).mp
    rw [←pow_mul,show 11000*k*10 = 10000*k*11 by omega,pow_mul]
    exact (Nat.pow_le_pow_left hn _).trans_lt h2
  have hpd : p ∣ m := he ▸ dvd_mul_right p q
  have hpf := Nat.mem_primeFactors.mpr ⟨hp,hpd,(b.chart hm).2.2.2.2.1.ne_zero⟩
  refine ⟨?_,hpB⟩
  ext d
  constructor
  · intro hd
    have hfd := vertices_sub hm hd
    rw [he,Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors] at hfd
    rcases mem_union.mp hfd with h|h
    · exact h
    · have hdq : d=q := mem_singleton.mp h
      subst d
      exact False.elim (hqB.not_ge (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hd).1).1).2)
  · intro hd
    have hdp : d=p := mem_singleton.mp hd
    subst d
    exact mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨(b.chart hm).2.2.2.2.2 p hpf,hpB⟩,hp⟩,hpd⟩

theorem split_price (hm : m ∈ A a x k) (hp : p.Prime) (hq : q.Prime)
    (he : m = p*q) (h1 : p^10 < n^9) (h2 : n^11 < q^10) :
    shortfall k m = max ((1999+wt k p)/10000 - 11/10*(paid k m).card) 0 := by
  obtain ⟨hv,hb⟩ := b.split_chart hm hp hq he h1 h2
  rw [shortfall,invoice,hv,sum_singleton,premium_eq b.pos hb]
  congr 1
  ring

theorem split_cutoff (hm : m ∈ A a x k) (hp : p.Prime) (hq : q.Prime)
    (he : m = p*q) (h1 : p^10 < n^9) (h2 : n^11 < q^10) :
    shortfall k m = if 2^(9000*k)<p then 0 else (1999+wt k p)/10000 := by
  obtain ⟨hv,_⟩ := b.split_chart hm hp hq he h1 h2
  rw [b.split_price hm hp hq he h1 h2]
  have hpu : p ≤ 2^(9001*k) := by
    apply (Nat.pow_le_pow_iff_left (by decide : 10 ≠ 0)).mp
    have d := Nat.pow_le_pow_left ((Nat.le_succ n).trans (small (n:=n))) 9
    apply h1.le.trans (d.trans ?_)
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := b.grid; have := b.large; omega)
  have wtcap : wt k p ≤ 9001 := by
    unfold wt
    rw [div_le_iff₀ (by exact_mod_cast b.pos : (0:ℚ)<k)]
    have hl := Nat.log_mono_right (b:=2) hpu
    rw [Nat.log_pow (by decide)] at hl
    exact_mod_cast hl
  have up : 2^(9001*k) ≤ 2^(10001*k) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  split
  next h =>
    have hpd : p ∈ paid k m := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hpu.trans up⟩,hp⟩,he ▸ dvd_mul_right p q⟩
    have hc : (1:ℚ) ≤ (paid k m).card := by exact_mod_cast (Finset.card_pos.mpr ⟨p,hpd⟩)
    exact max_eq_right (by linarith only [wtcap,hc])
  next h =>
    have hempty : paid k m = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro d hd
      obtain ⟨hd',hdm⟩ := mem_filter.mp hd
      obtain ⟨hb,hdp⟩ := mem_filter.mp hd'
      obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hb
      have hvd : d ∈ vertices k m := mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_Ioc.mpr
          ⟨(Nat.pow_le_pow_right (by decide) (by omega : 1801*k ≤ 9000*k)).trans_lt hlo,
            hhi.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩,hdp⟩,hdm⟩
      rw [hv,mem_singleton] at hvd
      exact h (hvd ▸ hlo)
    rw [hempty,card_empty,Nat.cast_zero,mul_zero,sub_zero,max_eq_left]
    unfold wt
    positivity

theorem prime_slice : (A a x k).filter Nat.Prime = (Ioc a (a+x)).filter Nat.Prime := by
  ext m
  constructor
  · intro hm
    obtain ⟨hm,hp⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hm).1).1,hp⟩
  · intro hm
    obtain ⟨hi,hp⟩ := mem_filter.mp hm
    have hn := b.seg.low
    rw [add_zero] at hn
    have hz : 2^(1801*k) < m := calc
      2^(1801*k) ≤ 2^(10000*k) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ n := hn
      _ ≤ n^2 := by simpa only [sq, Nat.mul_one] using Nat.mul_le_mul_left n b.seg.pos
      _ ≤ a := b.left
      _ < m := (mem_Ioc.mp hi).1
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨hi,?_⟩,hp.prime.irreducible.squarefree⟩,hp⟩
    rintro d hd hdm
    rw [(hp.dvd_iff_eq (mem_filter.mp hd).2.ne_one).mp hdm] at hz
    exact hz.not_ge (mem_Ioc.mp (mem_filter.mp hd).1).2

theorem prime_local (hm : m ∈ A a x k) :
    12999/10000 + pair (wt k) (vertices k m)/10000 ≤
      invoice k m + 11/10*(paid k m).card + (78/100)*triple (wt k) (vertices k m)/10000 +
      (if m.Prime then 12999/10000 else 0) + (if Split n m then shortfall k m else 0) := by
  by_cases hs : Split n m
  · rw [ite_eq_left hs]
    obtain ⟨p,q,hp,hq,he,_,h1,h2⟩ := hs
    have h₀ : m.primeFactors.card ≤ 2 := by
      rw [he,Nat.primeFactors_mul hp.ne_zero hq.ne_zero,hp.primeFactors,hq.primeFactors]
      exact (card_union_le _ _).trans (by simp)
    rw [b.short_pair hm h₀]
    have hh := le_max_left (12999/10000 - invoice k m - 11/10*(paid k m).card : ℚ) 0
    change _ ≤ shortfall k m at hh
    split <;> linarith only [hh,triple_nonneg (wt k) (vertices k m)]
  · have hh := b.score hm
    have hr : Rich n m ↔ m.Prime := by change (m.Prime ∨ Split n m) ↔ _; tauto
    simpa only [ite_eq_right hs,add_zero,hr] using hh

theorem prime_count :
    let S := A a x k;
    12999/10000*(S.card:ℚ) + (∑ m ∈ S, pair (wt k) (vertices k m))/10000 ≤
    (∑ m ∈ S, invoice k m) + 11/10*(∑ m ∈ S, ((paid k m).card:ℚ)) +
    (78/100)*(∑ m ∈ S, triple (wt k) (vertices k m))/10000 +
    12999/10000*((S.filter Nat.Prime).card:ℚ) +
    ∑ m ∈ S.filter (Split n), shortfall k m := by
  intro S
  have H := sum_le_sum (s:=S) fun m hm => b.prime_local (show m ∈ A a x k from hm)
  simp only [sum_add_distrib, ←sum_div, ←mul_sum] at H
  have eq1 : (∑ m ∈ S, if m.Prime then (12999/10000:ℚ) else 0) =
      12999/10000*((S.filter Nat.Prime).card:ℚ) := by rw [←sum_filter]; simp [mul_comm]
  simp only [eq1,←sum_filter (Split n),sum_const,nsmul_eq_mul] at H
  linarith only [H]

end Band
end Legendre.Atlas
