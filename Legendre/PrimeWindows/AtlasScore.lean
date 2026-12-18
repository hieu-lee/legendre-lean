import Legendre.PrimeWindows.AtlasVertex

/-! The two-sided score, with a central surcharge when the small prime is near n. -/
namespace Legendre.Atlas
open Finset Rough LinearSieve WeightedLabels PrimeTransfer.Graded
open scoped Classical
variable {n a x k m p q : ℕ}

def invoice (k m : ℕ) := ∑ p ∈ vertices k m, premium k p

theorem premium_eq (hk : 0 < k) (hp : p ≤ 2^(11000*k)) :
    premium k p = (11000-wt k p)/10000 := by
  have ht := Nat.log_mono_right (b:=2) hp
  rw [Nat.log_pow (by decide)] at ht
  rw [premium,wt,Nat.cast_sub ht]
  push_cast
  field_simp

theorem total_invoice (hk : 0 < k) (m : ℕ) :
    invoice k m = ((vertices k m).card*11000-height (wt k) (vertices k m))/10000 := by
  have he : invoice k m = ∑ p ∈ vertices k m, (11000-wt k p)/10000 :=
    sum_congr rfl fun _ hp => premium_eq hk (mem_Ioc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
  rw [he,←sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,height]

theorem invoice_nonneg (k m : ℕ) : 0 ≤ invoice k m :=
  sum_nonneg fun p _ => by unfold premium; positivity

namespace Band
variable (b : Band k n a x)
include b

theorem two_cost (hm : m ∈ A a x k) (h : m.primeFactors.card = 2) :
    1999/10000 ≤ invoice k m := by
  have hi := vertices_sub hm
  let J := m.primeFactors \ vertices k m
  have hj : (J.card:ℚ)*11000 ≤ height (wt k) J := by
    have hl := sum_le_sum (s:=J) fun p hp =>
      b.missing hm p (mem_sdiff.mp hp).1 (mem_sdiff.mp hp).2
    rw [sum_const,nsmul_eq_mul] at hl
    exact hl
  have hc : (J.card:ℚ) + (vertices k m).card = 2 := by
    exact_mod_cast (show J.card+(vertices k m).card=2 by
      rw [show J.card=m.primeFactors.card-(vertices k m).card from card_sdiff_of_subset hi,
        Nat.sub_add_cancel (card_le_card hi),h])
  have ht : height (wt k) J + height (wt k) (vertices k m) ≤ 20001 := by
    rw [height_sdiff (wt k) hi]; exact (b.heights hm).2
  rw [total_invoice b.pos]
  linarith only [ht,hc,hj]

theorem short_pair (hm : m ∈ A a x k) (h : m.primeFactors.card ≤ 2) :
    pair (wt k) (vertices k m) = 0 := by
  unfold pair faces
  apply sum_eq_zero
  intro I hI
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hI
  have he : I = m.primeFactors :=
    eq_of_subset_of_card_le (hs.trans (vertices_sub hm)) (by omega)
  rw [he,max_eq_right]
  linarith only [(b.heights hm).1]

theorem central (hm : m ∈ A a x k) (hb : ¬ Rich n m)
    (hp : p ∈ m.primeFactors) (hq : q ∈ m.primeFactors)
    (he : m = p*q) (hle : p ≤ q) : p ∈ paid k m := by
  obtain ⟨_,_,hl,hu,_,ha⟩ := b.chart hm
  have hP := (Nat.mem_primeFactors.mp hp).1
  have hQ := (Nat.mem_primeFactors.mp hq).1
  have hs : p ≤ n := by
    by_contra! h
    have : (n+1)^2 ≤ m := by
      rw [sq,he]; exact Nat.mul_le_mul h (h.trans_le hle)
    exact hu.not_ge this
  have ht : p ≤ 2^(10001*k) := hs.trans <| (Nat.le_succ n).trans <|
    (small (n:=n)).trans (Nat.pow_le_pow_right (by decide) (by have := b.large; have := b.grid; omega))
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,ht⟩,hP⟩,
    (Nat.mem_primeFactors.mp hp).2.1⟩
  by_contra! hh
  have hlt : p < 2^(9000*k) := lt_of_le_of_ne hh (by
    intro heq
    have hdiv := hP.dvd_of_dvd_pow (dvd_of_eq heq)
    have h₂ : p = 2 := ((Nat.dvd_prime Nat.prime_two).mp hdiv).resolve_left hP.ne_one
    have h₄ := ha p hp
    have h₅ : 2^1 ≤ 2^(1801*k) := Nat.pow_le_pow_right (by decide) (by have := b.pos; omega)
    rw [h₂] at h₄
    exact h₄.not_ge h₅)
  have hlo : n^9 < p^50 := by
    refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_left (ha p hp) (by decide : 50 ≠ 0))
    refine (Nat.pow_le_pow_left ((Nat.le_succ n).trans (small (n:=n))) _).trans ?_
    rw [←pow_mul,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by have := b.large; have := b.grid; omega)
  have hhi : p^10 < n^9 := by
    refine (Nat.pow_lt_pow_left hlt (by decide : 10 ≠ 0)).trans_le ?_
    have hn := b.seg.low
    rw [add_zero] at hn
    rw [←pow_mul,show 9000*k*10 = 10000*k*9 by omega,pow_mul]
    exact Nat.pow_le_pow_left hn _
  have hq' : n^11 < q^10 := by
    by_contra! h
    have ht := Nat.pow_lt_pow_left hl (by decide : 10 ≠ 0)
    rw [he,mul_pow,←pow_mul,show 2*10=9+11 by decide,pow_add] at ht
    exact ht.not_ge (Nat.mul_le_mul hhi.le h)
  exact hb (Or.inr ⟨p,q,hP,hQ,he,hlo,hhi,hq'⟩)

theorem short_pays (hm : m ∈ A a x k) (h : m.primeFactors.card ≤ 2) (hb : ¬ Rich n m) :
    m.primeFactors.card = 2 ∧ 1 ≤ (paid k m).card := by
  obtain ⟨_,_,hl,_,hf,_⟩ := b.chart hm
  have hp := Nat.prod_primeFactors_of_squarefree hf
  rcases (by omega : m.primeFactors.card = 0 ∨ m.primeFactors.card = 1 ∨ m.primeFactors.card = 2)
    with h₀|h₁|h₂
  · rw [card_eq_zero.mp h₀,prod_empty] at hp
    have hn : 1 ≤ n^2 := Nat.one_le_pow _ _ b.seg.pos
    omega
  · obtain ⟨p,he⟩ := card_eq_one.mp h₁
    have hP := (Nat.mem_primeFactors.mp (show p ∈ m.primeFactors by simp [he])).1
    rw [he,prod_singleton] at hp
    exact (hb (Or.inl (hp ▸ hP))).elim
  · refine ⟨h₂,card_pos.mpr ?_⟩
    obtain ⟨p,q,hpq,he⟩ := card_eq_two.mp h₂
    have hP : p ∈ m.primeFactors := by simp [he]
    have hQ : q ∈ m.primeFactors := by simp [he]
    rw [he,prod_insert (by simpa using hpq),prod_singleton] at hp
    rcases le_total p q with l|l
    · exact ⟨p,b.central hm hb hP hQ hp.symm l⟩
    · exact ⟨q,b.central hm hb hQ hP (hp.symm.trans (mul_comm p q)) l⟩

theorem score (hm : m ∈ A a x k) :
    12999/10000 + pair (wt k) (vertices k m)/10000 ≤
      invoice k m + 11/10 * (paid k m).card +
      (78/100)*triple (wt k) (vertices k m)/10000 + (if Rich n m then 12999/10000 else 0) := by
  have ht := triple_nonneg (wt k) (vertices k m)
  have hc := Nat.cast_nonneg (α:=ℚ) (paid k m).card
  by_cases h : m.primeFactors.card ≤ 2
  · rw [b.short_pair hm h]
    by_cases hr : Rich n m
    · rw [ite_eq_left hr]; linarith only [invoice_nonneg k m,ht,hc]
    · obtain ⟨he,hp⟩ := b.short_pays hm h hr
      have hp' : (1:ℚ) ≤ (paid k m).card := by exact_mod_cast hp
      rw [ite_eq_right hr]; linarith only [b.two_cost hm he,ht,hp']
  · obtain ⟨hh,hs⟩ := b.support hm (by omega)
    have h₀ := local_lower (b.vertex_range hm) hh hs
    rw [total_invoice b.pos]
    split <;> linarith only [h₀,hc]

end Band
end Legendre.Atlas
