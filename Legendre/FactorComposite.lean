import Legendre.FactorTransfer
import Legendre.P2Base

/-!
# Rough squarefree composites as outer labels

The upper and lower bounds work simultaneously with arbitrary nonnegative
weights on rough squarefree products, not just single prime divisors. The
number of products on a given integer is controlled by the support of its
large prime divisors, independently of the size of the interval.
-/

open Finset
namespace Legendre.LinearSieve.Factor
open Legendre.Rough Legendre.Reciprocal Legendre.Repeated

def Clear (z d : ℕ) : Prop :=
  Squarefree d ∧ ∀ p ∈ d.primeFactors, z < p

theorem clear_card {k l m c : ℕ} (hk : 0 < k) (hm : 0 < m)
    (hu : m ≤ 2^(l*k*c)) {P : Finset ℕ}
    (hp : ∀ d ∈ P, Clear (2^(l*k)) d) (hl : 0 < l) :
    (P.filter (· ∣ m)).card ≤ 2^c := by
  let R := m.primeFactors.filter (2^(l*k) < ·)
  have he : (2^(l*k))^R.card ≤ m := by
    have hdiv : (∏ p ∈ R, p) ∣ m :=
      prod_primes_dvd _ (fun p h => (Nat.mem_primeFactors.mp (mem_filter.mp h).1).1.prime)
        (fun _ h => (Nat.mem_primeFactors.mp (mem_filter.mp h).1).2.1)
    refine le_trans ?_ (Nat.le_of_dvd hm hdiv)
    rw [← prod_const]
    exact prod_le_prod' fun _ h => (mem_filter.mp h).2.le
  rw [pow_mul] at hu
  have hc : R.card ≤ c :=
    (Nat.pow_le_pow_iff_right (one_lt_pow₀ (by decide : 1 < (2:ℕ))
      (Nat.mul_pos hl hk).ne')).mp (he.trans hu)
  calc
    _ ≤ R.powerset.card := by
      refine card_le_card_of_injOn Nat.primeFactors ?_ ?_
      · intro d hd
        obtain ⟨hd,hdiv⟩ := mem_filter.mp hd
        exact mem_powerset.mpr fun p h => mem_filter.mpr
          ⟨Nat.primeFactors_mono hdiv hm.ne' h,(hp d hd).2 p h⟩
      · intro d hd d' hd' h
        have h₁ := Nat.prod_primeFactors_of_squarefree (hp d (mem_filter.mp hd).1).1
        have h₂ := Nat.prod_primeFactors_of_squarefree (hp d' (mem_filter.mp hd').1).1
        rw [← h₁, ← h₂]
        rw [show d.primeFactors = d'.primeFactors from h]
    _ ≤ _ := by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) hc

theorem clear_quotient {a x z d : ℕ} (h : Clear z d) :
    ((sift (through z) a (a+x)).filter (d ∣ ·)).card =
      (sift (through z) (a/d) ((a+x)/d)).card := by
  have hd := Nat.pos_of_ne_zero h.1.ne_zero
  refine le_antisymm (quotient_card hd) (card_le_card_of_injOn (· * d) ?_ ?_)
  · intro j hj
    rw [mem_coe] at hj
    obtain ⟨hI,hR⟩ := mem_filter.mp hj
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hI
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul hd).mp hl,(Nat.le_div_iff_mul_le hd).mp hu⟩,?_⟩,dvd_mul_left _ _⟩
    intro p hp hdiv
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    rcases hp.dvd_mul.mp hdiv with hj|hd'
    · exact hR p (mem_filter.mpr ⟨hm,hp⟩) hj
    exact (not_le_of_gt (h.2 p (Nat.mem_primeFactors.mpr ⟨hp,hd',hd.ne'⟩)))
      (mem_Ioc.mp hm).2
  · intro _ _ _ _ hh
    exact Nat.eq_of_mul_eq_mul_right hd hh

theorem products {k n a x r l s e : ℕ} (hk : 1000000000 ≤ k)
    (seg : Segment k n a x r) (hl : 1000 ≤ l) (hu : l ≤ 10000)
    (hs : 2 ≤ s) (hs' : s ≤ 5120) (he : e ≤ 9997) (h : l*s+320*e ≤ 320*12480)
    {P : Finset ℕ} {w : ℕ → ℚ} (hp : ∀ d ∈ P, Clear (2^(l*k)) d ∧ d ≤ 2^(e*k))
    (hw : ∀ d ∈ P, 0 ≤ w d ∧ w d ≤ 1) :
    let S := through (2^(l*k))
    let M := (x:ℚ)*density S*(∑ d ∈ P, w d/d)
    let C := ∑ d ∈ P, w d*((sift S a (a+x)).filter (d ∣ ·)).card
    let E := x/(Nat.log 2 n:ℚ)^5
    (1-fine_fee true s)*M - E ≤ C ∧ C ≤ (1+fine_fee false s)*M + E := by
  intro S M C E
  let Q : Packet := ⟨P,w,fun d h => (hw d h).1⟩
  let I : Packet := ⟨{1},fun _ => 1,by simp⟩
  have hI : I.Fits (2500*k) (2500*k) 1 := by
    refine ⟨by norm_num,le_rfl,?_,?_⟩
    · simp [I]
    · intro m _ _
      simp [I,filter_singleton]
  have hQ : Q.Fits (9997*k) (9997*k-e*k) 1024 := by
    refine ⟨by norm_num,Nat.sub_le _ _,?_,?_⟩
    · intro d hd
      refine ⟨Nat.pos_of_ne_zero (hp d hd).1.1.ne_zero,(Nat.mul_le_mul_right _ (hp d hd).2).trans ?_⟩
      rw [←pow_add,Nat.add_sub_of_le (Nat.mul_le_mul_right k he)]
    · intro m hm hm'
      have hmt : m ≤ 2^(l*k*10) := hm'.trans (Nat.pow_le_pow_right (by decide)
        (by have := Nat.mul_le_mul_right k hl; omega))
      have hc := clear_card (by omega) hm hmt (fun d hd => (hp d hd).1) (by omega)
      refine le_trans (sum_le_sum (g:=fun _ => (1:ℚ)) fun d hd =>
        (hw d (mem_filter.mp hd).1).2) ?_
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast hc
  have ht := seg.deep
  have ha : admissible (Nat.log 2 n) (k+r) (2500*k) (9997*k) := by right; omega
  have hl' : 40 ≤ l*k := by have := Nat.mul_le_mul_right k hl; omega
  have hlt : l*k ≤ Nat.log 2 n := by have := Nat.mul_le_mul_right k hu;omega
  have hr := Room.initial (by omega : 2000000 ≤ k) hs' he h
  have hw' : (1024:ℚ)*1 ≤ (Nat.log 2 n:ℚ)^2 := by
    have hh : (1024:ℚ) ≤ Nat.log 2 n := by exact_mod_cast (show 1024 ≤ Nat.log 2 n by omega)
    rw [mul_one,pow_two]
    exact hh.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
  have hh := profile hk seg hl' hlt hs (by omega) ha le_rfl (by omega) (by omega)
    hQ hI hw' hr (S:=S) (fun _ hx => (mem_filter.mp hx).2) (fun _ hx => (mem_Ioc.mp (mem_filter.mp hx).1).2)
  have read (neg : Bool) : Q.pair I (debt neg (fine_fee neg s) a x S) =
      if neg then (1-fine_fee neg s)*M-C else C-(1+fine_fee neg s)*M := by
    have hI' (f : ℕ → ℚ) : Q.pair I f = Q.read f := by
      simp only [Packet.pair,Packet.read,I,sum_singleton,mul_one,one_mul]
    have hCount : B a x P w 1 S = C := by
      simp only [B,C,mul_one]
      exact sum_congr rfl fun d hd => by rw [clear_quotient (hp d hd).1]
    have hScale : X x P w * density S = M := by unfold X M; ring
    rw [hI',read_debt]
    change (if neg then (1-fine_fee neg s)*(X x P w * density S)-B a x P w 1 S else
      B a x P w 1 S-(1+fine_fee neg s)*(X x P w * density S)) = _
    rw [hScale,hCount]
  have h₁ := hh true
  have h₂ := hh false
  rw [read,if_pos rfl] at h₁
  rw [read,if_neg (by decide)] at h₂
  exact ⟨sub_le_comm.mp h₁,sub_le_iff_le_add'.mp h₂⟩

end Legendre.LinearSieve.Factor
