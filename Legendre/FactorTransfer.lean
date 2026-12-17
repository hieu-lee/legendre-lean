import Legendre.FactorProfile

/-!
# Consecutive-square specialization of the two-channel sieve

Normalize exponents by k, with t ≥ 10000k. The signed depth 12480k
includes both the unconditional root count and the price of an arbitrary
bounded family of outer prime labels. The same mask is used on every row.
-/

open Finset
namespace Legendre.LinearSieve.Factor
open Legendre.Rough Legendre.Reciprocal

private def unit : Packet := ⟨{1},fun _ => 1,by simp⟩

private theorem unit_ok (U : ℕ) : unit.Fits U U 1 := by
  refine ⟨by norm_num,le_rfl,?_,?_⟩
  · simp [unit]
  · intro m _ _
    simp [unit,filter_singleton]

private theorem transfer {k n a x r l s e : ℕ} (hk : 1000000000 ≤ k)
    (seg : Segment k n a x r) (hl : 1 ≤ l) (hu : l ≤ 10000)
    (hs : 2 ≤ s) (hs' : s ≤ 5120) (he : e ≤ 9997) (h : l*s+320*e ≤ 320*12480)
    {P : Packet} {T : ℚ} (hP : P.Fits (9997*k) (9997*k-e*k) T)
    (hw : T ≤ (Nat.log 2 n:ℚ)^2) (neg : Bool) :
    P.read (debt neg (fine_fee neg s) a x (through (2^(l*k)))) ≤
      x/(Nat.log 2 n:ℚ)^5 := by
  have ht := seg.deep
  have ha : admissible (Nat.log 2 n) (k+r) (2500*k) (9997*k) := by right; omega
  have hl' : 40 ≤ l*k := by have := Nat.mul_le_mul_right k hl; omega
  have hlt : l*k ≤ Nat.log 2 n := by have := Nat.mul_le_mul_right k hu;omega
  have hr := Room.initial (by omega : 2000000 ≤ k) hs' he h
  have hh := profile hk seg hl' hlt hs (by omega) ha le_rfl (by omega) (by omega)
    hP (unit_ok (2500*k)) (by simpa using hw) hr (S:=through (2^(l*k)))
    (fun _ hx => (mem_filter.mp hx).2) (fun _ hx => (mem_Ioc.mp (mem_filter.mp hx).1).2) neg
  simpa only [Packet.pair,unit,Packet.read,sum_singleton,one_mul,mul_one] using hh

theorem root {k n a x r l s : ℕ} (hk : 1000000000 ≤ k)
    (seg : Segment k n a x r) (hl : 1 ≤ l) (hu : l ≤ 10000)
    (hs : 2 ≤ s) (hs' : s ≤ 5120) (h : l*s ≤ 320*12480) :
    let S := through (2^(l*k))
    let M := (x:ℚ)*density S
    let C := ((sift S a (a+x)).card:ℚ)
    let E := x/(Nat.log 2 n:ℚ)^5
    (1-fine_fee true s)*M - E ≤ C ∧ C ≤ (1+fine_fee false s)*M + E := by
  intro S M C E
  have hh : unit.Fits (9997*k) (9997*k-0*k) 1 := by simpa using unit_ok (9997*k)
  have ht : 1 ≤ Nat.log 2 n := by have := seg.deep; omega
  have hf := transfer hk seg hl hu hs hs' (by decide : 0 ≤ 9997)
    (by simpa using h) hh (one_le_pow₀ (by exact_mod_cast ht))
  have h₁ := hf true
  have h₂ := hf false
  simp only [unit,Packet.read,sum_singleton,one_mul,debt,if_true,Bool.false_eq_true,if_false,
    Nat.cast_one,div_one,Nat.div_one] at h₁ h₂
  exact ⟨sub_le_comm.mp h₁,sub_le_iff_le_add'.mp h₂⟩

theorem outer {k n a x r l s e : ℕ} (hk : 1000000000 ≤ k)
    (seg : Segment k n a x r) (hl : 1 ≤ l) (hu : l ≤ 10000)
    (hs : 2 ≤ s) (hs' : s ≤ 5120) (he : e ≤ 9997) (h : l*s+320*e ≤ 320*12480)
    {P : Finset ℕ} {w : ℕ → ℚ} (hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2^(e*k))
    (hw : ∀ p ∈ P, 0 ≤ w p ∧ |w p| ≤ 1) :
    let S := through (2^(l*k))
    let M := X x P w * density S
    let C := B a x P w 1 S
    let E := x/(Nat.log 2 n:ℚ)^5
    (1-fine_fee true s)*M - E ≤ C ∧ C ≤ (1+fine_fee false s)*M + E := by
  intro S M C E
  let t := Nat.log 2 n
  let Q : Packet := ⟨P,w,fun p h => (hw p h).1⟩
  have hdeep := seg.deep
  have ht : 1 ≤ t := by unfold t; omega
  have ht' : (1:ℚ) ≤ t := by exact_mod_cast ht
  have hc : Q.Fits (9997*k) (9997*k-e*k) t := by
    refine ⟨zero_lt_one.trans_le ht',Nat.sub_le _ _,?_,?_⟩
    · intro p h
      refine ⟨(hp p h).1.pos,(Nat.mul_le_mul_right _ (hp p h).2).trans ?_⟩
      rw [←pow_add,Nat.add_sub_of_le (Nat.mul_le_mul_right k he)]
    · intro m hm hm'
      have hmt : m ≤ 2^t :=
        hm'.trans (Nat.pow_le_pow_right (by decide) (by unfold t; omega))
      have hc := Packet.Fits.budget (R:=P) (fun p hx => (hp p hx).1) hm hmt
      refine le_trans (sum_le_sum (g:=fun _ => (1:ℚ)) fun p h =>
        (le_abs_self _).trans (hw p (mem_filter.mp h).1).2) ?_
      rw [sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast hc
  have hf := transfer hk seg hl hu hs hs' he h hc
    (by rw [pow_two]; exact le_mul_of_one_le_right (Nat.cast_nonneg _) ht')
  have h₁ := hf true
  have h₂ := hf false
  simp only [read_debt,if_true,Bool.false_eq_true,if_false] at h₁ h₂
  exact ⟨sub_le_comm.mp h₁,sub_le_iff_le_add'.mp h₂⟩

end Legendre.LinearSieve.Factor
