import Legendre.FactorClipped
import Legendre.MaxShift.Transfer

/-! Transport of the clipped rough-product budget to the certified Max126
mixed-grid profile. Based on FactorComposite.products and FactorClipped.discard;
only the analytic grid and its room change. -/
open Finset
namespace Legendre.LinearSieve.Factor
open Legendre.Rough Legendre.Reciprocal Legendre.Repeated

private theorem products126 {k n a x r l s e : ℕ} (hk : 1000000000 ≤ k)
    (seg : Segment k n a x r) (width : n ≤ x*2^k) (hl : 1000 ≤ l) (hu : l ≤ 10000)
    (hs : 2 ≤ s) (hs' : s ≤ 5120) (he : e ≤ 9997) (h : l*s+320*e ≤ 320*12600)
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
  have hI : I.Fits (2620*k) (2620*k) 1 := by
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
  have ha : Legendre.SquareShift.Cap k (2620*k) (9997*k) := Or.inr ⟨le_rfl,le_rfl⟩
  have hl' : 40 ≤ l*k := by have := Nat.mul_le_mul_right k hl; omega
  have hlt : l*k ≤ Nat.log 2 n := by have := Nat.mul_le_mul_right k hu;omega
  have hr := Max126.start_room (by omega : 2000000 ≤ k) hs' he h
  have hw' : (1024:ℚ)*1 ≤ (Nat.log 2 n:ℚ)^2 := by
    have hh : (1024:ℚ) ≤ Nat.log 2 n := by exact_mod_cast (show 1024 ≤ Nat.log 2 n by omega)
    rw [mul_one,pow_two]
    exact hh.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
  have hh := Max126.profile hk seg width hl' hlt hs (by omega) ha le_rfl (by omega) (by omega)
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

theorem clipped126 {k n a x r l s e : ℕ} (hk : 1000000000 ≤ k)
    (seg : Segment k n a x r) (width : n ≤ x*2^k) (hl : 1000 ≤ l) (hu : l ≤ 10000)
    (hs : 2 ≤ s) (hs' : s ≤ 5120) (he : e ≤ 9997) (h : l*s+320*e ≤ 320*12600)
    {P : Finset ℕ} {w : ℕ → ℚ} (hp : ∀ d ∈ P, Clear (2^(l*k)) d ∧ d ≤ 2^(e*k))
    (hw : ∀ d ∈ P, 0 ≤ w d ∧ w d ≤ 1) :
    let z := 2^(l*k)
    let M := (x:ℚ)*density (through z)*(∑ d ∈ P, w d/d)
    let C := ∑ d ∈ P, w d*((clipped a x z).filter (d ∣ ·)).card
    let E := x/(Nat.log 2 n:ℚ)^5
    (1-fine_fee true s)*M - 2*E ≤ C ∧ C ≤ (1+fine_fee false s)*M + E := by
  intro z M C E
  obtain ⟨h₁,h₂⟩ := products126 hk seg width hl hu hs hs' he h hp hw
  constructor
  · have hh := discard hk seg hl (fun d hd => (hp d hd).1) (fun d hd => (hw d hd).2)
    dsimp only [z,M,C,E] at *
    linarith only [h₁,hh]
  · refine le_trans ?_ h₂
    exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))) (hw d hd).1

end Legendre.LinearSieve.Factor
