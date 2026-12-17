import Legendre.FactorComposite

/-!
# Signed transfer to the common squarefree sample

There are few labels lost to repeated factors. Bounding the outer divisor
fiber before subtracting those labels retains a uniform error cost.
-/

open Finset
namespace Legendre.LinearSieve.Factor
open Legendre.Rough Legendre.Repeated

private theorem scale {k t : ℕ} (hk : 200 ≤ k) (ht : t ≤ 11000*k) :
    4 * 2^23 * t^5 ≤ 2^k := by
  have hh {j : ℕ} (hj : 40 ≤ j) : 32*11000*(5*j+5) ≤ 2^j := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j _ ih => rw [pow_succ]; omega
  have h : 32*t ≤ 2^(k/5) := le_trans (by omega) (hh (by omega))
  have hg := Nat.pow_le_pow_left h 5
  rw [mul_pow,←pow_mul] at hg
  exact hg.trans (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self k 5))

theorem loss {k n a x r l : ℕ} (hk : 1000000000 ≤ k) (seg : Segment k n a x r)
    (hl : 1000 ≤ l) :
    let z := 2^(l*k)
    let L := sift (through z) a (a+x) \ clipped a x z
    ((L.card:ℚ)*2^23) ≤ x/(Nat.log 2 n:ℚ)^5 := by
  intro z L
  have ht := seg.deep
  have hr : r ≤ 700*k := by have := seg.top; omega
  have hcube : (2^(k+r))^3 ≤ n := by
    rw [← Nat.pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (by omega)).trans seg.low
  have hs : hits n z n ⊆ hits n (2^(k+r)) n := by
    rintro ⟨d,r'⟩ h
    obtain ⟨h₁,h₂⟩ := mem_hits.mp h
    exact mem_hits.mpr ⟨(Nat.pow_le_pow_right (by decide)
      (by have := Nat.mul_le_mul_right k hl; omega : k+r ≤ l*k)).trans_lt h₁,h₂⟩
  have hsub : L ⊆ (hits n z n).image reconstruct := by
    intro m hm
    obtain ⟨hm,hc⟩ := mem_sdiff.mp hm
    obtain ⟨hi,hp⟩ := mem_filter.mp hm
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hi
    have hu : m ∈ sift (through z) (n^2) (n^2+2*n) :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨seg.left.trans_lt ha,hb.trans seg.right⟩,hp⟩
    exact (mem_union.mp (lost_covered n z hu)).resolve_left fun h =>
      hc (mem_filter.mpr ⟨hm,(mem_filter.mp h).2⟩)
  have hc := (card_le_card hsub).trans (card_image_le.trans (card_le_card hs))
  have hsize : 2^(k+r)*L.card ≤ 4*n := by
    refine (Nat.mul_le_mul_left _ hc).trans ?_
    have := joint_bound n (2^(k+r)) (by positivity)
    omega
  have hm : 2^k * L.card ≤ 4*x := by
    refine Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2^r)
    rw [mul_right_comm, ← pow_add, mul_assoc 4]
    exact hsize.trans (Nat.mul_le_mul_left 4 seg.width)
  have h' : L.card*2^23*(Nat.log 2 n)^5 ≤ x := by
    refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 4)
    rw [show 4*(L.card*2^23*(Nat.log 2 n)^5) = (4*2^23*(Nat.log 2 n)^5)*L.card by ring]
    exact (Nat.mul_le_mul_right _ (scale (by omega : 200 ≤ k) seg.top)).trans hm
  have ht' : 0 < (Nat.log 2 n:ℚ) := by exact_mod_cast (show 0 < Nat.log 2 n by omega)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast h'

theorem discard {k n a x r l : ℕ} (hk : 1000000000 ≤ k) (seg : Segment k n a x r)
    (hl : 1000 ≤ l)
    {P : Finset ℕ} {w : ℕ → ℚ} (hp : ∀ d ∈ P, Clear (2^(l*k)) d)
    (hw : ∀ d ∈ P, w d ≤ 1) :
    let z := 2^(l*k)
    let A := sift (through z) a (a+x)
    let C := clipped a x z
    (∑ d ∈ P, w d*(A.filter (d ∣ ·)).card) ≤
      (∑ d ∈ P, w d*(C.filter (d ∣ ·)).card) + x/(Nat.log 2 n:ℚ)^5 := by
  intro z A C
  let L := A \ C
  have hh : C ⊆ A := filter_subset _ _
  have hb (m : ℕ) (hm : m ∈ L) :
      (∑ d ∈ P with d ∣ m, w d) ≤ 2^23 := by
    obtain ⟨ha,hb⟩ := mem_Ioc.mp (mem_filter.mp (mem_sdiff.mp hm).1).1
    have hm' : m ≤ 2^(l*k*23) := by
      have hmm : m ≤ (n+1)^2 := (hb.trans seg.right).trans (by nlinarith)
      have hh' : n+1 ≤ 2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by decide) _
      refine (hmm.trans (Nat.pow_le_pow_left hh' 2)).trans ?_
      rw [←pow_mul]
      exact Nat.pow_le_pow_right (by decide)
        (by have := seg.top; have := Nat.mul_le_mul_right k hl; omega)
    have hc := clear_card (by omega) (by omega) hm' hp (by omega)
    refine le_trans (sum_le_sum (g:=fun _ => (1:ℚ)) fun d hd =>
        hw d (mem_filter.mp hd).1) ?_
    rw [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hc
  have he (I : Finset ℕ) :
      (∑ d ∈ P, w d*(I.filter (d ∣ ·)).card) = ∑ m ∈ I, ∑ d ∈ P with d ∣ m, w d := by
    simp only [sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun d _ => by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
  rw [he,he,← sum_sdiff hh,add_comm]
  refine add_le_add_right ((sum_le_sum hb).trans ?_) _
  rw [sum_const,nsmul_eq_mul]
  exact loss hk seg hl

/-- Both signs for arbitrary squarefree products on the clipped sample. -/
theorem clipped_products {k n a x r l s e : ℕ} (hk : 1000000000 ≤ k)
    (seg : Segment k n a x r) (hl : 1000 ≤ l) (hu : l ≤ 10000)
    (hs : 2 ≤ s) (hs' : s ≤ 5120) (he : e ≤ 9997) (h : l*s+320*e ≤ 320*12480)
    {P : Finset ℕ} {w : ℕ → ℚ} (hp : ∀ d ∈ P, Clear (2^(l*k)) d ∧ d ≤ 2^(e*k))
    (hw : ∀ d ∈ P, 0 ≤ w d ∧ w d ≤ 1) :
    let z := 2^(l*k)
    let M := (x:ℚ)*density (through z)*(∑ d ∈ P, w d/d)
    let C := ∑ d ∈ P, w d*((clipped a x z).filter (d ∣ ·)).card
    let E := x/(Nat.log 2 n:ℚ)^5
    (1-fine_fee true s)*M - 2*E ≤ C ∧ C ≤ (1+fine_fee false s)*M + E := by
  intro z M C E
  obtain ⟨h₁,h₂⟩ := products hk seg hl hu hs hs' he h hp hw
  constructor
  · have hh := discard hk seg hl (fun d hd => (hp d hd).1) (fun d hd => (hw d hd).2)
    dsimp only [z,M,C,E] at *
    linarith only [h₁,hh]
  · refine le_trans ?_ h₂
    exact sum_le_sum fun d hd => mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))) (hw d hd).1

end Legendre.LinearSieve.Factor
