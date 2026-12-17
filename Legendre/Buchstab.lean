import Legendre.P2Base
import Legendre.Distribution

/-!
# Lifting a signed sieve through successive prime shells

Start well below the desired sieving threshold. For each new shell, the
averaged quotient estimate pays for labels lost to that shell. Compare
this loss with the *new* Euler product before paying for the next one.
Two cutoffs trade density for roughness. Both use the same 70-step proof,
with every transition certified over the rationals.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough Legendre.Repeated Legendre.Reciprocal

private def mass (x k l : ℕ) := (x:ℚ)*density (through (2^(l*k)))

private theorem mass_nonneg (x k l : ℕ) : 0 ≤ mass x k l :=
  mul_nonneg (by positivity) (density_pos (fun _ h => (mem_filter.mp h).2)).le

/-- The first three terms of the exponential series price the gain in
Euler density when a shell with reciprocal sum r is removed. -/
private def gain (r : ℚ) := 1+r+r^2/2

private theorem product_upper {P : Finset ℕ} (hp : primes P) :
    gain (∑ p ∈ P, 1/(p:ℚ))*density P ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp [density,gain]
  | @insert p P h ih =>
    have hP : primes P := fun q hq => hp q (mem_insert_of_mem hq)
    have h₂ (x y : ℚ) (hy : 0 ≤ y) : gain (y+x)*(1-y) ≤ gain x := by
      unfold gain
      linarith only [sq_nonneg y,mul_nonneg hy (sq_nonneg (x+y))]
    rw [sum_insert h,density_insert h,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right (h₂ _ _ (by positivity)) (density_pos hP).le).trans (ih hP)

private theorem update {a b F r R M N A B : ℚ} (ha : a ≤ 1) (hb : 0 ≤ b)
    (hf : 1 ≤ F) (hr : 0 ≤ r) (hu : r ≤ R)
    (hstep : b ≤ (a-F*R-1/10000000)*gain R) (hn : 0 ≤ N)
    (hm : gain r*N ≤ M) (hlo : a*M ≤ A)
    (hcut : A ≤ B + (F*M*r + M/10000000)) :
    b*N ≤ B := by
  have hh : b ≤ (a-F*r-1/10000000)*gain r := by
    refine hstep.trans ?_
    have h₁ : 0 ≤ F-a+1/10000000+(F-(a-1/10000000)/2)*(R+r)+
        F/2*(R^2+R*r+r^2) := by
      have := zero_le_one.trans hf
      have := hr.trans hu
      exact add_nonneg (add_nonneg (by linarith) (mul_nonneg (by linarith)
        (by positivity))) (by positivity)
    unfold gain
    linarith only [mul_nonneg (sub_nonneg.mpr hu) h₁]
  have hp := nonneg_of_mul_nonneg_left (hb.trans hh) (by unfold gain; positivity : 0 < gain r)
  refine (mul_le_mul_of_nonneg_right hh hn).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hm hp).trans ?_
  linarith only [hlo,hcut]

private def shellCost (l u : ℕ) : ℚ := ((u-l:ℕ):ℚ)/l + 1/1000000

private theorem step {k n l u s v a₀ x r₀ : ℕ} (hk : 1000000 ≤ k)
    (seg : Segment k n a₀ x r₀) (hl : 1000 ≤ l) (hu : l ≤ u)
    (hs : 2 ≤ s) (hv : l*s + 320 ≤ 320*v)
    (hadm : admissible (Nat.log 2 n) (k+r₀) (u*k) (v*k)) (hc : ChildBounds k n l a₀ x)
    {a b : ℚ} (ha : a ≤ 1) (hb : 0 ≤ b)
    (hstep : b ≤ (a-(1+fine_fee false s)*shellCost l u-1/10000000)*gain (shellCost l u))
    (hbase : a*mass x k l ≤ (clipped a₀ x (2^(l*k))).card) :
    b*mass x k u ≤ (clipped a₀ x (2^(u*k))).card := by
  let S := through (2^(l*k))
  let T := through (2^(u*k))
  let P := T \ S
  let r := ∑ p ∈ P, 1/(p:ℚ)
  let A := clipped a₀ x (2^(l*k))
  let B := clipped a₀ x (2^(u*k))
  have hsub : S ⊆ T := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨(mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2.trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k hu))⟩,hp⟩
  have hp : ∀ p ∈ P, p.Prime ∧ 2^(l*k) < p ∧ p ≤ 2^(u*k) := by
    intro p h
    obtain ⟨hT,hS⟩ := mem_sdiff.mp h
    obtain ⟨hI,hp⟩ := mem_filter.mp hT
    exact ⟨hp,lt_of_not_ge (fun hh => hS (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp.pos,hh⟩,hp⟩)),
      (mem_Ioc.mp hI).2⟩
  have hsl : l*k ≤ u*k := Nat.mul_le_mul_right _ hu
  have hk₁ : k ≤ l*k := Nat.le_mul_of_pos_left k (by omega)
  have hu' : r ≤ shellCost l u := by
    refine (FactorShell.reciprocal (by omega) hsl hp).trans ?_
    have he : u*k-l*k = (u-l)*k := (Nat.sub_mul _ _ _).symm
    rw [he,shellCost]
    push_cast
    have h₁ : (1000000:ℚ) ≤ k := by exact_mod_cast hk
    have h₂ : (1000:ℚ) ≤ l := by exact_mod_cast hl
    have h₃ : (0:ℚ) < k := by linarith
    have h₄ : (0:ℚ) < l := by linarith
    field_simp
    linarith only [mul_le_mul h₂ h₁ (by norm_num) h₄.le]
  have hmass : gain r*mass x k u ≤ mass x k l := by
    have hmul : density P * density S = density T := prod_sdiff hsub
    have he : mass x k u = density P * mass x k l := by
      change (x:ℚ)*density T = density P * (x*density S)
      rw [← hmul,mul_left_comm]
    rw [he,← mul_assoc]
    exact mul_le_of_le_one_left (mass_nonneg _ _ _) (product_upper (fun p h => (hp p h).1))
  refine update (A:=A.card) ha hb (le_add_of_nonneg_right (fine_fee_nonneg false s))
    (by unfold r; positivity) hu' hstep (mass_nonneg _ _ _) hmass hbase ?_
  have hcover : A ⊆ B ∪ P.biUnion (fun p => A.filter (p ∣ ·)) := by
    intro m hm
    obtain ⟨hs,hsq⟩ := mem_filter.mp hm
    obtain ⟨hi,hfree⟩ := mem_filter.mp hs
    by_cases h : ∀ p ∈ T, ¬p ∣ m
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hi,h⟩,hsq⟩)
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    have hh : p ∈ P := mem_sdiff.mpr ⟨hp,fun hh => hfree _ hh hd⟩
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,hh,mem_filter.mpr ⟨hm,hd⟩⟩)
  have hc' : (A.card:ℚ) ≤ B.card + ∑ p ∈ P, ((A.filter (p ∣ ·)).card:ℚ) := by
    exact_mod_cast (card_le_card hcover).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))
  have hre := divisor_remainder (by omega) seg hadm
    (fun p h => ⟨(hp p h).1.one_lt,(hp p h).2.2⟩) (w:=fun _ => 1) (by simp)
  have hcut := hc s v hs hv P (fun _ => 1) (fun p h => ⟨(hp p h).1.pos,zero_le_one⟩) hre
  simp only [one_mul] at hcut
  exact hc'.trans (add_le_add_right hcut _)

/-- The higher target raises the least prime factor at the expense of density. -/
def cutoff (high : Bool) : ℕ := if high then 4287 else 3334

/-- Certified lower proportions in the two regimes. -/
def retained (high : Bool) : ℚ := if high then 75130/100000 else 95071/100000

private def level (high : Bool) (j : ℕ) :=
  if high then 1909 + 2378*j/70 else 1843 + 1491*j/70

private def depth (high : Bool) (j : ℕ) :=
  min 9998 ((39993-4*level high (j+1))/3)

private def steps (high : Bool) (j : ℕ) :=
  320*(depth high j-1)/level high j

/-- Lower multipliers in ten-millionths; only the one-step inequalities
matter. No values of n are tested. -/
private def floorRate (high : Bool) (j : ℕ) : ℚ :=
  let rows : List ℕ := if high then
    [9990160,9988294,9986305,9984284,9982221,9980102,9977910,9975628,9973239,
     9970726,9968064,9965242,9962224,9959000,9955540,9951811,9947810,9943485,
     9938753,9933509,9927676,9921198,9914021,9906054,9897238,9887469,9876686,
     9864772,9851665,9837233,9821417,9804072,9785038,9764251,9741537,9716700,
     9690591,9661677,9630589,9597429,9562154,9524718,9485236,9443665,9399963,
     9354084,9306154,9256132,9203976,9149640,9093266,9034621,8973850,8911110,
     8846161,8779163,8709864,8638429,8564815,8489201,8411321,8331361,8249280,
     8165037,8078587,7989885,7898883,7805796,7710584,7612932,7513064]
  else
    [9994054,9993259,9992460,9991654,9990770,9989944,9989105,9988180,9987305,
     9986410,9985418,9984467,9983486,9982468,9981335,9980233,9979081,9977796,
     9976530,9975205,9973721,9972248,9970696,9969065,9967238,9965413,9963487,
     9961346,9959205,9956938,9954415,9951881,9949151,9946220,9942903,9939518,
     9935895,9931791,9927611,9923131,9918080,9912925,9907423,9901549,9894960,
     9888259,9881100,9873114,9865029,9856434,9846845,9837129,9826795,9815865,
     9803666,9791362,9778341,9763886,9749296,9733943,9716941,9699943,9682151,
     9663555,9643204,9622968,9601896,9578915,9556232,9532679,9507167]
  (rows.getD j 0 : ℚ) / 10000000

set_option maxHeartbeats 1600000 in
private theorem certificate :
    ∀ high : Bool, ∀ j : Fin 70,
      let l := level high j
      let u := level high (j.val+1)
      let s := steps high j
      let v := depth high j
      1000 ≤ l ∧ l ≤ u ∧ l ≤ 4500 ∧ 2 ≤ s ∧ l*s+320 ≤ 320*v ∧
      3*v+4*u+7 ≤ 40000 ∧ v+1 ≤ 10000 ∧
      floorRate high j ≤ 1 ∧ 0 ≤ floorRate high (j.val+1) ∧
      floorRate high (j.val+1) ≤
        (floorRate high j-(1+fine_fee false s)*shellCost l u-1/10000000)*gain (shellCost l u) := by
  decide +kernel

/-- Uniform lifting from a small initial mask to either final cutoff. -/
theorem lifted_base (high : Bool) : ∀ k n a₀ x r₀ : ℕ, 1000000 ≤ k → Segment k n a₀ x r₀ →
    retained high*((x:ℚ)*density (through (2^(cutoff high*k)))) ≤
      (clipped a₀ x (2^(cutoff high*k))).card ∧ ChildBounds k n (cutoff high) a₀ x := by
  intro k n a₀ x r₀ hk seg
  have ht := seg.deep
  have hc := calibrated k n _ _ _ hk seg
  have hh (j : ℕ) (hj : j ≤ 70) :
      floorRate high j * mass x k (level high j) ≤ (clipped a₀ x (2^(level high j*k))).card := by
    induction j with
    | zero =>
      let s := if high then 1676 else 1736
      have he : floorRate high 0 ≤ 1-fine_fee true s-1/10000000 := by
        unfold s
        cases high <;> decide +kernel
      exact (mul_le_mul_of_nonneg_right he (mass_nonneg _ _ _)).trans
        ((hc (level high 0) (by cases high <;> decide) (by cases high <;> decide)).1 s
          (by unfold s; cases high <;> decide) (by unfold s; cases high <;> decide))
    | succ j ih =>
      have he := certificate high ⟨j,by omega⟩
      simp only at he
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,ha,hb,hstep⟩ := he
      have hadm : admissible (Nat.log 2 n) (k+r₀) (level high (j+1)*k) (depth high j*k) := by
        have h₈ := Nat.mul_le_mul_right k h₆
        have h₉ := Nat.mul_le_mul_right k h₇
        simp only [add_mul,mul_assoc,one_mul] at h₈ h₉
        right
        omega
      exact step hk seg h₁ h₂ h₄ h₅ hadm (hc _ h₁ h₃).2 ha hb hstep (ih (by omega))
  refine ⟨?_,(hc _ (by cases high <;> decide) (by cases high <;> decide)).2⟩
  have he : retained high ≤ floorRate high 70 := by cases high <;> decide +kernel
  rw [show cutoff high = level high 70 by cases high <;> decide]
  exact (mul_le_mul_of_nonneg_right he (mass_nonneg _ _ _)).trans (hh 70 le_rfl)

end Legendre.LinearSieve
