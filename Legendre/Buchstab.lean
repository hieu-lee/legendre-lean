import Legendre.P2Base
import Legendre.Distribution

/-!
# Lifting a signed sieve through successive prime shells

Start well below the desired sieving threshold. For each new shell, the
averaged quotient estimate pays for labels lost to that shell. Compare
this loss with the *new* Euler product before paying for the next one.
Only 64 local transitions are needed; each is certified over the rationals.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough Legendre.Repeated Legendre.Reciprocal

private def mass (n k l : ℕ) := (2:ℚ)*n*density (through (2^(l*k)))

private theorem mass_nonneg (n k l : ℕ) : 0 ≤ mass n k l :=
  mul_nonneg (by positivity) (density_pos (fun _ h => (mem_filter.mp h).2)).le

private theorem product_upper {P : Finset ℕ} (hp : primes P) :
    (1+∑ p ∈ P, 1/(p:ℚ))*density P ≤ 1 := by
  induction P using Finset.induction_on with
  | empty => simp [density]
  | @insert p P h ih =>
    have hP : primes P := fun q hq => hp q (mem_insert_of_mem hq)
    have h₁ : 0 ≤ (∑ q ∈ P, 1/(q:ℚ)) := by positivity
    have h₂ : (1+ (1/(p:ℚ) + ∑ q ∈ P, 1/(q:ℚ)))*(1-1/p) ≤ 1+∑ q ∈ P, 1/(q:ℚ) := by
      nlinarith only [sq_nonneg (1/(p:ℚ)),mul_nonneg h₁ (by positivity : 0 ≤ 1/(p:ℚ))]
    rw [sum_insert h,density_insert h,← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h₂ (density_pos hP).le).trans (ih hP)

private theorem update {a b F r R M N A B : ℚ} (ha : a ≤ 1) (hb : 0 ≤ b)
    (hf : 1 ≤ F) (hr : 0 ≤ r) (hu : r ≤ R)
    (hstep : b ≤ (a-F*R-1/100000)*(1+R)) (hn : 0 ≤ N)
    (hm : (1+r)*N ≤ M) (hlo : a*M ≤ A)
    (hcut : A ≤ B + (F*M*r + M/100000)) :
    b*N ≤ B := by
  have hh : b ≤ (a-F*r-1/100000)*(1+r) := by
    refine hstep.trans ?_
    have h₁ : 0 ≤ F-a+1/100000+F*(R+r) := by
      have := zero_le_one.trans hf
      have := hr.trans hu
      exact add_nonneg (by linarith) (by positivity)
    linarith only [mul_nonneg (sub_nonneg.mpr hu) h₁]
  have hp := nonneg_of_mul_nonneg_left (hb.trans hh) (by linarith : 0 < 1+r)
  refine (mul_le_mul_of_nonneg_right hh hn).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hm hp).trans ?_
  linarith only [hlo,hcut]

private def shellCost (l u : ℕ) : ℚ := ((u-l:ℕ):ℚ)/l + 1/1000000

private theorem step {k n l u s v : ℕ} (hk : 2000000 ≤ k) (hn : 0 < n)
    (ht : Nat.log 2 n ≤ 10001*k) (hl : 1 ≤ l) (hu : l ≤ u)
    (hs : 2 ≤ s) (hv : l*s + 40 ≤ 40*v)
    (hadm : admissible (Nat.log 2 n) k (u*k) (v*k)) (hc : ChildBounds k n l)
    {a b : ℚ} (ha : a ≤ 1) (hb : 0 ≤ b)
    (hstep : b ≤ (a-(1+fee false s)*shellCost l u-1/100000)*(1+shellCost l u))
    (hbase : a*mass n k l ≤ (clean n (2^(l*k))).card) :
    b*mass n k u ≤ (clean n (2^(u*k))).card := by
  let S := through (2^(l*k))
  let T := through (2^(u*k))
  let P := T \ S
  let r := ∑ p ∈ P, 1/(p:ℚ)
  let A := clean n (2^(l*k))
  let B := clean n (2^(u*k))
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
  have hk₁ : k ≤ l*k := Nat.le_mul_of_pos_left k hl
  have hu' : r ≤ shellCost l u := by
    refine (FactorShell.reciprocal (by omega) hsl hp).trans ?_
    have he : u*k-l*k = (u-l)*k := (Nat.sub_mul _ _ _).symm
    rw [he,shellCost]
    push_cast
    have h₁ : (2000000:ℚ) ≤ k := by exact_mod_cast hk
    have h₂ : (1:ℚ) ≤ l := by exact_mod_cast hl
    have h₃ : (0:ℚ) < k := by linarith
    have h₄ : (0:ℚ) < l := by linarith
    field_simp
    linarith only [mul_le_mul h₂ h₁ (by norm_num) h₄.le]
  have hmass : (1+r)*mass n k u ≤ mass n k l := by
    have hmul : density P * density S = density T := prod_sdiff hsub
    have he : mass n k u = density P * mass n k l := by
      change 2*(n:ℚ)*density T = density P * (2*n*density S)
      rw [← hmul,mul_left_comm]
    rw [he,← mul_assoc]
    exact mul_le_of_le_one_left (mass_nonneg _ _ _) (product_upper (fun p h => (hp p h).1))
  refine update (A:=A.card) ha hb (le_add_of_nonneg_right (fee_nonneg false s))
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
  have hre := divisor_remainder (by omega) hn ht hadm
    (fun p h => ⟨(hp p h).1.one_lt,(hp p h).2.2⟩) (w:=fun _ => 1) (by simp)
  have hcut := hc s v hs hv P (fun _ => 1) (fun p h => ⟨(hp p h).1.pos,zero_le_one⟩) hre
  simp only [one_mul] at hcut
  exact hc'.trans (add_le_add_right hcut _)

private def level (j : ℕ) := 1996 + 1338*j/64
private def depth (j : ℕ) := (19998-level (j+1))/2
private def steps (j : ℕ) := 40*(depth j-1)/level j

/-- Lower multipliers in millionths; only the one-step inequalities
matter. No values of n are tested. -/
private def floorRate (j : ℕ) : ℚ :=
  (([997531,997314,997072,996819,996555,996277,995985,995676,995349,995002,
     994633,994274,993868,993434,992985,992504,992006,991471,990895,990298,
     989654,988986,988328,987578,986799,985956,985079,984167,983218,982189,
     981118,980002,978840,977641,976326,974955,973526,972036,970482,968862,
     967172,965409,963573,961756,959771,957710,955573,953359,951067,948696,
     946245,943714,941101,938406,935762,932899,930037,927090,924057,920937,
     917729,914432,911135,907748,904270] : List ℕ).getD j 0 : ℚ)/1000000

private theorem certificate :
    ∀ j : Fin 64,
      let l := level j
      let u := level (j.val+1)
      let s := steps j
      let v := depth j
      1 ≤ l ∧ l ≤ u ∧ l ≤ 4000 ∧ 2 ≤ s ∧ l*s+40 ≤ 40*v ∧
      3*v+4*u+7 ≤ 40000 ∧ 2*v+u+2 ≤ 20000 ∧
      floorRate j ≤ 1 ∧ 0 ≤ floorRate (j.val+1) ∧
      floorRate (j.val+1) ≤
        (floorRate j-(1+fee false s)*shellCost l u-1/100000)*(1+shellCost l u) := by
  decide +kernel

/-- Lifting the lower estimate from the initial mask through 2^(1996k)
beats direct sieving through 2^(3334k) at the same distribution level. -/
theorem lifted_base : ∃ K : ℕ, ∀ k n : ℕ, K ≤ k →
    2^(10000*k) ≤ n → n < 2^(10001*k) →
    (9042/10000:ℚ)*((2:ℚ)*n*density (through (2^(3334*k)))) ≤ (clean n (2^(3334*k))).card ∧
      ChildBounds k n 3334 := by
  obtain ⟨K,h⟩ := calibrated
  refine ⟨K+2000000,?_⟩
  intro k n hk hn hu
  have hn0 := lt_of_lt_of_le (by positivity) hn
  have ht := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  have ht' : Nat.log 2 n ≤ 10001*k := (Nat.log_lt_of_lt_pow hn0.ne' hu).le
  have hc := h k n (by omega) hn
  have hh (j : ℕ) (hj : j ≤ 64) :
      floorRate j * mass n k (level j) ≤ (clean n (2^(level j*k))).card := by
    induction j with
    | zero =>
      have he : floorRate 0 ≤ 1-fee true 200-1/100000 := by decide +kernel
      exact (mul_le_mul_of_nonneg_right he (mass_nonneg _ _ _)).trans
        ((hc (level 0) (by decide) (by decide)).1 200 (by decide) (by decide))
    | succ j ih =>
      have he := certificate ⟨j,by omega⟩
      simp only at he
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,ha,hb,hstep⟩ := he
      have hadm : admissible (Nat.log 2 n) k (level (j+1)*k) (depth j*k) := by
        have h₈ := Nat.mul_le_mul_right k h₆
        have h₉ := Nat.mul_le_mul_right k h₇
        simp only [add_mul,mul_assoc] at h₈ h₉
        right
        omega
      exact step (by omega) hn0 ht' h₁ h₂ h₄ h₅ hadm (hc _ h₁ h₃).2 ha hb hstep (ih (by omega))
  refine ⟨?_,(hc _ (by decide) (by decide)).2⟩
  have he : (9042/10000:ℚ) ≤ floorRate 64 := by decide +kernel
  exact (mul_le_mul_of_nonneg_right he (mass_nonneg _ _ _)).trans (hh 64 le_rfl)

end Legendre.LinearSieve
