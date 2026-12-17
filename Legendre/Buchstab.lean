import Legendre.P2Base
import Legendre.Distribution

/-!
# Lifting a signed sieve through successive prime shells

Start well below the desired sieving threshold. For each new shell, the
averaged quotient estimate pays for labels lost to that shell. Compare
this loss with the *new* Euler product before paying for the next one.
Three cutoffs trade density for roughness. The highest uses a finer grid;
every transition is certified over the rationals.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough Legendre.Repeated Legendre.Reciprocal

/-- Squarefree rough labels in an arbitrary finite sample. -/
def samples (I : Finset ℕ) (z : ℕ) :=
  (I.filter fun m => ∀ p ∈ through z, ¬p ∣ m).filter Squarefree

/-- All cofactor prices needed by the three lifting schedules. The volume X
is the number of positions for a consecutive segment. For a reduced
progression it also compensates for the primes dividing the modulus. -/
def ShellBounds (k n r l : ℕ) (I : Finset ℕ) (X : ℚ) : Prop :=
  let A := samples I (2^(l*k))
  let M := X*density (through (2^(l*k)))
  ∀ s v u : ℕ, 2 ≤ s → l*s + 320 ≤ 320*v →
    admissible (Nat.log 2 n) (k+r) u (v*k) →
    ∀ (P : Finset ℕ) (w : ℕ → ℚ),
    (∀ p ∈ P, p.Prime ∧ 2^(l*k) < p ∧ p ≤ 2^u ∧ 0 ≤ w p ∧ |w p| ≤ 1) →
    (∑ p ∈ P, w p*(A.filter (p ∣ ·)).card) ≤
      (1+fine_fee false s)*M*(∑ p ∈ P, w p/p) + M/10000000

/-- Common hypotheses discharged below for genuine segments and, with
a coprime divisor remainder, for arbitrary reduced progressions. -/
structure SieveData (k n r : ℕ) (I : Finset ℕ) (X : ℚ) : Prop where
  deep : 20000*k+3*r ≤ 2*Nat.log 2 n
  vol : 0 ≤ X
  estimates : ∀ l : ℕ, 1000 ≤ l → l ≤ 4500 →
    (∀ s : ℕ, 2 ≤ s → l*s+320 ≤ 3200000 →
      (1-fine_fee true s-1/10000000)*(X*density (through (2^(l*k)))) ≤
        (samples I (2^(l*k))).card) ∧ ShellBounds k n r l I X

theorem segment_data {k n a x r : ℕ} (hk : 1000000 ≤ k) (seg : Segment k n a x r) :
    SieveData k n r (Ioc a (a+x)) (x:ℚ) := by
  refine ⟨seg.deep,Nat.cast_nonneg _,?_⟩
  intro l hl hu
  obtain ⟨ha,hc⟩ := calibrated k n a x r hk seg l hl hu
  refine ⟨ha,?_⟩
  intro s v u hs hv hadm P w hp
  refine hc s v hs hv P w (fun p h => ⟨(hp p h).1.pos,(hp p h).2.2.2.1⟩) ?_
  exact divisor_remainder (by omega) seg hadm
    (fun p h => ⟨(hp p h).1.one_lt,(hp p h).2.2.1⟩) (fun p h => (hp p h).2.2.2.2)

private def mass (x : ℚ) (k l : ℕ) := x*density (through (2^(l*k)))

private theorem mass_nonneg {x : ℚ} (hx : 0 ≤ x) (k l : ℕ) : 0 ≤ mass x k l :=
  mul_nonneg hx (density_pos (fun _ h => (mem_filter.mp h).2)).le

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

private theorem step {k n l u s v r₀ : ℕ} {I : Finset ℕ} {x : ℚ} (hk : 1000000 ≤ k)
    (hx : 0 ≤ x) (hl : 1000 ≤ l) (hu : l ≤ u)
    (hs : 2 ≤ s) (hv : l*s + 320 ≤ 320*v)
    (hadm : admissible (Nat.log 2 n) (k+r₀) (u*k) (v*k)) (hc : ShellBounds k n r₀ l I x)
    {a b : ℚ} (ha : a ≤ 1) (hb : 0 ≤ b)
    (hstep : b ≤ (a-(1+fine_fee false s)*shellCost l u-1/10000000)*gain (shellCost l u))
    (hbase : a*mass x k l ≤ (samples I (2^(l*k))).card) :
    b*mass x k u ≤ (samples I (2^(u*k))).card := by
  let S := through (2^(l*k))
  let T := through (2^(u*k))
  let P := T \ S
  let r := ∑ p ∈ P, 1/(p:ℚ)
  let A := samples I (2^(l*k))
  let B := samples I (2^(u*k))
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
      change x*density T = density P * (x*density S)
      rw [← hmul,mul_left_comm]
    rw [he,← mul_assoc]
    exact mul_le_of_le_one_left (mass_nonneg hx _ _) (product_upper (fun p h => (hp p h).1))
  refine update (A:=A.card) ha hb (le_add_of_nonneg_right (fine_fee_nonneg false s))
    (by unfold r; positivity) hu' hstep (mass_nonneg hx _ _) hmass hbase ?_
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
  have hcut := hc s v _ hs hv hadm P (fun _ => 1) (fun p h =>
    ⟨(hp p h).1,(hp p h).2.1,(hp p h).2.2,zero_le_one,by simp⟩)
  simp only [one_mul] at hcut
  exact hc'.trans (add_le_add_right hcut _)

/-- Three sieve plans trade the lower factor threshold against the count. -/
inductive Regime where
  | regular
  | high
  | quarter

def cutoff : Regime → ℕ
  | .regular => 3334
  | .high => 4287
  | .quarter => 2501

/-- Certified lower proportions in the three regimes. -/
def retained : Regime → ℚ
  | .regular => 95071/100000
  | .high => 75617/100000
  | .quarter => 99625/100000

private def span : Regime → ℕ
  | .high => 150
  | _ => 70

private def level (reg : Regime) (j : ℕ) :=
  match reg with
  | .regular => 1843 + 1491*j/70
  | .high => 1830 + 2457*j/150
  | .quarter => 1784 + 717*j/70

private def depth (reg : Regime) (j : ℕ) :=
  min 9998 ((39993-4*level reg (j+1))/3)

private def steps (reg : Regime) (j : ℕ) :=
  320*(depth reg j-1)/level reg j

/-- Lower multipliers in ten-millionths; only the one-step inequalities
matter. No values of n are tested. -/
private def floorRate (reg : Regime) (j : ℕ) : ℚ :=
  let rows : List ℕ := match reg with
    | .regular => [9994054,9993259,9992460,9991654,9990770,9989944,9989105,9988180,9987305,
       9986410,9985418,9984467,9983486,9982468,9981335,9980233,9979081,9977796,
       9976530,9975205,9973721,9972248,9970696,9969065,9967238,9965413,9963487,
       9961346,9959205,9956938,9954415,9951881,9949151,9946220,9942903,9939518,
       9935895,9931791,9927611,9923131,9918080,9912925,9907423,9901549,9894960,
       9888259,9881100,9873114,9865029,9856434,9846845,9837129,9826795,9815865,
       9803666,9791362,9778341,9763886,9749296,9733943,9716941,9699943,9682151,
       9663555,9643204,9622968,9601896,9578915,9556232,9532679,9507167]
    | .high => [9994626,9994144,9993659,9993115,9992622,9992123,9991563,9991050,9990473,
       9989941,9989399,9988789,9988221,9987637,9986980,9986362,9985665,9985006,
       9984324,9983555,9982821,9982059,9981199,9980371,9979438,9978538,9977597,
       9976537,9975512,9974357,9973230,9972056,9970732,9969441,9968092,9966579,
       9965105,9963451,9961837,9960147,9958262,9956418,9954464,9952250,9950043,
       9947555,9945084,9942475,9939518,9936592,9933295,9930011,9926560,9922671,
       9918815,9914761,9910220,9905713,9900665,9895681,9890439,9884568,9878768,
       9872701,9865907,9859230,9851753,9844402,9836710,9828145,9819722,9810906,
       9801090,9791431,9780737,9770212,9759192,9746991,9735064,9721819,9708899,
       9695509,9680764,9666419,9651589,9635299,9619556,9602285,9585538,9568355,
       9549538,9531395,9512803,9492473,9472892,9451582,9431071,9410088,9387274,
       9365333,9341491,9318573,9295159,9269736,9245399,9220551,9193681,9167883,
       9139994,9113227,9086013,9056606,9028395,8999724,8968754,8939150,8907179,
       8876624,8845587,8812079,8780063,8747550,8712458,8678936,8642871,8608424,
       8573456,8535841,8499921,8461171,8424280,8386952,8346690,8308364,8269475,
       8227658,8187855,8144935,8104084,8062760,8018333,7976051,7933283,7887307,
       7843554,7796521,7751764,7706497,7657840,7611539,7561771]
    | .quarter => [9996323,9996122,9995920,9995717,9995513,9995270,9995063,9994854,9994643,
       9994393,9994178,9993960,9993740,9993479,9993252,9993022,9992788,9992512,
       9992270,9992023,9991772,9991476,9991214,9990946,9990672,9990351,9990064,
       9989770,9989468,9989115,9988797,9988469,9988133,9987741,9987385,9987018,
       9986641,9986252,9985799,9985386,9984959,9984519,9984009,9983539,9983055,
       9982554,9981976,9981442,9980892,9980325,9979671,9979065,9978439,9977793,
       9977050,9976358,9975648,9974915,9974072,9973289,9972480,9971649,9970695,
       9969807,9968895,9967952,9966876,9965874,9964843,9963777,9962562]
  (rows.getD j 0 : ℚ) / 10000000

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
private theorem certificate :
    ∀ reg : Regime, ∀ j : Fin (span reg),
      let l := level reg j
      let u := level reg (j.val+1)
      let s := steps reg j
      let v := depth reg j
      1000 ≤ l ∧ l ≤ u ∧ l ≤ 4500 ∧ 2 ≤ s ∧ l*s+320 ≤ 320*v ∧
      3*v+4*u+7 ≤ 40000 ∧ v+1 ≤ 10000 ∧
      floorRate reg j ≤ 1 ∧ 0 ≤ floorRate reg (j.val+1) ∧
      floorRate reg (j.val+1) ≤
        (floorRate reg j-(1+fine_fee false s)*shellCost l u-1/10000000)*gain (shellCost l u) := by
  intro reg
  cases reg <;> decide +kernel

/-- Lift any schedule using the same sample and the same effective
volume at every level, including the terminal cofactor estimates. -/
theorem lift_samples (reg : Regime) {k n r₀ : ℕ} {I : Finset ℕ} {x : ℚ}
    (hk : 1000000 ≤ k) (data : SieveData k n r₀ I x) :
    retained reg*(x*density (through (2^(cutoff reg*k)))) ≤
      (samples I (2^(cutoff reg*k))).card ∧ ShellBounds k n r₀ (cutoff reg) I x := by
  have ht := data.deep
  have hx := data.vol
  have hc := data.estimates
  have hh (j : ℕ) (hj : j ≤ span reg) :
      floorRate reg j * mass x k (level reg j) ≤ (samples I (2^(level reg j*k))).card := by
    induction j with
    | zero =>
      let s := match reg with | .regular => 1736 | .high => 1748 | .quarter => 1793
      have he : floorRate reg 0 ≤ 1-fine_fee true s-1/10000000 := by
        unfold s
        cases reg <;> decide +kernel
      exact (mul_le_mul_of_nonneg_right he (mass_nonneg hx _ _)).trans
        ((hc (level reg 0) (by cases reg <;> decide) (by cases reg <;> decide)).1 s
          (by unfold s; cases reg <;> decide) (by unfold s; cases reg <;> decide))
    | succ j ih =>
      have he := certificate reg ⟨j,by omega⟩
      simp only at he
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,ha,hb,hstep⟩ := he
      have hadm : admissible (Nat.log 2 n) (k+r₀) (level reg (j+1)*k) (depth reg j*k) := by
        have h₈ := Nat.mul_le_mul_right k h₆
        have h₉ := Nat.mul_le_mul_right k h₇
        simp only [add_mul,mul_assoc,one_mul] at h₈ h₉
        right
        omega
      exact step hk hx h₁ h₂ h₄ h₅ hadm (hc _ h₁ h₃).2 ha hb hstep (ih (by omega))
  refine ⟨?_,(hc _ (by cases reg <;> decide) (by cases reg <;> decide)).2⟩
  have he : retained reg ≤ floorRate reg (span reg) := by cases reg <;> decide +kernel
  rw [show cutoff reg = level reg (span reg) by cases reg <;> decide]
  exact (mul_le_mul_of_nonneg_right he (mass_nonneg hx _ _)).trans (hh (span reg) le_rfl)

/-- Uniform lifting from a small initial mask to any final cutoff. -/
theorem lifted_base (reg : Regime) : ∀ k n a₀ x r₀ : ℕ, 1000000 ≤ k → Segment k n a₀ x r₀ →
    retained reg*((x:ℚ)*density (through (2^(cutoff reg*k)))) ≤
      (clipped a₀ x (2^(cutoff reg*k))).card ∧ ChildBounds k n (cutoff reg) a₀ x := by
  intro k n a₀ x r₀ hk seg
  exact ⟨(lift_samples reg hk (segment_data hk seg)).1,
    (calibrated k n a₀ x r₀ hk seg _ (by cases reg <;> decide) (by cases reg <;> decide)).2⟩

end Legendre.LinearSieve
