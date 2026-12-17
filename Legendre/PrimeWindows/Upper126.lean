import Legendre.PrimeWindows.Atlas126

/-! The improved lower-dimensional invoice is tied to actual clipped labels,
not only to the scalar evaluation. -/
namespace Legendre.Atlas.R126
open Finset LinearSieve Rough WeightedLabels PrimeTransfer.Graded
variable {k n a x e l : ℕ} (b : Band k n a x)
include b

theorem upper_shell (hl : 1801 ≤ l) (le : l ≤ e) (cap : e ≤ 9997) :
    let S := shell (l*k) (e*k)
    let M := (x:ℚ)*density (through (2^(1801*k)))
    (∑ p ∈ S, (((A a x k).filter (p ∣ ·)).card:ℚ)) ≤
      high e * up l e * M + x/(Nat.log 2 n:ℚ)^5 := by
  intro S M
  have room : n ≤ x*2^k := b.width.trans (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left x (Nat.one_le_pow k 2 (by decide : 0<2)))
  have st : 2 ≤ budget e := by unfold budget; omega
  have smax : budget e ≤ 5120 := by unfold budget; omega
  have sh : 1801*budget e + 320*e ≤ 320*12600 := by unfold budget; omega
  have est := Factor.Max126.outer b.large b.seg room (by decide : 1 ≤ 1801) (by decide)
    st smax cap sh (P:=S) (w:=fun _ => 1)
    (fun p hp => ⟨(mem_filter.mp hp).2,(mem_Ioc.mp (mem_filter.mp hp).1).2⟩) (by intro _ _; norm_num)
  have fclear (p : ℕ) (hp : p∈S) : Factor.Clear (2^(1801*k)) p := by
    have P := (mem_filter.mp hp).2
    refine ⟨P.prime.irreducible.squarefree,?_⟩
    intro q hq
    rw [P.primeFactors,mem_singleton] at hq
    rw [hq]
    exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k hl)).trans_lt (mem_Ioc.mp (mem_filter.mp hp).1).1
  have sub : (∑ p ∈ S, (((A a x k).filter (p ∣ ·)).card:ℚ)) ≤
      B a x S (fun _ => 1) 1 (through (2^(1801*k))) := by
    unfold B
    simp only [one_mul,mul_one]
    apply sum_le_sum
    intro p hp
    rw [←Factor.clear_quotient (fclear p hp)]
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))
  have hk : 0 < (k:ℚ) := by exact_mod_cast b.pos
  have hL : 0 < (l:ℚ) := by exact_mod_cast (show 0<l by omega)
  have lk : l*k ≤ e*k := Nat.mul_le_mul_right _ le
  have reciprocal := FactorShell.reciprocal (Nat.mul_pos (by omega : 0<l) b.pos) lk (P:=S)
    (fun p hp => ⟨(mem_filter.mp hp).2,mem_Ioc.mp (mem_filter.mp hp).1⟩)
  have correction : (2:ℚ) ≤ (1/1000000)*(k:ℚ) := by
    have hh : (1000000000:ℚ) ≤ k := by exact_mod_cast b.large
    linarith only [hh]
  have upp : (∑ p ∈ S, 1/(p:ℚ)) ≤ up l e := by
    refine reciprocal.trans ?_
    unfold up
    push_cast [Nat.cast_sub lk]
    rw [div_le_div_iff₀ (mul_pos hL hk) hL]
    linarith only [mul_le_mul_of_nonneg_right correction hL.le]
  have D := (density_pos (S:=through (2^(1801*k))) (fun _ hp => (mem_filter.mp hp).2)).le
  have fee := fine_fee_nonneg false (budget e)
  have hi : 0 ≤ high e := by unfold high; linarith
  have weighed := mul_le_mul_of_nonneg_left upp (show 0 ≤ high e*((x:ℚ)*density (through (2^(1801*k)))) by positivity)
  have ee := sub.trans est.2
  unfold X at ee
  change _ ≤ high e*((x:ℚ)*(∑ p∈S,1/(p:ℚ))*density (through (2^(1801*k)))) + x/(Nat.log 2 n:ℚ)^5 at ee
  dsimp only [M]
  linarith only [ee,weighed]

private theorem bill (hl : 1801 ≤ l) (le : l ≤ e) (cap : e ≤ 9997) (c : ℕ) :
    let M := (x:ℚ)*density (through (2^(1801*k)))
    let R := (11000+(c:ℚ)-l)/10000
    (∑ p ∈ shell (l*k) (e*k), (premium k p + (c:ℚ)/10000) * (((A a x k).filter (p ∣ ·)).card:ℚ)) ≤
      R*high e*up l e*M + (11000+(c:ℚ))/10000 * (x/(Nat.log 2 n:ℚ)^5) := by
  intro M R
  have est := upper_shell b hl le cap
  have lq : (l:ℚ) ≤ 11000 := by exact_mod_cast (show l≤11000 by omega)
  have cq := Nat.cast_nonneg (α:=ℚ) c
  have Rpos : 0 ≤ R := by dsimp [R]; linarith only [lq,cq]
  have sub (p : ℕ) (hp : p ∈ shell (l*k) (e*k)) : premium k p + (c:ℚ)/10000 ≤ R := by
    obtain ⟨hl',hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
    have H := Nat.le_log_of_pow_le (by decide : 1<2) hl'.le
    have h₀ : (l:ℚ)*k ≤ Nat.log 2 p := by exact_mod_cast H
    have kp : 0 < (k:ℚ) := by exact_mod_cast b.pos
    have bound : p ≤ 2^(11000*k) := hu.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k (by omega)))
    have hh : (l:ℚ) ≤ wt k p := (le_div_iff₀ kp).mpr h₀
    rw [premium_eq b.pos bound]
    dsimp [R]
    linarith only [hh]
  have first := sum_le_sum (s:=shell (l*k) (e*k)) (fun p hp => mul_le_mul_of_nonneg_right
    (sub p hp) (Nat.cast_nonneg (α:=ℚ) ((A a x k).filter (p∣·)).card))
  rw [←mul_sum] at first
  have second := mul_le_mul_of_nonneg_left est Rpos
  have rbound : R ≤ (11000+(c:ℚ))/10000 := by dsimp [R]; linarith only [Nat.cast_nonneg (α:=ℚ) l]
  have err := mul_le_mul_of_nonneg_right rbound (show 0 ≤ (x:ℚ)/(Nat.log 2 n:ℚ)^5 by positivity)
  change _ ≤ high e*up l e*M + (x:ℚ)/(Nat.log 2 n:ℚ)^5 at est
  change _ ≤ R*(high e*up l e*M + (x:ℚ)/(Nat.log 2 n:ℚ)^5) at second
  linarith only [first,second,err]

omit b in
private theorem shell_grid (f : ℕ → ℚ) (k l e w N : ℕ) (h : l≤e) :
    (∑ p ∈ shell (l*k) (edge l e w N*k), f p) =
      ∑ i ∈ range N, ∑ p ∈ shell (edge l e w i*k) (edge l e w (i+1)*k), f p := by
  induction N with
  | zero =>
    rw [show edge l e w 0 = l by simp [edge,h]]
    simp [shell]
  | succ N ih =>
    have ha : l ≤ edge l e w N := by unfold edge; omega
    have hb : edge l e w N ≤ edge l e w (N+1) := by unfold edge; rw [Nat.add_mul,one_mul]; omega
    have h₀ : (2:ℕ)^(l*k) ≤ 2^(edge l e w N*k) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k ha)
    have h₁ : (2:ℕ)^(edge l e w N*k) ≤ 2^(edge l e w (N+1)*k) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k hb)
    have eq : shell (l*k) (edge l e w (N+1)*k) =
        shell (l*k) (edge l e w N*k) ∪ shell (edge l e w N*k) (edge l e w (N+1)*k) := by
      ext p
      simp only [shell,mem_union,mem_filter,mem_Ioc]
      by_cases hp : p.Prime <;> simp [hp]
      omega
    rw [sum_range_succ,←ih,eq,sum_union]
    apply disjoint_left.mpr
    intro p h₁ h₂
    exact (mem_Ioc.mp (mem_filter.mp h₂).1).1.not_ge (mem_Ioc.mp (mem_filter.mp h₁).1).2

private theorem grid_bill {w N : ℕ} (c : ℕ) (hl : 1801≤l) (le : l≤e) (cap : e≤9997)
    (last : e≤l+N*w) :
    let M := (x:ℚ)*density (through (2^(1801*k)))
    let E := (x:ℚ)/(Nat.log 2 n:ℚ)^5
    (∑ p ∈ shell (l*k) (e*k), (premium k p + (c:ℚ)/10000) * (((A a x k).filter (p ∣ ·)).card:ℚ)) ≤
      (∑ i ∈ range N, single l e w c i)*M + N*((11000+(c:ℚ))/10000)*E := by
  intro M E
  let f := fun p => (premium k p + (c:ℚ)/10000) * (((A a x k).filter (p ∣ ·)).card:ℚ)
  have transport := shell_grid f k l e w N le
  rw [show edge l e w N=e by unfold edge; omega] at transport
  change (∑ p ∈ shell (l*k) (e*k), f p) ≤ _
  rw [transport]
  have each (i : ℕ) :
      (∑ p ∈ shell (edge l e w i*k) (edge l e w (i+1)*k), f p) ≤
        single l e w c i * M + (11000+(c:ℚ))/10000 * E := by
    have lo : 1801 ≤ edge l e w i := by unfold edge; omega
    have high : edge l e w (i+1) ≤ 9997 := by unfold edge; omega
    have order : edge l e w i ≤ edge l e w (i+1) := by unfold edge; rw [Nat.add_mul,one_mul]; omega
    exact bill b lo order high c
  refine (sum_le_sum (s:=range N) fun i _ => each i).trans_eq ?_
  rw [sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul,card_range,mul_assoc]

/-- End-to-end upper bound for all single-prime and guard invoices below
the high-q transfer threshold, including the total accumulated absolute error. -/
theorem single_invoice :
    let M := (x:ℚ)*density (through (2^(1801*k)))
    let C := fun p => (((A a x k).filter (p ∣ ·)).card:ℚ)
    (∑ p ∈ shell (1801*k) (9000*k), premium k p * C p) +
    (∑ p ∈ shell (9000*k) (9997*k), (premium k p+11/10)*C p) ≤
      (136815/100000)*M + 836*(x/(Nat.log 2 n:ℚ)^5) := by
  intro M C
  have x₁ := grid_bill b (l:=1801) (e:=9000) (w:=20) (N:=360) 0 (by decide) (by decide) (by decide) (by decide)
  have x₂ := grid_bill b (l:=9000) (e:=9997) (w:=5) (N:=200) 11000 (by decide) (by decide) (by decide) (by decide)
  have hM : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have s₁ := mul_le_mul_of_nonneg_right single_receipt.1 hM
  have s₂ := mul_le_mul_of_nonneg_right single_receipt.2 hM
  norm_num only [Nat.cast_ofNat,Nat.cast_zero,zero_div,add_zero] at x₁ x₂
  change _ ≤ (∑ i ∈ range 360, single 1801 9000 20 0 i)*M + _ at x₁
  change _ ≤ (∑ i ∈ range 200, single 9000 9997 5 11000 i)*M + _ at x₂
  dsimp only [C]
  linarith only [x₁,x₂,s₁,s₂]

omit b in
private theorem splice (f : ℕ → ℚ) (k : ℕ) {l e u : ℕ} (h₀ : l≤e) (h₁ : e≤u) :
    (∑ p ∈ shell (l*k) (u*k), f p) =
      (∑ p ∈ shell (l*k) (e*k), f p) + ∑ p ∈ shell (e*k) (u*k), f p := by
  have H : (2:ℕ)^(l*k) ≤ 2^(e*k) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k h₀)
  have K : (2:ℕ)^(e*k) ≤ 2^(u*k) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right k h₁)
  have eq : shell (l*k) (u*k) = shell (l*k) (e*k) ∪ shell (e*k) (u*k) := by
    ext p
    simp only [shell,mem_union,mem_filter,mem_Ioc]
    by_cases P : p.Prime <;> simp [P]
    omega
  rw [eq,sum_union]
  apply disjoint_left.mpr
  intro p h₁ h₂
  exact (mem_Ioc.mp (mem_filter.mp h₂).1).1.not_ge (mem_Ioc.mp (mem_filter.mp h₁).1).2

omit b in
private theorem swap (I J : Finset ℕ) (f : ℕ → ℚ) :
    (∑ m ∈ I, ∑ p ∈ J.filter (· ∣ m), f p) =
      ∑ p ∈ J, f p*((I.filter (p ∣ ·)).card:ℚ) := by
  simp_rw [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [←sum_filter]
  simp [mul_comm]

/-- End-to-end shared upper bound on the exact two charges used in prime_count,
including the genuine large-prime transfer beyond the unit exponent. -/
theorem full_invoice :
    let S := A a x k
    let M := (x:ℚ)*density (through (2^(1801*k)))
    (∑ m ∈ S, invoice k m) + 11/10*(∑ m ∈ S, ((paid k m).card:ℚ)) ≤
      (139713/100000)*M + 836*(x/(Nat.log 2 n:ℚ)^5) := by
  intro S M
  let C := fun p => ((S.filter (p ∣ ·)).card:ℚ)
  let f := fun p => premium k p*C p
  have width : n ≤ x*2^(Nat.log 2 n / 1000 / 10) := b.width.trans (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left x
      (Nat.one_le_pow (Nat.log 2 n/1000/10) 2 (by decide : 0<2)))
  obtain ⟨large,guard⟩ := allowances b.high b.left b.right width b.grid
  change (∑ p ∈ shell (9997*k) (11000*k), f p) ≤ 2719/100000*M at large
  change (11/10)*(∑ p ∈ shell (9997*k) (10001*k), C p) ≤ 179/100000*M at guard
  have inv : (∑ m∈S,invoice k m) = ∑ p∈shell (1801*k) (11000*k), f p :=
    swap S (shell (1801*k) (11000*k)) (premium k)
  have gd : (∑ m∈S,((paid k m).card:ℚ)) = ∑ p∈shell (9000*k) (10001*k), C p := by
    simpa [paid,C] using swap S (shell (9000*k) (10001*k)) (fun _ => 1)
  have small := single_invoice b
  change (∑ p ∈ shell (1801*k) (9000*k), f p) +
    (∑ p ∈ shell (9000*k) (9997*k), (premium k p+11/10)*C p) ≤ _ at small
  have middle : (∑ p ∈ shell (9000*k) (9997*k), (premium k p+11/10)*C p) =
    (∑ p ∈ shell (9000*k) (9997*k), f p) + 11/10*∑ p ∈ shell (9000*k) (9997*k), C p := by
    simp only [f,add_mul,sum_add_distrib,←mul_sum]
  rw [middle] at small
  rw [inv,gd,splice f k (by decide : 1801≤9000) (by decide : 9000≤11000),
      splice f k (by decide : 9000≤9997) (by decide : 9997≤11000),
      splice C k (by decide : 9000≤9997) (by decide : 9997≤10001)]
  change _ ≤ (136815/100000)*M + 836*(x/(Nat.log 2 n:ℚ)^5) at small
  linarith only [small,large,guard]

end Legendre.Atlas.R126
