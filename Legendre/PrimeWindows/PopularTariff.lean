import Legendre.PrimeWindows.PricedWindow
import Legendre.SwitchAbsolute

namespace Legendre.Atlas.R126
open Finset LinearSieve Rough WeightedLabels PrimeTransfer.Graded
open scoped Classical
variable {k n a x : ℕ}

private theorem first_side {p : ℕ} (h : p∈Switch.smalls k) : p∈side k := by
  obtain ⟨cmp,P⟩ := mem_filter.mp h
  obtain ⟨l,u⟩ := mem_Ioc.mp cmp
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,u.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩,P⟩

private theorem index_cap (hk : 0<k) {p : ℕ} (h : p∈Switch.smalls k) :
    idx k 20 p∈range 360 := by
  have H := side_bin hk (by decide : 0<20) (first_side h)
  let i := idx k 20 p
  have lo : 2^((1801+i*20)*k)<p := (mem_Ioc.mp (mem_filter.mp H).1).1
  have up : p≤2^(9000*k) := (mem_Ioc.mp (mem_filter.mp h).1).2
  have ex := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (lo.trans_le up)
  have ex' := Nat.lt_of_mul_lt_mul_right ex
  exact mem_range.mpr (by change i<360; omega)

def toll (i : ℕ) : ℚ := ((1999:ℚ)+(1801+(i+1)*20:ℕ))/10000

private theorem toll_cert :
    (∑ i∈range 360,toll i*atom 1801 20 i (20+1/1000000)) ≤ 1046/1000 := by
  decide +kernel

/-- Entire price-weighted reciprocal mass of the shell for possible partners. -/
theorem toll_mass (hk : 1000000000≤k) :
    (∑ p∈Switch.smalls k, Switch.price k p*reci p) ≤ 1046/1000 := by
  have kp : 0<k := by omega
  have F := sum_fiberwise_of_maps_to (fun p hp => index_cap kp hp) (fun p => Switch.price k p*reci p)
  rw [←F]
  refine (le_trans (sum_le_sum (g:=fun i => toll i*atom 1801 20 i (20+1/1000000)) (fun i hi => ?_)) toll_cert)
  have iLim : i<360 := mem_range.mp hi
  let G := (Switch.smalls k).filter (idx k 20 · =i)
  let J := (side k).filter (idx k 20 · =i)
  have inc : G⊆J := fun p hp => mem_filter.mpr ⟨first_side (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  have price (p : ℕ) (hp : p∈G) : Switch.price k p ≤ toll i := by
    obtain ⟨sm,whereat⟩ := mem_filter.mp hp
    have H := (bin_wt kp (side_bin kp (by decide : 0<20) (first_side sm))).2
    rw [whereat] at H
    dsimp only [Switch.price,toll]
    linarith only [H]
  have est := sum_le_sum (s:=G) fun p hp => mul_le_mul_of_nonneg_right (price p hp)
    (show 0 ≤ reci p by unfold reci; positivity)
  have pos : 0≤toll i := by unfold toll; positivity
  have mono := sum_le_sum_of_subset_of_nonneg inc (fun p _ _ => show 0 ≤ reci p by unfold reci; positivity)
  have H := (mass_bins hk (by decide : 0<20) (show 1801+(i+1)*20≤9997 by omega)).2
  change (∑ p∈J,reci p) ≤ _ at H
  rw [←mul_sum] at est
  exact est.trans (mul_le_mul_of_nonneg_left (mono.trans H) pos)

def debt (a x k : ℕ) (P : Finset ℕ) : ℚ :=
  ∑ p∈P,Switch.price k p*((Switch.cofactors a x p).card:ℚ)

theorem split_cap (b : Band k n a x) {P : Finset ℕ} (hp : P ⊆ Switch.smalls k) :
    (Nat.log 2 n:ℚ)*debt a x k P ≤
      (968/100)*x*(∑ p∈P,reci p) + (11/10)*(x/(Nat.log 2 n:ℚ)^5)*(Nat.log 2 n:ℚ) := by
  let t := Nat.log 2 n
  let R := ∑ p∈P, reci p
  let E : ℚ := x/(t:ℚ)^5
  have t0 : (0:ℚ)≤t := Nat.cast_nonneg _
  have kp : (0:ℚ)<k := by exact_mod_cast b.pos
  have tb : (t:ℚ) ≤ 10001*k := by exact_mod_cast (show t≤10001*k by dsimp [t]; have := b.large; have := b.grid; omega)
  have C := Factor.Switch.absolute_cap b.large b.seg (by decide : 9000≤9997) (P:=P) (w:=fun _ => 1)
    (fun p pin => ⟨(mem_filter.mp (hp pin)).2,(mem_Ioc.mp (mem_filter.mp (hp pin)).1).2⟩)
    (by intro _ _; norm_num)
  have cap (p : ℕ) (pm : p∈P) : Switch.price k p ≤ 11/10 := by
    have L := Nat.log_mono_right (b:=2) ((mem_Ioc.mp (mem_filter.mp (hp pm)).1).2)
    rw [Nat.log_pow (by decide)] at L
    have L' : wt k p ≤ 9000 := (div_le_iff₀ kp).mpr (by exact_mod_cast L)
    dsimp [Switch.price]
    linarith only [L']
  let rows := ∑ p∈P,((Switch.cofactors a x p).card:ℚ)
  have paid : debt a x k P ≤ (11/10)*rows := by
    dsimp [debt,rows]
    rw [mul_sum]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (cap p hp) (Nat.cast_nonneg _)
  simp only [Factor.Switch.primeRows,one_mul] at C
  change rows ≤ (153/100)/((↑((12480-9000)/2:ℕ):ℚ)*k)*((x:ℚ)*R) + E at C
  have hc : (↑((12480-9000)/2:ℕ):ℚ)=1740 := by norm_num
  rw [hc] at C
  have cost : (t:ℚ)*(11/10)*((153/100)/(1740*k)) ≤ 968/100 := by
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [tb,kp]
  have R0 : 0≤R := sum_nonneg fun p _ => by change 0 ≤ 1/(p:ℚ); positivity
  have H := mul_le_mul_of_nonneg_right cost (mul_nonneg (Nat.cast_nonneg (α:=ℚ) x) R0)
  have charge := mul_le_mul_of_nonneg_left (paid.trans (mul_le_mul_of_nonneg_left C (by norm_num))) t0
  change (t:ℚ)*debt a x k P ≤ (968/100)*x*R+(11/10)*E*t
  linarith only [charge,H]

end Legendre.Atlas.R126
