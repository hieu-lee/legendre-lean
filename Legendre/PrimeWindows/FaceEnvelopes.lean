import Legendre.PrimeWindows.MixedMoments

namespace Legendre.Atlas.R126
open Finset LinearSieve Rough WeightedLabels PrimeTransfer.Graded
variable {k w i : ℕ}

theorem mass_bins (hk : 1000000000≤k) (hw : 0<w) (lim : 1801+(i+1)*w ≤ 9997) :
    atom (1801+w) w i ((w:ℚ)-1/1000000) ≤ binMass k w i ∧
    binMass k w i ≤ atom 1801 w i ((w:ℚ)+1/1000000) := by
  let l := 1801+i*w
  let e := 1801+(i+1)*w
  have kp : 0<k := by omega
  have lo : 1≤l := by dsimp [l]; omega
  have eq : e=l+w := by dsimp [e,l]; ring
  have de : l≤e := by omega
  have lim' : e≤9997 := lim
  have br : binMass k w i = ∑ p ∈ shell (l*k) (e*k),1/(p:ℚ) := by
    unfold binMass hist
    rw [hist_bin kp hw (by omega)]
    rfl
  rw [br]
  have low := lower_shell hk lo de lim
  let S := shell (l*k) (e*k)
  have kp' : (0:ℚ)<k := by exact_mod_cast kp
  have hL : (0:ℚ)<l := by exact_mod_cast lo
  have lk := Nat.mul_le_mul_right k de
  have hrec := FactorShell.reciprocal (Nat.mul_pos (by omega : 0<l) kp) lk (P:=S)
    (fun p hp => ⟨(mem_filter.mp hp).2,mem_Ioc.mp (mem_filter.mp hp).1⟩)
  have correction : (2:ℚ) ≤ (1/1000000)*(k:ℚ) := by
    have hh : (1000000000:ℚ) ≤ k := by exact_mod_cast hk
    linarith only [hh]
  have upper : (∑ p ∈ S, 1/(p:ℚ)) ≤ up l e := by
    refine hrec.trans ?_
    unfold up
    push_cast [Nat.cast_sub lk]
    rw [div_le_div_iff₀ (mul_pos hL kp') hL]
    linarith only [mul_le_mul_of_nonneg_right correction hL.le]
  have X : down l e = atom (1801+w) w i ((w:ℚ)-1/1000000) := by
    unfold down atom
    rw [eq]
    dsimp only [l]
    push_cast
    ring
  have U : up l e = atom 1801 w i ((w:ℚ)+1/1000000) := by
    unfold up atom
    rw [eq]
    dsimp only [l]
    push_cast
    ring
  exact ⟨X ▸ low,upper.trans_eq U⟩

theorem lower_simplex {k j : ℕ} (hk : 1000000000≤k) (hj : j<209) :
    two 1826 25 j (25-1/1000000) ≤ 2*measure k 25 2 j + 10/(k:ℚ)^4 := by
  have H := measure_two k 25 j
  have D := diag_small hk
  have B (i : ℕ) (hi : i≤j) : atom 1826 25 i (25-1/1000000) ≤ binMass k 25 i :=
    (mass_bins hk (by decide : 0<25) (show 1801+(i+1)*25≤9997 by omega)).1
  have pos (i : ℕ) : 0 ≤ atom 1826 25 i (25-1/1000000) := by
    dsimp [atom]; exact div_nonneg (by norm_num) (Nat.cast_nonneg _)
  calc
    _ = ∑ i∈range (j+1), atom 1826 25 i (25-1/1000000)*atom 1826 25 (j-i) (25-1/1000000) :=
      (convolve_two (by decide : 0<1826) j (25-1/1000000)).symm
    _ ≤ ∑ i∈range (j+1),binMass k 25 i*binMass k 25 (j-i) := by
      refine sum_le_sum (fun i hi => ?_)
      have ix : i≤j := by simpa using hi
      exact mul_le_mul (B i ix) (B (j-i) (Nat.sub_le ..)) (pos _) ((pos _).trans (B i ix))
    _ ≤ _ := H.trans (add_le_add le_rfl D)

theorem upper_simplex {k j : ℕ} (hk : 1000000000≤k) (hj : j<82) :
    6*measure k 50 3 j ≤ threeMass 1801 50 j (50+1/1000000) := by
  have H := measure_three k 50 j
  have B (i : ℕ) (hi : i≤j) : binMass k 50 i ≤ atom 1801 50 i (50+1/1000000) :=
    (mass_bins hk (by decide : 0<50) (show 1801+(i+1)*50≤9997 by omega)).2
  have pos (i : ℕ) : 0 ≤ binMass k 50 i := by
    unfold binMass hist
    exact sum_nonneg fun _ _ => by unfold reci; positivity
  rw [←convolve_three (by decide : 0<1801)]
  refine H.trans (sum_le_sum (fun i hi => sum_le_sum (fun v hv => ?_)))
  have ix : i≤j := by simpa using hi
  have vx : v≤j-i := by simpa using hv
  have sv : j-i-v ≤ j := by omega
  have bi := B i ix
  have bv := B v (by omega)
  have bs := B _ sv
  exact mul_le_mul (mul_le_mul bi bv (pos _) ((pos _).trans bi)) bs (pos _)
    (mul_nonneg ((pos _).trans bi) ((pos _).trans bv))

theorem pair_income {k n a x : ℕ} (b : Band k n a x) :
    let M := (x:ℚ)*density (through (2^(1801*k)))
    let E := x/(Nat.log 2 n:ℚ)^5
    ((26442/100000-2090/(k:ℚ)^4)/2)*M-418*E ≤
      (∑ m∈A a x k, pair (wt k) (vertices k m))/10000 := by
  intro M E
  have D (j : ℕ) (hj : j∈range 209) : 0≤double j ∧ double j≤1 := by
    have jl : j<209 := mem_range.mp hj
    let d := 3602+(j+2)*25
    have low0 := pair_receipt.1 ⟨j,jl⟩
    change 0 ≤ low d at low0
    have lim : (d:ℚ) ≤ 8860 := by exact_mod_cast (show d≤8860 by dsimp only [d]; omega)
    have one : low d ≤ 1 := sub_le_self _ (fine_fee_nonneg ..)
    have lo0 : (0:ℚ) ≤ (8860-d)/10000 := div_nonneg (sub_nonneg.mpr lim) (by norm_num)
    have lo1 : ((8860:ℚ)-d)/10000 ≤ 1 := by linarith only [Nat.cast_nonneg (α:=ℚ) d]
    exact ⟨mul_nonneg lo0 low0,(mul_le_mul lo1 one low0 (by norm_num)).trans (by norm_num)⟩
  have row (j : ℕ) (hj : j∈range 209) : double j*two 1826 25 j (25-1/1000000) ≤
      2*(double j*measure k 25 2 j)+10/(k:ℚ)^4 := by
    have h := mul_le_mul_of_nonneg_left (lower_simplex b.large (mem_range.mp hj)) (D j hj).1
    have err := mul_le_mul_of_nonneg_right (D j hj).2 (show (0:ℚ)≤10/(k:ℚ)^4 by positivity)
    linarith only [h,err]
  have tot := pair_receipt.2.trans (sum_le_sum row)
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,card_range] at tot
  norm_num only [Nat.cast_ofNat] at tot
  have M0 : 0≤M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ hx => (mem_filter.mp hx).2)).le
  let P := ∑ j ∈ range 209, double j*measure k 25 2 j
  have bound : (26442/100000-2090/(k:ℚ)^4)/2 ≤ P := by
    rw [div_le_iff₀ (by norm_num),sub_le_iff_le_add]
    rw [show (26442/100000:ℚ)=13221/50000 by norm_num]
    refine tot.trans_eq ?_
    change 2*P+209*(10/(k:ℚ)^4) = P*2+2090/(k:ℚ)^4
    ring
  have inc := two_income b
  change M*P - 418*E ≤ _ at inc
  exact (sub_le_sub_right ((mul_le_mul_of_nonneg_right bound M0).trans_eq (mul_comm P M)) _).trans inc

theorem triple_bill {k n a x : ℕ} (b : Band k n a x) :
    let M := (x:ℚ)*density (through (2^(1801*k)))
    let E := x/(Nat.log 2 n:ℚ)^5
    (78/100)*((∑ m∈A a x k, triple (wt k) (vertices k m))/10000) ≤
      (8720/100000/6)*M+(78/100)*82*E := by
  intro M E
  have P (j : ℕ) (hj : j∈range 82) : 0≤third j := by
    let d := 5403+j*50
    have jl : j<82 := mem_range.mp hj
    have lim : (d:ℚ) ≤ 9500 := by exact_mod_cast (show d≤9500 by dsimp only [d]; omega)
    have up0 : 0≤ high (d+150) := zero_le_one.trans (le_add_of_nonneg_right (fine_fee_nonneg ..))
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr lim) (by norm_num)) up0
  have row (j : ℕ) (hj : j∈range 82) : 6*(third j*measure k 50 3 j) ≤
      third j*threeMass 1801 50 j (50+1/1000000) := by
    have h := mul_le_mul_of_nonneg_left (upper_simplex b.large (mem_range.mp hj)) (P j hj)
    linarith only [h]
  have tot := sum_le_sum row
  rw [←mul_sum] at tot
  have priced := (mul_le_mul_of_nonneg_left tot (by norm_num : (0:ℚ)≤78/100)).trans triple_receipt
  have M0 : 0≤M := mul_nonneg (Nat.cast_nonneg _) (density_pos (fun _ hx => (mem_filter.mp hx).2)).le
  have mass := mul_le_mul_of_nonneg_right priced M0
  have F := three_cost b
  change _ ≤ M*_+82*E at F
  linarith only [F,mass]

end Legendre.Atlas.R126
