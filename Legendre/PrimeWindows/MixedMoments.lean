import Legendre.PrimeWindows.FaceProjection
import Legendre.PrimeWindows.FaceHistogram

namespace Legendre.Atlas.R126
open Finset LinearSieve Rough WeightedLabels PrimeTransfer.Graded
variable {k w j : ℕ}

def reci (p : ℕ) : ℚ := 1/p
def binMass (k w i : ℕ) := hist (side k) (idx k w) reci i

theorem measure_two (k w j : ℕ) :
    (∑ i∈range (j+1), binMass k w i*binMass k w (j-i)) ≤ 2*measure k w 2 j +
      ∑ p∈side k, reci p*reci p := by
  let I := idx k w
  let J := side k
  let W := fun (p q : ℕ) => if I p+I q=j then reci p*reci q else 0
  have orders := two_orders J (fun F => if grade k w F=j then 1/(Cells.product F:ℚ) else 0)
  rw [←sum_filter] at orders
  change 2*measure k w 2 j = _ at orders
  have canon : 2*measure k w 2 j = ∑ p∈J, ∑ q∈J.erase p,W p q := by
    refine orders.trans (sum_congr rfl fun p _ => sum_congr rfl fun q hq => ?_)
    have ne := (mem_erase.mp hq).1
    have n : q∉({p}:Finset ℕ) := by simpa using ne
    dsimp only [W,grade,Cells.product,reci,I]
    simp only [sum_insert n,sum_singleton,prod_insert n,prod_singleton,Nat.cast_mul]
    rw [add_comm]
    split <;> ring
  have err (p : ℕ) (hp : p∈J) :
      ∑ q∈J, W p q ≤ (∑ q∈J.erase p,W p q) + reci p*reci p := by
    calc
      _ = (∑ q∈J.erase p, W p q) + W p p := (sum_erase_add J (W p) hp).symm
      _ ≤ _ := add_le_add le_rfl (show W p p ≤ reci p*reci p by
        dsimp only [W]
        split
        · exact le_rfl
        · exact mul_self_nonneg _)
  have E := sum_le_sum err
  rw [sum_add_distrib,←canon] at E
  have full := hist_two J I reci j
  change _ ≤ 2*measure k w 2 j + ∑ p∈J,reci p*reci p
  exact full.symm.trans_le E

theorem measure_three (k w j : ℕ) :
    6*measure k w 3 j ≤ tri j (fun i v s => binMass k w i*binMass k w v*binMass k w s) := by
  let I := idx k w
  let J := side k
  let W := fun (p q s : ℕ) => if I p+I q+I s=j then reci p*reci q*reci s else 0
  have pos (p q s : ℕ) : 0 ≤ W p q s := by unfold W reci; split <;> positivity
  have orders := three_orders J (fun F => if grade k w F=j then 1/(Cells.product F:ℚ) else 0)
  rw [←sum_filter] at orders
  change 6*measure k w 3 j = _ at orders
  have canon : 6*measure k w 3 j = ∑ p∈J, ∑ q∈J.erase p, ∑ s∈(J.erase p).erase q,W p q s := by
    refine orders.trans (sum_congr rfl fun p _ => sum_congr rfl fun q hq => sum_congr rfl fun s hs => ?_)
    have n := (mem_erase.mp hq).1
    have B := (mem_erase.mp hs)
    have C := mem_erase.mp B.2
    have nq : q∉({p}:Finset ℕ) := by simpa using n
    have ns : s∉({q,p}:Finset ℕ) := by simp [B.1,C.1]
    dsimp only [W,grade,Cells.product,reci,I]
    simp only [sum_insert ns,sum_insert nq,sum_singleton,prod_insert ns,prod_insert nq,prod_singleton,Nat.cast_mul]
    rw [show idx k w s+(idx k w q+idx k w p)=idx k w p+idx k w q+idx k w s by omega]
    split <;> ring
  rw [canon]
  calc
    _ ≤ ∑ p∈J, ∑ q∈J, ∑ s∈J,W p q s := by
      refine sum_le_sum fun p _ => le_trans ?_
        (sum_le_sum_of_subset_of_nonneg (erase_subset p J) fun q _ _ => sum_nonneg fun s _ => pos p q s)
      refine sum_le_sum fun q _ => sum_le_sum_of_subset_of_nonneg ?_ (fun s _ _ => pos p q s)
      exact (erase_subset q ..).trans (erase_subset p J)
    _ = _ := hist_three J I reci j

theorem diag_small {k : ℕ} (hk : 1000000000≤k) :
    (∑ p∈side k,reci p*reci p) ≤ 10/(k:ℚ)^4 := by
  have kp : 0<k := by omega
  have KS : k^4 ≤ (2:ℕ)^(1801*k) := calc
    _ ≤ (2^k)^4 := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self)) _
    _ ≤ _ := by rw [←pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have wt (p : ℕ) (h : p∈side k) : reci p ≤ 1/(k:ℚ)^4 := by
    apply one_div_le_one_div_of_le (by exact_mod_cast (Nat.pow_pos kp : 0<k^4))
    exact_mod_cast KS.trans (side_prime h).2.le
  have mass := FactorShell.reciprocal (Nat.mul_pos (by decide : 0<1801) kp)
    (show 1801*k≤11000*k by omega) (P:=side k)
    (fun p hp => ⟨(side_prime hp).1,mem_Ioc.mp (mem_filter.mp hp).1⟩)
  have hi : (∑ p∈side k,reci p) ≤ 10 := by
    refine mass.trans ?_
    have p : (0:ℚ)<↑(1801*k:ℕ) := by exact_mod_cast (show 0<1801*k by omega)
    rw [div_le_iff₀ p]
    push_cast [Nat.cast_sub (show 1801*k≤11000*k by omega)]
    have K : (1:ℚ)≤k := by exact_mod_cast (show 1≤k by omega)
    linarith only [K]
  have sub := sum_le_sum (s:=side k) fun p hp => mul_le_mul_of_nonneg_right (wt p hp)
    (show 0 ≤ reci p by unfold reci; positivity)
  rw [←mul_sum] at sub
  exact sub.trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq (by ring))

end Legendre.Atlas.R126
