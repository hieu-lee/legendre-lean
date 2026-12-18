import Legendre.PrimeWindows.CellProfile

namespace Legendre.Atlas.R126
open Finset LinearSieve Rough WeightedLabels PrimeTransfer.Graded

def hist (J : Finset ℕ) (I : ℕ → ℕ) (f : ℕ → ℚ) (j : ℕ) :=
  ∑ p ∈ J.filter (I · =j), f p

theorem hist_fill (J : Finset ℕ) (I : ℕ → ℕ) (f v : ℕ → ℚ) (j : ℕ) :
    (∑ p ∈ J, if I p≤j then f p*v (j-I p) else 0) =
      ∑ i ∈ range (j+1), hist J I f i*v (j-i) := by
  simp only [hist,sum_filter,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  by_cases hp : I p≤j
  · rw [ite_eq_left hp, sum_eq_single (I p)]
    · simp
    · intro i _ ne
      exact ite_eq_right ne.symm
    · intro h
      exact False.elim (h (mem_range.mpr (by omega)))
  · rw [ite_eq_right hp]
    exact (sum_eq_zero (fun i hi => ite_eq_right (by simp only [mem_range] at hi; omega))).symm

theorem hist_shift (K : Finset ℕ) (I : ℕ → ℕ) (f : ℕ → ℚ) (c : ℚ) (i j : ℕ) :
    (∑ q∈K, if i+I q=j then c*f q else 0) =
      if i≤j then c*hist K I f (j-i) else 0 := by
  by_cases h : i≤j
  · rw [ite_eq_left h,hist,mul_sum]
    simp only [sum_filter]
    refine sum_congr rfl (fun q _ => ?_)
    by_cases qh : i+I q=j
    · rw [ite_eq_left qh,ite_eq_left (show I q=j-i by omega)]
    · rw [ite_eq_right qh,ite_eq_right (show I q≠j-i by omega)]
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro q _
    exact ite_eq_right (by omega)

theorem hist_two (J : Finset ℕ) (I : ℕ → ℕ) (f : ℕ → ℚ) (j : ℕ) :
    (∑ p∈J, ∑ q∈J, if I p+I q=j then f p*f q else 0) =
      ∑ i ∈ range (j+1), hist J I f i*hist J I f (j-i) := by
  simp_rw [hist_shift]
  exact hist_fill ..

theorem hist_three (J : Finset ℕ) (I : ℕ → ℕ) (f : ℕ → ℚ) (j : ℕ) :
    (∑ p∈J, ∑ q∈J, ∑ r∈J, if I p+I q+I r=j then f p*f q*f r else 0) =
      tri j (fun i v s => hist J I f i*hist J I f v*hist J I f s) := by
  let V := fun i => ∑ h ∈ range (i+1), hist J I f h*hist J I f (i-h)
  have cut (p : ℕ) : (∑ q∈J, ∑ r∈J, if I p+I q+I r=j then f p*f q*f r else 0) =
      if I p≤j then f p*V (j-I p) else 0 := by
    by_cases h : I p≤j
    · rw [ite_eq_left h]
      dsimp only [V]
      rw [←hist_two,mul_sum]
      apply sum_congr rfl
      intro q _
      rw [mul_sum]
      refine sum_congr rfl (fun r _ => ?_)
      by_cases good : I p+I q+I r=j
      · rw [ite_eq_left good,ite_eq_left (show I q+I r=j-I p by omega),mul_assoc]
      · rw [ite_eq_right good,ite_eq_right (show I q+I r≠j-I p by omega),mul_zero]
    · rw [ite_eq_right h]
      exact sum_eq_zero fun q _ => sum_eq_zero fun r _ => ite_eq_right (by omega)
  rw [sum_congr rfl (fun p _ => cut p),hist_fill]
  simp only [V,tri,mul_sum,mul_assoc]

theorem hist_bin {k w i : ℕ} (hk : 0<k) (hw : 0<w) (lim : 1801+(i+1)*w ≤ 11000) :
    ((side k).filter (idx k w · =i)) = bin k w i := by
  ext p
  constructor
  · intro hp
    obtain ⟨h,hi⟩ := mem_filter.mp hp
    exact (mem_bin hk hw).mpr ⟨(side_prime h).1,(side_prime h).2,hi⟩
  · intro hp
    obtain ⟨pP,lp,g⟩ := (mem_bin hk hw).mp hp
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨lp,
      (mem_Ioc.mp (mem_filter.mp hp).1).2.trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right k lim))⟩,pP⟩,g⟩

end Legendre.Atlas.R126
