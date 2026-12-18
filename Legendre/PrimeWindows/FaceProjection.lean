import Legendre.PrimeWindows.CellProfile

/-! Sieve transfer on the disjoint two- and three-prime faces of the same
integer labels. Rates multiply actual prime reciprocal moments, not unverified
continuous integrals. -/
namespace Legendre.Atlas.R126
open Finset LinearSieve Rough WeightedLabels PrimeTransfer.Graded
variable {k n a x w r j : ℕ}

def measure (k w r j : ℕ) : ℚ := ∑ F ∈ cell k w r j, 1/(Cells.product F:ℚ)
def indicators (k a x : ℕ) (F : Finset ℕ) : ℚ := ((A a x k).filter (Cells.product F ∣ ·)).card
def reward (k : ℕ) (B : ℚ) (F : Finset ℕ) := max (B-height (wt k) F) 0 / 10000

theorem read_faces (k a x r : ℕ) (B : ℚ) :
    (∑ m∈A a x k, faces (wt k) B r (vertices k m))/10000 =
      ∑ F∈(side k).powersetCard r, reward k B F * indicators k a x F := by
  rw [sum_div]
  change (∑ m∈A a x k, (∑ F ∈ ((side k).filter (·∣m)).powersetCard r,
    max (B-height (wt k) F) 0)/10000) = _
  simp_rw [sum_div]
  exact Cells.turnover _ _ (fun _ hp => (side_prime hp).1) _ _

theorem cell_bounds (b : Band k n a x) (hw : 0<w) (cap : ceilGrade w r j≤9997) :
    let M := (x:ℚ)*density (through (2^(1801*k)))
    let E := x/(Nat.log 2 n:ℚ)^5
    low (ceilGrade w r j)*(M*measure k w r j)-2*E ≤
      ∑ F∈cell k w r j,indicators k a x F ∧
      (∑ F∈cell k w r j,indicators k a x F) ≤ high (ceilGrade w r j)*(M*measure k w r j)+E := by
  have H := cells126 b cap (cell k w r j) (fun _ => 1)
    (fun F hF => ⟨(cell_profile b.pos hw hF).1,(cell_profile b.pos hw hF).2.1⟩)
    (by intro _ _; norm_num)
  simpa only [measure,indicators,one_mul] using H

theorem two_income (b : Band k n a x) :
    let M := (x:ℚ)*density (through (2^(1801*k)))
    let E := x/(Nat.log 2 n:ℚ)^5
    M*(∑ j ∈ range 209, double j*measure k 25 2 j) - 418*E ≤
      (∑ m∈A a x k, pair (wt k) (vertices k m))/10000 := by
  intro M E
  let V := fun F => reward k 8860 F * indicators k a x F
  have Vpos (F : Finset ℕ) : 0 ≤ V F := by
    exact mul_nonneg (div_nonneg (le_max_right ..) (by norm_num)) (Nat.cast_nonneg _)
  have filter := sum_fiberwise_eq_sum_filter ((side k).powersetCard 2) (range 209) (grade k 25) V
  have all := sum_le_sum_of_subset_of_nonneg (filter_subset (fun F => grade k 25 F∈range 209) ((side k).powersetCard 2)) (fun F _ _ => Vpos F)
  change (∑ F∈((side k).powersetCard 2).filter (grade k 25 · ∈ range 209), V F) ≤ _ at all
  have trial (j : ℕ) (hj : j∈range 209) :
      double j*measure k 25 2 j*M-2*E ≤ ∑ F∈cell k 25 2 j,V F := by
    let d := ceilGrade 25 2 j
    let fee : ℚ := (8860-(d:ℚ))/10000
    have cap : d≤8860 := by dsimp [d,ceilGrade]; simp only [mem_range] at hj; omega
    have fee0 : 0 ≤ fee := div_nonneg (sub_nonneg.mpr (by exact_mod_cast cap)) (by norm_num)
    have fee1 : fee ≤ 1 := by dsimp only [fee]; linarith only [Nat.cast_nonneg (α:=ℚ) d]
    have err := mul_le_mul_of_nonneg_right fee1 (show 0≤2*E by dsimp [E]; positivity)
    have H := (cell_bounds b (by decide : 0<25) (show ceilGrade 25 2 j≤9997 by omega)).1
    have rate := mul_le_mul_of_nonneg_left H fee0
    have consume := sum_le_sum (s:=cell k 25 2 j) fun F hF =>
      mul_le_mul_of_nonneg_right (show fee ≤ reward k 8860 F by
        unfold reward
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact (sub_le_sub_left (cell_profile b.pos (by decide : 0<25) hF).2.2.2 _).trans (le_max_left ..))
      (show 0 ≤ indicators k a x F by exact Nat.cast_nonneg _)
    change (∑ F∈cell k 25 2 j, fee*indicators k a x F) ≤ ∑ F∈cell k 25 2 j,V F at consume
    rw [←mul_sum] at consume
    change fee*(low d*(M*measure k 25 2 j)-2*E) ≤ _ at rate
    change fee*low d*measure k 25 2 j*M-2*E ≤ _
    linarith only [rate,consume,err]
  have est := sum_le_sum trial
  change (∑ j∈range 209, ∑ F∈cell k 25 2 j,V F) = _ at filter
  rw [sum_sub_distrib,←sum_mul,sum_const,nsmul_eq_mul,card_range] at est
  change _ ≤ (∑ m∈A a x k, faces (wt k) 8860 2 (vertices k m))/10000
  rw [read_faces]
  change _ ≤ ∑ F∈(side k).powersetCard 2,V F
  norm_num only [Nat.cast_ofNat] at est
  linarith only [est,filter,all]

theorem three_cost (b : Band k n a x) :
    let M := (x:ℚ)*density (through (2^(1801*k)))
    let E := x/(Nat.log 2 n:ℚ)^5
    (∑ m∈A a x k, triple (wt k) (vertices k m))/10000 ≤
      M*(∑ j ∈ range 82, third j*measure k 50 3 j) + 82*E := by
  intro M E
  let V := fun F => reward k 9500 F * indicators k a x F
  have filter := sum_fiberwise_eq_sum_filter ((side k).powersetCard 3) (range 82) (grade k 50) V
  have all : (∑ F∈((side k).powersetCard 3).filter (grade k 50 · ∈ range 82), V F) =
      ∑ F ∈ (side k).powersetCard 3, V F := by
    apply sum_subset (filter_subset ..)
    intro F hF out
    let j := grade k 50 F
    have m : F∈cell k 50 3 j := mem_filter.mpr ⟨hF,rfl⟩
    have far : 82 ≤ j := by
      by_contra! h
      exact out (mem_filter.mpr ⟨hF,mem_range.mpr h⟩)
    have price := (cell_profile b.pos (by decide : 0<50) m).2.2.1
    have low' : (9500:ℚ) ≤ base 50 3 j := by exact_mod_cast (show 9500≤base 50 3 j by unfold base; omega)
    simp only [V,reward,max_eq_right (sub_nonpos.mpr (low'.trans price)),zero_div,zero_mul]
  have trial (j : ℕ) (hj : j∈range 82) :
      (∑ F∈cell k 50 3 j,V F) ≤ third j*measure k 50 3 j*M+E := by
    let d := ceilGrade 50 3 j
    let fee : ℚ := (9500-(base 50 3 j:ℚ))/10000
    have deg : base 50 3 j≤9500 := by unfold base; simp only [mem_range] at hj; omega
    have cap : d≤9997 := by unfold d ceilGrade; simp only [mem_range] at hj; omega
    have hpos : (0:ℚ) ≤ 9500-(base 50 3 j:ℚ) := sub_nonneg.mpr (by exact_mod_cast deg)
    have fee0 : 0 ≤ fee := div_nonneg hpos (by norm_num)
    have fee1 : fee ≤ 1 := by dsimp only [fee]; linarith only [Nat.cast_nonneg (α:=ℚ) (base 50 3 j)]
    have err := mul_le_mul_of_nonneg_right fee1 (show 0≤E by dsimp [E]; positivity)
    have H := (cell_bounds b (by decide : 0<50) cap).2
    have rate := mul_le_mul_of_nonneg_left H fee0
    have consume := sum_le_sum (s:=cell k 50 3 j) fun F hF =>
      mul_le_mul_of_nonneg_right (show reward k 9500 F ≤ fee by
        unfold reward
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact max_le (sub_le_sub_left (cell_profile b.pos (by decide : 0<50) hF).2.2.1 _) hpos)
      (show 0 ≤ indicators k a x F by exact Nat.cast_nonneg _)
    change (∑ F∈cell k 50 3 j,V F) ≤ ∑ F∈cell k 50 3 j,fee*indicators k a x F at consume
    rw [←mul_sum] at consume
    change _ ≤ fee*(high d*(M*measure k 50 3 j)+E) at rate
    have e : d=(5403+j*50)+150 := by dsimp [d,ceilGrade]; omega
    change _ ≤ fee*high (5403+j*50+150)*measure k 50 3 j*M+E
    rw [←e]
    linarith only [rate,consume,err]
  have est := sum_le_sum trial
  change (∑ j∈range 82, ∑ F∈cell k 50 3 j,V F) = _ at filter
  rw [sum_add_distrib,←sum_mul,sum_const,nsmul_eq_mul,card_range] at est
  change (∑ m∈A a x k, faces (wt k) 9500 3 (vertices k m))/10000 ≤ _
  rw [read_faces]
  change (∑ F∈(side k).powersetCard 3,V F) ≤ _
  norm_num only [Nat.cast_ofNat] at est
  linarith only [est,filter,all]

end Legendre.Atlas.R126
