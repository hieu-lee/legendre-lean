import Legendre.P2.Smooth.Discharge.Wheel.SquareMergeCheck

namespace Legendre.P2.Smooth.Wheel

open Classical Finset Greaves PackedScan

def checkWeights (tier : ℕ) (W : Array SquareWeight) : Bool :=
  decide (0 < W.size ∧ weightAt W 0 = (1,4096) ∧
    ∀ i ∈ range W.size, 0 < (weightAt W i).1 ∧
      (i ≠ 0 → 1 < (weightAt W i).1) ∧ (weightAt W i).1.Coprime modulus19 ∧
      ∀ p ∈ (weightAt W i).1.primeFactors, p ≤ tier)

private theorem squareRough_weight {tier m : ℕ} {W : Array SquareWeight} {z : ℝ}
    (hz : (tier : ℝ) < z)
    (hW : checkWeights tier W = true) (hm : 0 < m) (hR : Rough m z) :
    (∑ i ∈ range W.size, if (weightAt W i).1 ∣ m then (weightAt W i).2 else 0) = 4096 := by
  unfold checkWeights at hW
  obtain ⟨hsize,h0,hRows⟩ := of_decide_eq_true hW
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hsize)]
  · simp [h0]
  · intro i hi hn
    obtain ⟨hd,h₁,_,hP⟩ := hRows i hi
    let d := (weightAt W i).1
    have hp := Nat.minFac_prime (h₁ hn).ne'
    have hmem := hp.mem_primeFactors (Nat.minFac_dvd d) hd.ne'
    have ht : (d.minFac : ℝ) ≤ tier := Nat.cast_le.mpr (hP _ hmem)
    exact ite_eq_right (fun hDiv => (rough_iff hm z).mp hR d.minFac
      (mem_primesIn.mpr ⟨hp,Nat.cast_nonneg _,ht.trans_lt hz⟩) ((Nat.minFac_dvd d).trans hDiv))

theorem SquareMerge.majorant {tier m : ℕ} {W : Array SquareWeight} {gs : List MergeGroup}
    {z : ℝ} (S : SquareMerge W gs) (hW : checkWeights tier W = true) (hz : (tier : ℝ) < z)
    (hm : 0 < m) :
    (if Rough m z then (4096^2 : ℤ) else 0) ≤
      ∑ g ∈ gs.toFinset, if g.key ∣ m then g.coefficient else 0 := by
  rw [S.eval]
  have hs :
      (∑ i ∈ range W.size, if (weightAt W i).1 ∣ m then (weightAt W i).2 else 0)^2 =
        ∑ p ∈ squarePairs W, if squareKey W p ∣ m then squareProduct W p else 0 := by
    rw [squarePairs,sum_product,sq,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have hk : squareKey W (x,y) ∣ m ↔ (weightAt W x).1 ∣ m ∧ (weightAt W y).1 ∣ m :=
      Nat.lcm_dvd_iff
    by_cases ha : (weightAt W x).1 ∣ m
    · by_cases hb : (weightAt W y).1 ∣ m
      · rw [ite_eq_left ha,ite_eq_left hb,ite_eq_left (hk.2 ⟨ha,hb⟩),squareProduct]
      · rw [ite_eq_right hb,ite_eq_right (fun h => hb (hk.1 h).2),mul_zero]
    · rw [ite_eq_right ha,ite_eq_right (fun h => ha (hk.1 h).1),zero_mul]
  rw [← hs]
  by_cases hR : Rough m z
  · rw [ite_eq_left hR,squareRough_weight hz hW hm hR]
  · rw [ite_eq_right hR]
    exact sq_nonneg _

theorem MergeGroup.coprime {tier : ℕ} {W : Array SquareWeight} {g : MergeGroup}
    (hW : checkWeights tier W = true) (hg : g.check W = true) :
    0 < g.key ∧ g.key.Coprime modulus19 := by
  obtain ⟨_,_,hWeights⟩ :=
    (show 0 < W.size ∧ weightAt W 0 = (1,4096) ∧ _ from of_decide_eq_true hW)
  obtain ⟨_,hNonempty,hPairs,_⟩ := MergeGroup.readout hg
  have hExists : ∃ p, p ∈ g.pairs := by
    cases hh : g.pairs with
    | nil => exact (hNonempty hh).elim
    | cons p ps => exact ⟨p,by simp⟩
  obtain ⟨p,hp⟩ := hExists
  obtain ⟨hp',hKey⟩ := hPairs p hp
  obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp'
  obtain ⟨ha,_,hac,_⟩ := hWeights p.1 hp₁
  obtain ⟨hb,_,hbc,_⟩ := hWeights p.2 hp₂
  rw [← hKey]
  exact ⟨Nat.lcm_pos ha hb,
    (Nat.coprime_mul_iff_left.mpr ⟨hac,hbc⟩).coprime_dvd_left (Nat.lcm_dvd_mul _ _)⟩

end Legendre.P2.Smooth.Wheel
