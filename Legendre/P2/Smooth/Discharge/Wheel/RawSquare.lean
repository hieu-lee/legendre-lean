import Legendre.P2.Smooth.Discharge.Wheel.SquareBuckets

namespace Legendre.P2.Smooth.Wheel

open Classical Finset Greaves

theorem rawSquare_of_prices {W : Array SquareWeight} {gs : List MergeGroup} {tier B K : ℕ}
    (G : SquareMerge W gs) (hW : checkWeights tier W = true) (hTier : 61 ≤ tier) (u : ℕ)
    (hPrice : (∑ g ∈ gs.toFinset, g.coefficient *
      (wheelMultipleCount modulus19 u B g.key : ℤ)) < (4096^2 : ℤ)*(K+1)) :
    blockCount ((tier+1 : ℕ) : ℝ) u B ≤ K := by
  let z : ℝ := ((tier+1 : ℕ) : ℝ)
  let I := Finset.Ioc u (u+B)
  let C := I.filter fun m => m.Coprime modulus19
  have hz : (62 : ℝ) ≤ z := by
    have h : 62 ≤ tier+1 := by omega
    show (62 : ℝ) ≤ ((tier+1 : ℕ) : ℝ)
    exact_mod_cast h
  have hTier' : (tier : ℝ) < z := Nat.cast_lt.mpr (Nat.lt_succ_self _)
  have hSet : C.filter (fun m => Rough m z) = I.filter (fun m => Rough m z) := by
    ext m
    simp only [C,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
      ⟨⟨h.1,rough_coprime19 hz ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp h.1).1) h.2⟩,h.2⟩⟩
  have hsum : (4096^2 : ℤ)*blockCount z u B ≤
      ∑ g ∈ gs.toFinset, g.coefficient*(wheelMultipleCount modulus19 u B g.key : ℤ) := by
    have h := sum_le_sum (s := C) (fun m hm => G.majorant hW hTier'
      ((Nat.zero_le _).trans_lt (Finset.mem_Ioc.mp (mem_filter.mp hm).1).1))
    rw [← sum_filter, sum_const, nsmul_eq_mul, hSet, sum_comm] at h
    have he :
        (∑ g ∈ gs.toFinset, ∑ m ∈ C, if g.key ∣ m then g.coefficient else 0) =
          ∑ g ∈ gs.toFinset, g.coefficient*(wheelMultipleCount modulus19 u B g.key : ℤ) := by
      apply sum_congr rfl
      intro g _
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      rfl
    rw [he] at h
    simpa only [blockCount,mul_comm] using h
  by_contra! hn
  have hN : (4096^2 : ℤ)*(K+1) ≤ (4096^2 : ℤ)*blockCount z u B := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact_mod_cast Nat.succ_le_of_lt hn
  exact (hN.trans hsum).not_gt hPrice

theorem rawSquare_sound {W : Array SquareWeight} {gs : List MergeGroup} {tier B K : ℕ}
    {A : CoeffTable} {F : SpanFast} {T : SpanTable} {bs : List SquareBucket} {price : ℤ}
    (G : SquareMerge W gs) (hW : checkWeights tier W = true) (hF : F.Ok T) (S : T.Sound)
    (hA : checkCoeffChunk A 0 gs = true) (hB : 0 < B)
    (hCheck : checkBuckets F A B gs.length ⟨gs.length,price⟩ ⟨0,0⟩ bs = true)
    (hPrice : price < (4096^2 : ℤ)*(K+1)) (hTier : 61 ≤ tier) (u : ℕ) :
    blockCount ((tier+1 : ℕ) : ℝ) u B ≤ K := by
  apply rawSquare_of_prices G hW hTier u
  have hBucket := squareBuckets_sound (u := u) G hW hA hB hF S hCheck
  simp only [Nat.Ico_zero_eq_range,sub_zero] at hBucket
  rw [sum_groupAt gs (fun g => g.coefficient*(wheelMultipleCount modulus19 u B g.key : ℤ)),
    ← List.sum_toFinset _ G.nodup] at hBucket
  exact hBucket.trans_lt hPrice

end Legendre.P2.Smooth.Wheel
