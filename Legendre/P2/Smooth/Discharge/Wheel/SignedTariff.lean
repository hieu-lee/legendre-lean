import Legendre.P2.Smooth.Discharge.Wheel.PackedTransfer

namespace Legendre.P2.Smooth.Wheel

open Classical Finset Greaves PackedScan

def wheelMultipleCount (W u B d : ℕ) : ℕ :=
  (((Finset.Ioc u (u+B)).filter fun m => m.Coprime W).filter (d ∣ ·)).card

private theorem dvdQuot_width {u B d : ℕ} (hd : 0 < d) :
    B/d ≤ (u+B)/d-u/d ∧ (u+B)/d-u/d ≤ (B+d-1)/d := by
  have ha := Nat.div_add_mod u d
  have hb := Nat.div_add_mod B d
  have h₁ := Nat.mod_lt u hd
  have h₂ := Nat.mod_lt B hd
  have hAdd : (u+B)/d = u/d+B/d+(u%d+B%d)/d := by
    have hEq : u+B = (u%d+B%d)+d*(u/d+B/d) := by nlinarith
    simpa only [Nat.add_mul_div_left _ _ hd, add_comm] using
      congrArg (fun n : ℕ => n/d) hEq
  have hg : (u%d+B%d)/d ≤ (B%d+d-1)/d := Nat.div_le_div_right (by omega)
  have hr : (B+d-1)/d = B/d+(B%d+d-1)/d := by
    have hEq : B+d-1 = (B%d+d-1)+d*(B/d) := by omega
    have hDiv : (B+d-1)/d = ((B%d+d-1)+d*(B/d))/d :=
      congrArg (fun n : ℕ => n/d) hEq
    rw [hDiv, Nat.add_mul_div_left _ _ hd, add_comm]
  rw [hAdd, hr, add_assoc, Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left hg _⟩

/-- Dividing the multiples of a coprime divisor preserves the wheel.
The resulting width lies between the floor and ceiling of B/d. -/
theorem wheelMultipleCount_eq {W u B d : ℕ} (hd : 0 < d) (hcop : d.Coprime W) :
    wheelMultipleCount W u B d =
      wheelCount W (u/d+1) ((u+B)/d-u/d) := by
  let v := (u+B)/d
  let a := u/d
  have hS :
      ((Finset.Ioc u (u+B)).filter fun m => m.Coprime W).filter (d ∣ ·) =
      ((Finset.Ioc u (u+B)).filter (d ∣ ·)).filter fun m => (m/d).Coprime W := by
    ext m
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hm,hM⟩,hdiv⟩
      refine ⟨⟨hm,hdiv⟩,?_⟩
      obtain ⟨p,rfl⟩ := hdiv
      rw [Nat.mul_div_cancel_left _ hd]
      exact (Nat.coprime_mul_iff_left.mp hM).2
    · rintro ⟨⟨hm,hdiv⟩,hM⟩
      refine ⟨⟨hm,?_⟩,hdiv⟩
      obtain ⟨p,rfl⟩ := hdiv
      rw [Nat.mul_div_cancel_left _ hd] at hM
      exact Nat.coprime_mul_iff_left.mpr ⟨hcop,hM⟩
  have hSum := Greaves.sum_multiples u (u+B) d hd
    (fun m => if m.Coprime W then (1 : ℝ) else 0)
  simp only [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at hSum
  have hNat : (((Finset.Ioc u (u+B)).filter (d ∣ ·)).filter fun m => (m/d).Coprime W).card =
      ((Finset.Ioc a v).filter fun m => m.Coprime W).card := by exact_mod_cast hSum
  unfold wheelMultipleCount
  rw [hS,hNat]
  unfold wheelCount
  let e : ℕ ↪ ℕ := ⟨fun m => a+1+m, fun _ _ h => Nat.add_left_cancel h⟩
  have hMap : (Finset.range (v-a)).map e = Finset.Ioc a v := by
    ext m
    simp only [mem_map, mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨k,hk,rfl⟩
      change a < a+1+k ∧ a+1+k ≤ v
      omega
    · intro hm
      refine ⟨m-(a+1),by omega,?_⟩
      change a+1+(m-(a+1)) = m
      omega
  change ((Finset.Ioc a v).filter (fun m => m.Coprime W)).card =
    ((Finset.range (v-a)).filter (fun i => (a+1+i).Coprime W)).card
  calc
    _ = (((Finset.range (v-a)).map e).filter (fun m => m.Coprime W)).card := by rw [hMap]
    _ = ((Finset.range (v-a)).filter ((fun m => m.Coprime W) ∘ e)).card := by
      rw [Finset.filter_map,Finset.card_map]
    _ = _ := rfl

theorem wheelMultipleCount_bounds {W u B d : ℕ} (hd : 0 < d) (hcop : d.Coprime W)
    {lo hi : ℕ} (hlo : ∀ u, lo ≤ wheelCount W u (B/d))
    (hhi : ∀ u, wheelCount W u ((B+d-1)/d) ≤ hi) :
    lo ≤ wheelMultipleCount W u B d ∧ wheelMultipleCount W u B d ≤ hi := by
  have hMono (v : ℕ) : Monotone (wheelCount W v) := by
    intro a b h
    unfold wheelCount
    exact card_le_card (filter_subset_filter _ (range_mono h))
  rw [wheelMultipleCount_eq hd hcop]
  have h := dvdQuot_width (u := u) (B := B) hd
  exact ⟨(hlo _).trans (hMono _ h.1),(hMono _ h.2).trans (hhi _)⟩

/-- Signed prices use upper counts for positive coefficients and lower
counts for negative coefficients. The pointwise condition is the primal
mask test for a signed wheel row, or the expanded square majorant. -/
theorem signedTariff_sound {W u B K D : ℕ} {z : ℝ}
    (S : Finset ℕ) (weight : ℕ → ℤ) (lower upper : ℕ → ℕ)
    (hRough : ∀ m ∈ Finset.Ioc u (u+B), Rough m z → m.Coprime W)
    (hMajor : ∀ m ∈ Finset.Ioc u (u+B), m.Coprime W →
      (if Rough m z then (D : ℤ) else 0) ≤ ∑ d ∈ S, if d ∣ m then weight d else 0)
    (hCounts : ∀ d ∈ S, lower d ≤ wheelMultipleCount W u B d ∧
      wheelMultipleCount W u B d ≤ upper d)
    (hTariff : (∑ d ∈ S, weight d*(if 0 ≤ weight d then (upper d : ℤ) else lower d))
      < (D : ℤ)*(K+1)) :
    blockCount z u B ≤ K := by
  let T := (Finset.Ioc u (u+B)).filter fun m => m.Coprime W
  have hT : T.filter (fun m => Rough m z) =
      (Finset.Ioc u (u+B)).filter (fun m => Rough m z) := by
    ext m
    simp only [T,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hRough m h.1 h.2⟩,h.2⟩⟩
  have h1 : (D : ℤ)*blockCount z u B ≤ ∑ m ∈ T, ∑ d ∈ S, if d ∣ m then weight d else 0 := by
    have h := sum_le_sum (s := T) fun m hm =>
      hMajor m (mem_filter.mp hm).1 (mem_filter.mp hm).2
    rw [← sum_filter, sum_const, nsmul_eq_mul, hT] at h
    simpa only [blockCount,mul_comm] using h
  have h2 :
      (∑ m ∈ T, ∑ d ∈ S, if d ∣ m then weight d else 0) ≤
        ∑ d ∈ S, weight d*(if 0 ≤ weight d then (upper d : ℤ) else lower d) := by
    rw [sum_comm]
    apply sum_le_sum
    intro d hd
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    change weight d*(wheelMultipleCount W u B d : ℤ) ≤ _
    by_cases h : 0 ≤ weight d
    · rw [ite_eq_left h]
      exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (hCounts d hd).2) h
    · rw [ite_eq_right h]
      exact mul_le_mul_of_nonpos_left (Int.ofNat_le.mpr (hCounts d hd).1) (le_of_not_ge h)
  by_contra! h
  have h3 : (D : ℤ)*(K+1) ≤ (D : ℤ)*blockCount z u B := by
    apply mul_le_mul_of_nonneg_left _ (Int.natCast_nonneg _)
    exact_mod_cast Nat.succ_le_of_lt h
  exact (h3.trans (h1.trans h2)).not_gt hTariff

end Legendre.P2.Smooth.Wheel
