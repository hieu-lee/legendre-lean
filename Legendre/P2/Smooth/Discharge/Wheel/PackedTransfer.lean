import Legendre.P2.Smooth.Discharge.Wheel.Blocks
import Legendre.P2.Smooth.Discharge.Wheel.PackedScan

namespace Legendre.P2.Smooth.Wheel

open Classical Finset Greaves PackedScan

theorem blockCount_le_packed {ps : List ℕ} {z : ℝ}
    (hp : ∀ p ∈ ps, p.Prime) (hz : ∀ p ∈ ps, (p : ℝ) < z) (u k : ℕ) :
    blockCount z u k ≤ wheelCount ps.prod (u+1) k := by
  unfold blockCount wheelCount
  apply card_le_card_of_injOn (fun m => m-(u+1))
  · intro m hm
    obtain ⟨hmI,hmR⟩ := mem_filter.mp (show m ∈ _ from hm)
    obtain ⟨hL,hR⟩ := Finset.mem_Ioc.mp hmI
    have hmEq : u+1+(m-(u+1)) = m := by omega
    have hoff : m-(u+1) < k := by omega
    refine mem_filter.mpr ⟨mem_range.mpr hoff,?_⟩
    change (u+1+(m-(u+1))).Coprime ps.prod
    rw [hmEq,Nat.coprime_list_prod_right_iff]
    intro p hps
    rw [Nat.coprime_comm,(hp p hps).coprime_iff_not_dvd]
    exact (Greaves.rough_iff (by omega) z).mp hmR p
      (mem_primesIn.mpr ⟨hp p hps,Nat.cast_nonneg _,hz p hps⟩)
  · intro a ha b hb hab
    have ha' := (Finset.mem_Ioc.mp (mem_filter.mp (show a ∈ _ from ha)).1).1
    have hb' := (Finset.mem_Ioc.mp (mem_filter.mp (show b ∈ _ from hb)).1).1
    change a-(u+1) = b-(u+1) at hab
    calc
      a = u+1+(a-(u+1)) := (Nat.add_sub_of_le (Nat.succ_le_of_lt ha')).symm
      _ = u+1+(b-(u+1)) := congrArg (u+1+·) hab
      _ = b := Nat.add_sub_of_le (Nat.succ_le_of_lt hb')

theorem blockCount_le_checkedPacked {ps : List ℕ} {z : ℝ} {width top bits extra : ℕ}
    {g : Prog} (hp : ∀ p ∈ ps, p.Prime) (hz : ∀ p ∈ ps, (p : ℝ) < z)
    (h : scanMax bits ps extra g width top = true) (u : ℕ) :
    blockCount z u width ≤ top :=
  (blockCount_le_packed hp hz u width).trans (scanMax_sound hp h (u+1))

end Legendre.P2.Smooth.Wheel
