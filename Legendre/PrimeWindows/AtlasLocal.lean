import Legendre.PrimeWindows.AtlasFour
import Legendre.PrimeWindows.AtlasMany

namespace Legendre.Atlas
open Finset
variable {I : Finset ℕ} {u : ℕ → ℚ}

private theorem short_label (hr : 2 ≤ I.card) (hu : ∀ i ∈ I, (1801:ℚ) ≤ u i)
    (hh : height u I ≤ 9001) :
    12999 + pair u I ≤ (I.card:ℚ)*11000 - height u I + 78/100 * triple u I := by
  have hn := fun i hi => (by linarith only [hu i hi] : 0 ≤ u i)
  by_cases h : I.card = 2
  · have he : pair u I = max (8860 - height u I) 0 := by
      unfold pair faces
      rw [← h,powersetCard_self,sum_singleton]
    rw [he,h,← le_sub_iff_add_le',max_le_iff]
    norm_num
    constructor <;> linarith only [hh,triple_nonneg u I]
  have rub : I.card ≤ 4 := by
    have h₀ := sum_le_sum hu
    rw [sum_const,nsmul_eq_mul] at h₀
    change _ ≤ height u I at h₀
    by_contra! h
    have hf : (5:ℚ) ≤ I.card := by exact_mod_cast (show 5 ≤ I.card by omega)
    linarith only [hh,h₀,hf]
  have hp : ∀ A ∈ I.powersetCard 2, height u A ≤ 8860 := by
    intro A hA
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
    have h₁ := sum_le_sum (s:=I \ A) fun i hi => hu i (mem_sdiff.mp hi).1
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,hc] at h₁
    have h₂ : (1:ℚ) ≤ ↑(I.card-2) := by exact_mod_cast (show 1 ≤ I.card-2 by omega)
    change _ ≤ height u (I \ A) at h₁
    linarith only [h₁,h₂,height_sdiff u hs,hh]
  have ht : ∀ A ∈ I.powersetCard 3, height u A ≤ 9500 := by
    exact fun A hA => le_trans (sum_le_sum_of_subset_of_nonneg
      (mem_powersetCard.mp hA).1 (fun i hi _ => hn i hi)) (hh.trans (by norm_num))
  have hpos : 0 ≤ height u I := sum_nonneg hn
  rw [pair,triple,faces_all hp,faces_all ht,height_pair,height_triple]
  rcases (by omega : I.card = 3 ∨ I.card = 4) with r|r <;> rw [r] <;>
    norm_num [Nat.choose_two_right,Nat.choose_succ_self_right] <;> linarith only [hh,hpos]

theorem local_lower (hu : ∀ i ∈ I, (1801:ℚ) ≤ u i ∧ u i ≤ 11000)
    (hh : height u I ≤ 20001)
    (hs : 3 ≤ I.card ∧ 19999 ≤ height u I ∨ 2 ≤ I.card ∧ height u I ≤ 9001) :
    12999 + pair u I ≤ (I.card:ℚ)*11000 - height u I + 78/100 * triple u I := by
  have hlo : ∀ i ∈ I, (1801:ℚ) ≤ u i := fun i hi => (hu i hi).1
  rcases hs with ⟨hr,hl⟩ | ⟨hr,hl⟩
  · have ht := triple_nonneg u I
    rcases (by omega : I.card = 3 ∨ I.card = 4 ∨ I.card = 5 ∨ I.card = 6 ∨ 7 ≤ I.card)
      with h|h|h|h|h
    · have h₁ := three h (fun i hi => (hu i hi).2) hl
      rw [h]; norm_num; linarith only [h₁,hh,ht]
    · have h₁ := four h hu hl hh
      rw [h]; norm_num; linarith only [h₁,hh,ht]
    · have h₁ := five h hlo hl hh
      rw [h]; norm_num; linarith only [h₁,hh]
    · have h₁ := six h hlo hl hh
      rw [h]; norm_num; linarith only [h₁,hh]
    · linarith only [many h hlo hh,hh]
  · exact short_label hr hlo hl

end Legendre.Atlas
