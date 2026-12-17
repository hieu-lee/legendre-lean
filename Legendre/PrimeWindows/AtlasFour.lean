import Legendre.PrimeWindows.AtlasCounts

namespace Legendre.Atlas
open Finset
variable {I : Finset ℕ} {u : ℕ → ℚ}

theorem three (hr : I.card = 3) (hu : ∀ i ∈ I, u i ≤ 11000)
    (hl : 19999 ≤ height u I) : pair u I = 0 := by
  apply sum_eq_zero
  intro A hA
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
  have h : height u (I \ A) ≤ 11000 := by
    refine le_trans (sum_le_sum (s:=I \ A) fun i hi => hu i (mem_sdiff.mp hi).1) ?_
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,hr,hc]
    norm_num
  exact max_eq_right (by linarith only [height_sdiff u hs,h,hl])

private theorem pair_insert {i : ℕ} (hi : i ∉ I) (u : ℕ → ℚ) :
    pair u (insert i I) = pair u I + ∑ j ∈ I, max (8860 - (u i + u j)) 0 := by
  have hd : Disjoint (I.powersetCard 2) ((I.powersetCard 1).image (insert i)) := by
    refine disjoint_left.mpr fun A hA hB => ?_
    obtain ⟨B,_,rfl⟩ := mem_image.mp hB
    exact hi ((mem_powersetCard.mp hA).1 (mem_insert_self ..))
  have hin : Set.InjOn (fun A : Finset ℕ => insert i A) (↑(I.powersetCard 1) : Set (Finset ℕ)) := by
    intro A hA B hB he
    have ha : i ∉ A := fun h => hi ((mem_powersetCard.mp hA).1 h)
    have hb : i ∉ B := fun h => hi ((mem_powersetCard.mp hB).1 h)
    exact (erase_insert ha).symm.trans ((congrArg (fun S : Finset ℕ => S.erase i) he).trans
      (erase_insert hb))
  unfold pair faces
  rw [powersetCard_succ_insert hi 1,sum_union hd,sum_image hin,powersetCard_one,Finset.sum_map]
  apply congrArg (_ + ·)
  refine sum_congr rfl fun j hj => ?_
  have hne : i ≠ j := by rintro rfl; contradiction
  change max (8860 - height u {i,j}) 0 = _
  rw [height,sum_pair hne]

private theorem cut_add {x y d : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 ≤ d) :
    max (x-d) 0 + max (y-d) 0 ≤ max (x+y-d) 0 := by
  rcases le_total x d with h | h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_add]
    exact max_le_max (by linarith only [hx]) le_rfl
  · rw [max_eq_left (sub_nonneg.mpr h)]
    refine le_trans ?_ (le_max_left ..)
    rw [← le_sub_iff_add_le',max_le_iff]
    constructor <;> linarith only [hd,hy]

private theorem matching {a b s : ℚ} (hh : a+b=s) (hs : 19999 ≤ s) :
    max (8860-a) 0 + max (8860-b) 0 ≤ max (|a-s/2| - (s/2-8860)) 0 := by
  rcases le_total a (s/2) with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h),
      max_eq_right (by linarith only [hh,hs,h] : 8860-b ≤ 0),add_zero]
    exact max_le_max (by linarith) le_rfl
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      max_eq_right (by linarith only [hh,hs,h] : 8860-a ≤ 0),zero_add]
    exact max_le_max (by linarith) le_rfl

private theorem centered {a b c d s : ℚ} (he : a+b+c+d=s)
    (ha : 1801 ≤ a ∧ a ≤ 11000) (hb : 1801 ≤ b ∧ b ≤ 11000)
    (hc : 1801 ≤ c ∧ c ≤ 11000) (hd : 1801 ≤ d ∧ d ≤ 11000)
    (hl : 19999 ≤ s) (hh : s ≤ 20001) :
    |a+b-s/2| + |a+c-s/2| + |a+d-s/2| ≤ 12001 := by
  rcases le_total (a+b-s/2) 0 with h|h <;> first | rw [abs_of_nonpos h] | rw [abs_of_nonneg h]
  all_goals
    rcases le_total (a+c-s/2) 0 with h|h <;> first | rw [abs_of_nonpos h] | rw [abs_of_nonneg h]
  all_goals
    rcases le_total (a+d-s/2) 0 with h|h <;> first | rw [abs_of_nonpos h] | rw [abs_of_nonneg h]
  all_goals linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hd.1,hd.2,he,hl,hh]

private theorem four_scalar {a b c d : ℚ}
    (ha : 1801 ≤ a ∧ a ≤ 11000) (hb : 1801 ≤ b ∧ b ≤ 11000)
    (hc : 1801 ≤ c ∧ c ≤ 11000) (hd : 1801 ≤ d ∧ d ≤ 11000)
    (hl : 19999 ≤ a + b + c + d) (hh : a + b + c + d ≤ 20001) :
    max (8860-(c+d)) 0 + (max (8860-(b+c)) 0 + max (8860-(b+d)) 0) +
      (max (8860-(a+b)) 0 + (max (8860-(a+c)) 0 + max (8860-(a+d)) 0)) ≤ 11000 := by
  let s := a+b+c+d
  have h₁ := matching (a:=a+b) (b:=c+d) (s:=s) (by unfold s; ring) hl
  have h₂ := matching (a:=a+c) (b:=b+d) (s:=s) (by unfold s; ring) hl
  have h₃ := matching (a:=a+d) (b:=b+c) (s:=s) (by unfold s; ring) hl
  have hs : 0 ≤ s/2-8860 := by unfold s; linarith only [hl]
  have hx := cut_add (abs_nonneg (a+b-s/2)) (abs_nonneg (a+c-s/2)) hs
  have hy := cut_add (add_nonneg (abs_nonneg (a+b-s/2)) (abs_nonneg (a+c-s/2)))
    (abs_nonneg (a+d-s/2)) hs
  have hz : max (|a+b-s/2|+|a+c-s/2|+|a+d-s/2|-(s/2-8860)) 0 ≤ 11000 := by
    exact max_le (by unfold s; linarith only [centered rfl ha hb hc hd hl hh,hl]) (by norm_num)
  linarith only [h₁,h₂,h₃,hx,hy,hz]

theorem four (hr : I.card = 4) (hu : ∀ i ∈ I, 1801 ≤ u i ∧ u i ≤ 11000)
    (hl : 19999 ≤ height u I) (hh : height u I ≤ 20001) : pair u I ≤ 11000 := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := card_eq_four.mp hr
  have ha : a ∉ ({b,c,d} : Finset ℕ) := by simp [hab,hac,had]
  have hb : b ∉ ({c,d} : Finset ℕ) := by simp [hbc,hbd]
  have he : pair u {c,d} = max (8860 - (u c+u d)) 0 := by
    unfold pair faces
    have h : ({c,d}:Finset ℕ).card = 2 := by simp [hcd]
    rw [← h,powersetCard_self,sum_singleton,height,sum_pair hcd]
  rw [pair_insert ha,pair_insert hb,he,sum_pair hcd,sum_insert hb,sum_pair hcd]
  rw [height,sum_insert ha,sum_insert hb,sum_pair hcd] at hl hh
  exact four_scalar (hu a (by simp)) (hu b (by simp)) (hu c (by simp)) (hu d (by simp))
    (by linarith only [hl]) (by linarith only [hh])

end Legendre.Atlas
