import Legendre.PrimeWindows.AtlasCounts

/-! A charged pair is paid for by a family of neighbouring triples.
For six factors the transverse triples are the complements of the direct
incidences. Above six factors use the direct incidence estimate instead. -/

namespace Legendre.Atlas
open Finset
variable {I : Finset ℕ} {u : ℕ → ℚ}

theorem five (hr : I.card = 5) (hu : ∀ i ∈ I, (1801:ℚ) ≤ u i)
    (hl : 19999 ≤ height u I) (hh : height u I ≤ 20001) :
    pair u I - 78/100 * triple u I ≤ 22000 := by
  let f := fun A => max (9500 - height u A) 0
  have hf : triple u I = ∑ A ∈ I.powersetCard 2, f (I \ A) :=
    (flip I 2 3 hr f).symm
  have h : pair u I - 78/100 * triple u I ≤
      ∑ A ∈ I.powersetCard 2, 78/100 * (10501 - height u A) := by
    rw [hf,mul_sum,pair,faces,← sum_sub_distrib]
    refine sum_le_sum fun A hA => ?_
    have h₁ := height_floor hA hu
    have h₂ := height_sdiff u (mem_powersetCard.mp hA).1
    have h₃ : 9500 - height u (I \ A) ≤ f (I \ A) := le_max_left ..
    have h₄ : 0 ≤ f (I \ A) := le_max_right ..
    norm_num at h₁
    rw [sub_le_iff_le_add,max_le_iff]
    constructor <;> linarith only [hh,h₁,h₂,h₃,h₄]
  rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,card_powersetCard,height_pair,hr] at h
  norm_num [show Nat.choose 5 2 = 10 by decide] at h
  linarith only [h,hl]

theorem six (hr : I.card = 6) (hu : ∀ i ∈ I, (1801:ℚ) ≤ u i)
    (hl : 19999 ≤ height u I) (hh : height u I ≤ 20001) :
    pair u I - 78/100 * triple u I ≤ 33000 := by
  let f := fun A => max (9500 - height u A) 0
  have h : 4 * pair u I ≤
      ∑ A ∈ I.powersetCard 2, (4*(8860 - height u A) +
        ∑ i ∈ I \ A, f (I \ (insert i A))) := by
    rw [pair,faces,mul_sum]
    refine sum_le_sum fun A hA => ?_
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
    have h₁ : ∀ i ∈ I \ A, height u A - 8860 ≤ f (I \ (insert i A)) := by
      intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      have he := height_sdiff u (insert_subset hi hs)
      have hi' : height u (insert i A) = u i + height u A := sum_insert hn
      refine le_trans ?_ (le_max_left ..)
      linarith only [he,hi',hh,hu i hi]
    have h₂ := sum_le_sum h₁
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,hr,hc] at h₂
    norm_num at h₂
    have h₃ : 0 ≤ ∑ i ∈ I \ A, f (I \ insert i A) :=
      sum_nonneg fun _ _ => le_max_right ..
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 4),max_le_iff]
    constructor <;> linarith only [h₂,h₃]
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,
    card_powersetCard,height_pair,hr,shadow_sum I 2 (fun B => f (I \ B)),
    flip I 3 3 hr f] at h
  have he : (∑ A ∈ I.powersetCard 3, f A) = triple u I := rfl
  rw [he] at h
  norm_num [show Nat.choose 6 2 = 15 by decide] at h
  linarith only [h,hl,triple_nonneg u I]

private theorem many_edge {A : Finset ℕ} (hr : 7 ≤ I.card)
    (hh : height u I ≤ 20001) (hA : A ∈ I.powersetCard 2) :
    3 * max (8860 - height u A) 0 ≤
      3 * (if I.card = 7 then (2000:ℚ) else 1600) +
      78/100 * ∑ i ∈ I \ A, max (9500 - height u (insert i A)) 0 := by
  let D := fun i => max (9500 - height u (insert i A)) 0
  have hn : 0 ≤ ∑ i ∈ I \ A, D i := sum_nonneg fun _ _ => le_max_right ..
  have hb : ∑ i ∈ I \ A, (9500 - height u A - u i) ≤ ∑ i ∈ I \ A, D i := by
    refine sum_le_sum fun i hi => ?_
    have he : height u (insert i A) = u i + height u A := sum_insert (mem_sdiff.mp hi).2
    exact (by linarith only [he] : 9500 - height u A - u i ≤
      9500 - height u (insert i A)).trans (le_max_left ..)
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,hc] at hb
  have he := height_sdiff u hs
  change _ - height u (I \ A) ≤ _ at hb
  change _ ≤ _ + 78/100 * ∑ i ∈ I \ A, D i
  rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℚ) ≤ 3),max_le_iff]
  by_cases hd : height u A ≤ 8860
  · have hlo := sub_nonneg.mpr (hd.trans (by norm_num : (8860:ℚ) ≤ 9500))
    split
    · rename_i h
      rw [h] at hb
      norm_num at hb
      constructor <;> linarith only [hh,he,hn,hb,hd]
    · rename_i h
      have hx : (6:ℚ) ≤ ↑(I.card-2) := by exact_mod_cast (show 6 ≤ I.card-2 by omega)
      have hz := mul_le_mul_of_nonneg_right hx hlo
      constructor <;> linarith only [hh,he,hn,hb,hd,hz]
  · split <;> constructor <;> linarith only [hn,hd]

theorem many (hr : 7 ≤ I.card) (hu : ∀ i ∈ I, (1801:ℚ) ≤ u i)
    (hh : height u I ≤ 20001) :
    pair u I - 78/100 * triple u I ≤ (I.card - 3 : ℚ) * 11000 := by
  have h := sum_le_sum (fun _ hA => many_edge hr hh hA)
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,card_powersetCard,← mul_sum,
    shadow_sum I 2 (fun A => max (9500 - height u A) 0)] at h
  change 3 * pair u I ≤ _ + 78/100 * ((↑(2:ℕ)+1)* triple u I) at h
  have hs : (I.card:ℚ)*1801 ≤ 20001 := by
    have h₀ := sum_le_sum hu
    rw [sum_const,nsmul_eq_mul] at h₀
    exact h₀.trans hh
  have hm : I.card ≤ 11 := by
    exact_mod_cast (show (I.card:ℚ) ≤ 11 from by
      by_contra! h
      have h' : (12:ℚ) ≤ I.card := by
        exact_mod_cast (show 12 ≤ I.card from
          Nat.succ_le_of_lt (by exact_mod_cast h : 11 < I.card))
      linarith only [hs,h'])
  have ht : (I.card.choose 2:ℚ)*(3*(if I.card = 7 then (2000:ℚ) else 1600)) ≤
      3 * ((I.card-3:ℚ)*11000) := by
    generalize I.card = r at hr hm ⊢
    interval_cases r <;> norm_num [Nat.choose_two_right]
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,ht]

end Legendre.Atlas
