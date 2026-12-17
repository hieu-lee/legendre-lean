import Legendre.FactorShell
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases

/-! Exact changes of incidence coordinates for the square-window log score. -/

namespace Legendre.Atlas
open Finset
variable {I A : Finset ℕ} {u : ℕ → ℚ}

theorem shadow (I : Finset ℕ) (n : ℕ) (f : Finset ℕ → ℕ → ℚ) :
    (∑ A ∈ I.powersetCard n, ∑ i ∈ I \ A, f A i) =
      ∑ B ∈ I.powersetCard (n+1), ∑ i ∈ B, f (B.erase i) i := by
  rw [sum_sigma', sum_sigma']
  refine sum_bij' (fun a _ => ⟨insert a.2 a.1,a.2⟩) (fun b _ => ⟨b.1.erase b.2,b.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨A,i⟩ h
    obtain ⟨ha,hi⟩ := mem_sigma.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp ha
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset hi hs, by rw [card_insert_of_notMem hn, hc]⟩,mem_insert_self ..⟩
  · rintro ⟨B,i⟩ h
    obtain ⟨hb,hi⟩ := mem_sigma.mp h
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hb
    exact mem_sigma.mpr ⟨mem_powersetCard.mpr
      ⟨(erase_subset i B).trans hs,by rw [card_erase_of_mem hi,hc,Nat.add_sub_cancel]⟩,
       mem_sdiff.mpr ⟨hs hi,notMem_erase i B⟩⟩
  · rintro ⟨A,i⟩ h
    dsimp only
    rw [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]
  · rintro ⟨B,i⟩ h
    dsimp only
    rw [insert_erase (mem_sigma.mp h).2]
  · rintro ⟨A,i⟩ h
    dsimp only
    rw [erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2]

theorem shadow_sum (I : Finset ℕ) (n : ℕ) (f : Finset ℕ → ℚ) :
    (∑ A ∈ I.powersetCard n, ∑ i ∈ I \ A, f (insert i A)) =
      (n+1:ℚ) * ∑ B ∈ I.powersetCard (n+1), f B := by
  rw [shadow I n (fun A i => f (insert i A)),mul_sum]
  refine sum_congr rfl fun B hB => ?_
  have he : (∑ i ∈ B, f (insert i (B.erase i))) = ∑ _ ∈ B, f B :=
    sum_congr rfl fun i hi => by rw [insert_erase hi]
  rw [he,sum_const,nsmul_eq_mul,(mem_powersetCard.mp hB).2]
  norm_num

theorem flip (I : Finset ℕ) (k l : ℕ) (h : I.card = k+l) (f : Finset ℕ → ℚ) :
    (∑ A ∈ I.powersetCard k, f (I \ A)) = ∑ B ∈ I.powersetCard l, f B := by
  refine sum_bij' (fun A _ => I \ A) (fun B _ => I \ B) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro A hA
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
    exact mem_powersetCard.mpr ⟨sdiff_subset,
      by rw [card_sdiff_of_subset hs,h,hc]; omega⟩
  · intro B hB
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hB
    exact mem_powersetCard.mpr ⟨sdiff_subset,
      by rw [card_sdiff_of_subset hs,h,hc]; omega⟩
  · exact fun _ hA => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hA).1
  · exact fun _ hB => Finset.sdiff_sdiff_eq_self (mem_powersetCard.mp hB).1

def height (u : ℕ → ℚ) (I : Finset ℕ) := ∑ i ∈ I, u i

theorem height_sdiff (u : ℕ → ℚ) (hs : A ⊆ I) :
    height u (I \ A) + height u A = height u I := sum_sdiff hs

theorem height_succ (u : ℕ → ℚ) (I : Finset ℕ) (n : ℕ) :
    (∑ B ∈ I.powersetCard (n+1), height u B) =
      (I.card.choose n : ℚ) * height u I - ∑ A ∈ I.powersetCard n, height u A := by
  have he := shadow I n (fun _ i => u i)
  change (∑ A ∈ I.powersetCard n, height u (I \ A)) =
    ∑ B ∈ I.powersetCard (n+1), height u B at he
  rw [← he,eq_sub_iff_add_eq,← sum_add_distrib]
  refine (sum_congr rfl fun A hA =>
    height_sdiff u (mem_powersetCard.mp hA).1).trans ?_
  rw [sum_const,nsmul_eq_mul,card_powersetCard]

theorem height_pair (u : ℕ → ℚ) (I : Finset ℕ) :
    (∑ B ∈ I.powersetCard 2, height u B) = (I.card-1:ℚ) * height u I := by
  rw [height_succ u I 1, height_succ u I 0,powersetCard_zero,sum_singleton]
  simp only [height,sum_empty,Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one]
  ring

theorem height_triple (u : ℕ → ℚ) (I : Finset ℕ) :
    (∑ B ∈ I.powersetCard 3, height u B) =
      ((I.card.choose 2:ℚ)-I.card+1) * height u I := by
  rw [height_succ u I 2,height_pair]
  ring

theorem height_floor {k : ℕ} (hA : A ∈ I.powersetCard k)
    (hu : ∀ i ∈ I, (1801:ℚ) ≤ u i) :
    (k:ℚ)*1801 ≤ height u A := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hA
  have h := sum_le_sum (s:=A) fun i hi => hu i (hs hi)
  rwa [sum_const,nsmul_eq_mul,hc] at h

def faces (u : ℕ → ℚ) (b : ℚ) (k : ℕ) (I : Finset ℕ) : ℚ :=
  ∑ A ∈ I.powersetCard k, max (b - height u A) 0

def pair (u : ℕ → ℚ) (I : Finset ℕ) := faces u 8860 2 I
def triple (u : ℕ → ℚ) (I : Finset ℕ) := faces u 9500 3 I

theorem triple_nonneg (u : ℕ → ℚ) (I : Finset ℕ) : 0 ≤ triple u I :=
  sum_nonneg fun _ _ => le_max_right ..

theorem faces_all {k : ℕ} {b : ℚ}
    (h : ∀ A ∈ I.powersetCard k, height u A ≤ b) :
    faces u b k I = (I.card.choose k : ℚ)*b - ∑ A ∈ I.powersetCard k, height u A := by
  unfold faces
  refine (sum_congr rfl (fun A hA => max_eq_left (sub_nonneg.mpr (h A hA)))).trans ?_
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,card_powersetCard]

end Legendre.Atlas
