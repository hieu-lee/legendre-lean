import Legendre.FourSieve

/-!
# Weighted charges at fixed or proportional scale

Small dyadic blocks are charged their separate reciprocal bounds before
using summation by parts. Large blocks use four proportional cutoffs,
so every logarithm needed is a fixed, rationally bounded constant.
-/
namespace Legendre.Four
open Finset Rough WeightedLabels WeightedShell

abbrev quoteOK (v d : ℚ) : Prop :=
  0 ≤ d ∧ v ≤ ∑ t ∈ range 12, d^t / (Nat.factorial t : ℚ)

private theorem bill_upper {l b : ℕ} (hl : 0 < l) (hlb : l ≤ b)
    {Q : ℚ} (hq : quoteOK ((b:ℚ)/l) Q) :
    budget (shell l b) b ≤ (b:ℚ)*Q - ((l:ℚ)-3)*((b:ℚ)/l-1) := by
  have hp : ∀ p ∈ shell l b, Nat.Prime p ∧ 2^l < p := fun p h =>
    ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).1⟩
  have h := budget_bound hl hlb hp
  have hb := hl.trans_le hlb
  have h1 := exp_quote (by positivity) hq.1 hq.2
  push_cast at h1
  have hh : (budget (shell l b) b : ℝ) ≤ (b:ℝ)*Q - ((l:ℝ)-3)*((b:ℝ)/l-1) :=
    h.trans (sub_le_sub (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg b)) le_rfl)
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact hh

/-- Linear majorant at proportional cutoffs `i k` and `u k`. -/
def bill (u i k : ℕ) (Q : ℚ) : ℚ :=
  ((u:ℚ)*Q-u+i)*k + 3*((u:ℚ)/i-1)

theorem aligned_bill {u i k : ℕ} (hk : 0 < k) (hi : 0 < i) (hiu : i ≤ u)
    {Q : ℚ} (hq : quoteOK ((u:ℚ)/i) Q) :
    budget (shell (i*k) (u*k)) (u*k) ≤ bill u i k Q := by
  have he : ((u*k:ℕ):ℚ)/((i*k:ℕ):ℚ) = (u:ℚ)/i := by
    push_cast
    field_simp
  have h := bill_upper (Nat.mul_pos hi hk) (Nat.mul_le_mul_right k hiu)
    (Q := Q) (by rwa [he])
  refine h.trans_eq ?_
  rw [he,bill]
  push_cast
  field_simp
  ring

private def small_weight (i : ℕ) : ℚ := if i = 4 then 222/1000 else Sharp.limit i

private theorem unit_cap {i b : ℕ} (hi : 4 ≤ i) :
    budget (shell i (i+1)) b ≤ ((b-i:ℕ):ℚ) * small_weight i := by
  have hu : ∑ p ∈ shell i (i+1), 1 / (p:ℚ) ≤ small_weight i := by
    by_cases h : i = 4
    · subst i
      decide +kernel
    · rw [small_weight, if_neg h]
      exact Sharp.shell_mass (by omega) (fun _ hp => (mem_filter.mp hp).2)
        (fun _ hp => mem_Ioc.mp (mem_filter.mp hp).1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _))
  rw [budget,mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [← mul_div_assoc, mul_one]
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2)
    (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  exact div_le_div_of_nonneg_right (by unfold fee; exact_mod_cast Nat.sub_le_sub_left h b)
    (Nat.cast_nonneg _)

private theorem add_unit {i b : ℕ} (hi : 4 ≤ i) :
    budget (shell i b) b ≤ budget (shell (i+1) b) b + ((b-i:ℕ):ℚ)*small_weight i := by
  have hsub : shell i b ⊆ shell (i+1) b ∪ shell i (i+1) := by
    intro p hp
    obtain ⟨hu,hp⟩ := mem_filter.mp hp
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hu
    by_cases he : 2^(i+1) < p
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨he,hi⟩,hp⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lo,not_lt.mp he⟩,hp⟩)
  have hd : Disjoint (shell (i+1) b) (shell i (i+1)) := by
    refine disjoint_left.mpr fun p hp h => ?_
    exact not_lt.mpr (mem_Ioc.mp (mem_filter.mp h).1).2 (mem_Ioc.mp (mem_filter.mp hp).1).1
  refine le_trans ?_ (add_le_add_right (unit_cap (b := b) hi) (budget (shell (i+1) b) b))
  rw [budget,budget,budget,← sum_union hd]
  exact sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)

private def low (k b : ℕ) : ℚ := ∑ j ∈ Ico k 12, ((b-j:ℕ):ℚ) * small_weight j

private theorem truncate {k b : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 12) :
    budget (shell k b) b ≤ budget (shell 12 b) b + low k b := by
  induction hk' using Nat.decreasingInduction with
  | self => simp [low]
  | of_succ k h ih =>
    have hx : Ico k 12 = insert k (Ico (k+1) 12) := by
      ext p
      simp only [mem_insert, mem_Ico]
      omega
    have H := ih (by omega)
    rw [low,hx,sum_insert (by simp : k ∉ Ico (k+1) 12)]
    rw [low] at H
    linarith only [H, add_unit (b := b) hk]

def earlyBill (k b : ℕ) (Q : ℚ) : ℚ :=
  low k b + if 12 ≤ b then (b:ℚ)*Q - 9*((b:ℚ)/12-1) else 0

theorem early_bill {k b : ℕ} (hk : 4 ≤ k) (hk' : k ≤ 12)
    {Q : ℚ} (hq : quoteOK ((b:ℚ)/12) Q) :
    budget (shell k b) b ≤ earlyBill k b Q := by
  refine (truncate hk hk').trans ?_
  rw [earlyBill,add_comm]
  apply add_le_add_right
  split_ifs with h
  · have hh := bill_upper (by decide : 0 < 12) h (Q := Q) (by simpa using hq)
    norm_num at hh
    exact hh
  · have he : shell 12 b = ∅ := by
      simp [shell,Ioc_eq_empty_of_le (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_ge h))]
    simp [he,budget]

end Legendre.Four
