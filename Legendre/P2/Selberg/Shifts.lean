import Legendre.P2.ShiftError
import Legendre.P2.Selberg.Counting

/-!
# Selberg's upper sieve on shift-averaged intervals

Apply the finite Selberg square of `Legendre.P2.Selberg` to each of S
translates (a+s, b+s] and sum before bounding the remainders: the pair
(d₁, d₂) of support moduli costs |λ_{d₁} λ_{d₂}|·[d₁, d₂]/4 in total
instead of S·|λ_{d₁} λ_{d₂}|.
-/

open Finset
namespace Legendre.P2.Selberg

/-- Multiples of d in (a, b] for naturals a ≤ b. -/
theorem card_multiples (a b d : ℕ) (hab : a ≤ b) :
    ((Ioc a b).filter (d ∣ ·)).card = b / d - a / d := by
  have hsub : (Ioc 0 a).filter (d ∣ ·) ⊆ (Ioc 0 b).filter (d ∣ ·) :=
    filter_subset_filter _ (Ioc_subset_Ioc_right hab)
  have he : (Ioc a b).filter (d ∣ ·) = (Ioc 0 b).filter (d ∣ ·) \ (Ioc 0 a).filter (d ∣ ·) := by
    ext m
    simp only [mem_filter, mem_Ioc, mem_sdiff]
    omega
  rw [he, card_sdiff_of_subset hsub, Nat.Ioc_filter_dvd_card_eq_div,
    Nat.Ioc_filter_dvd_card_eq_div]

private theorem image_cast (a b : ℕ) : ((Ioc a b).map Nat.castEmbedding : Finset ℤ).card = b - a := by
  rw [card_map, Nat.card_Ioc]

private theorem filter_map_cast (a b : ℕ) (p : ℤ → Prop) [DecidablePred p] :
    (((Ioc a b).map Nat.castEmbedding).filter p).card = ((Ioc a b).filter (fun m : ℕ => p (m : ℤ))).card := by
  rw [filter_map, card_map]
  rfl

/-- **Shift-averaged Selberg sieve.** Sum of the counts of integers coprime to P
over S translates of (a, b]. -/
theorem shift_selberg (D : Finset ℕ) (h1 : 1 ∈ D)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k)
    (P : ℕ) (hP : ∀ d ∈ D, d ∣ P) (a b S : ℕ) (hab : a ≤ b) :
    ∑ s ∈ range S, (((Ioc (a + s) (b + s)).filter (Nat.Coprime · P)).card : ℝ) ≤
      S * (b - a : ℕ) / gram D +
      ∑ d₁ ∈ D, ∑ d₂ ∈ D, |weight D d₁ * weight D d₂| * (Nat.lcm d₁ d₂ : ℝ) / 4 := by
  -- one translate
  have one : ∀ s, (((Ioc (a + s) (b + s)).filter (Nat.Coprime · P)).card : ℝ) ≤
      (b - a : ℕ) / gram D + ∑ d₁ ∈ D, ∑ d₂ ∈ D, weight D d₁ * weight D d₂ *
        ((((b + s) / Nat.lcm d₁ d₂ - (a + s) / Nat.lcm d₁ d₂ : ℕ) : ℝ) -
          ((b - a : ℕ) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by
    intro s
    have h := sifted_card_le ((Ioc (a + s) (b + s)).map Nat.castEmbedding) D h1 hclosed hsq P hP
    rw [filter_map_cast, image_cast, show b + s - (a + s) = b - a by omega] at h
    have hc : ((Ioc (a + s) (b + s)).filter (fun m : ℕ => Nat.Coprime (m : ℤ).natAbs P)) =
        (Ioc (a + s) (b + s)).filter (Nat.Coprime · P) := by
      simp [Int.natAbs_natCast]
    rw [hc] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun d₁ _ => sum_congr rfl fun d₂ _ => ?_
    unfold countRemainder
    rw [filter_map_cast, image_cast, show b + s - (a + s) = b - a by omega]
    have hm : ((Ioc (a + s) (b + s)).filter (fun m : ℕ => ((Nat.lcm d₁ d₂ : ℕ) : ℤ) ∣ (m : ℤ))) =
        (Ioc (a + s) (b + s)).filter (Nat.lcm d₁ d₂ ∣ ·) := by
      simp [Int.natCast_dvd_natCast]
    rw [hm, card_multiples _ _ _ (by omega)]
  calc ∑ s ∈ range S, (((Ioc (a + s) (b + s)).filter (Nat.Coprime · P)).card : ℝ)
      ≤ ∑ s ∈ range S, ((b - a : ℕ) / gram D + ∑ d₁ ∈ D, ∑ d₂ ∈ D, weight D d₁ * weight D d₂ *
        ((((b + s) / Nat.lcm d₁ d₂ - (a + s) / Nat.lcm d₁ d₂ : ℕ) : ℝ) -
          ((b - a : ℕ) : ℝ) / (Nat.lcm d₁ d₂ : ℝ))) := sum_le_sum fun s _ => one s
    _ = S * (b - a : ℕ) / gram D + ∑ d₁ ∈ D, ∑ d₂ ∈ D, weight D d₁ * weight D d₂ *
        ((((∑ s ∈ range S, ((b + s) / Nat.lcm d₁ d₂ - (a + s) / Nat.lcm d₁ d₂ : ℕ) : ℕ)) : ℝ) -
          S * ((b - a : ℕ) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_div_assoc, sum_comm]
        congr 1
        refine sum_congr rfl fun d₁ _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun d₂ _ => ?_
        rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ S * (b - a : ℕ) / gram D +
        ∑ d₁ ∈ D, ∑ d₂ ∈ D, |weight D d₁ * weight D d₂| * (Nat.lcm d₁ d₂ : ℝ) / 4 := by
        gcongr with d₁ hd₁ d₂ hd₂
        have hl : 0 < Nat.lcm d₁ d₂ := by
          have h₁ : 0 < d₁ := Nat.pos_of_ne_zero (fun h => by
            have := hsq d₁ hd₁; rw [h] at this; exact not_squarefree_zero this)
          have h₂ : 0 < d₂ := Nat.pos_of_ne_zero (fun h => by
            have := hsq d₂ hd₂; rw [h] at this; exact not_squarefree_zero this)
          exact Nat.lcm_pos h₁ h₂
        have he := Legendre.P2.Shifts.shift_error a b S _ hab hl
        have he' : |(((∑ s ∈ range S, ((b + s) / Nat.lcm d₁ d₂ - (a + s) / Nat.lcm d₁ d₂ : ℕ) : ℕ)) : ℝ)
            - S * ((b - a : ℕ) : ℝ) / (Nat.lcm d₁ d₂ : ℝ)| ≤ (Nat.lcm d₁ d₂ : ℝ) / 4 := by
          have h2 := (Rat.cast_le (K := ℝ)).mpr he
          simpa using h2
        calc weight D d₁ * weight D d₂ * _ ≤ |weight D d₁ * weight D d₂ * _| := le_abs_self _
          _ = |weight D d₁ * weight D d₂| * |_| := abs_mul _ _
          _ ≤ |weight D d₁ * weight D d₂| * ((Nat.lcm d₁ d₂ : ℝ) / 4) :=
              mul_le_mul_of_nonneg_left he' (abs_nonneg _)
          _ = _ := by ring

end Legendre.P2.Selberg
