import Legendre.FactorShell
import Legendre.Rough

/-!
# Comparing dyadic Euler products by the cumulative logarithmic charge

With a fixed lower dyadic index j, set W(P) = ∑_{p∈P} ⌊log₂ p⌋/p.
Adding the largest prime p can only increase (j−12/5+W(P))·density(P):
the simultaneous factorial bound up to the next power of two gives
j−12/5+W(P) ≤ ⌊log₂ p⌋, precisely what the one-prime step needs.
-/

namespace Legendre.Level
open Finset Rough

private theorem invariant {j : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 2^j < p) :
    (j:ℚ)-12/5 ≤ ((j:ℚ)-12/5 + ∑ p ∈ S, (Nat.log 2 p:ℚ)/p) * density S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    · let p := S.max' h
      let i := Nat.log 2 p
      let T := S.erase p
      have hp : p ∈ S := S.max'_mem h
      have hj : j ≤ i := Nat.le_log_of_pow_le (by decide : 1 < 2) (hS p hp).2.le
      have hu : ∀ q ∈ S, q.Prime ∧ 2^j < q ∧ q ≤ 2^(i+1) := by
        intro q hq
        have hqp : q ≤ p := le_max' S q hq
        exact ⟨(hS _ hq).1,(hS _ hq).2,hqp.trans
          (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le⟩
      have hmass := FactorShell.log_mass (by omega : j ≤ i+1) hu
      push_cast at hmass
      have ht : ∀ q ∈ T, q.Prime ∧ 2^j < q := fun q hq => hS q (mem_erase.mp hq).2
      have hpos : (0:ℚ) < p := by exact_mod_cast (hS p hp).1.pos
      have hn : p ∉ T := notMem_erase _ _
      have he : insert p T = S := insert_erase hp
      have hw : (∑ q ∈ S, (Nat.log 2 q:ℚ)/q) =
          i/(p:ℚ) + ∑ q ∈ T, (Nat.log 2 q:ℚ)/q := by rw [← he,sum_insert hn]
      have hd : density S = (1-1/(p:ℚ))*density T := by rw [← he,density_insert hn]
      refine (ih T (erase_ssubset hp) ht).trans ?_
      rw [hd,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (density_pos (fun q hq => (ht q hq).1)).le
      have hg := mul_le_mul_of_nonneg_right hmass (show 0 ≤ (1:ℚ)/p from
        div_nonneg zero_le_one hpos.le)
      simp only [div_eq_mul_inv] at hw hg ⊢
      linarith only [hw,hg]
    · rw [not_nonempty_iff_eq_empty.mp h]
      simp [density]

/-- A shell needs only a linear comparison of its endpoint exponents,
even when some sieving primes are omitted. -/
theorem shell_ratio {j k : ℕ} (hjk : j ≤ k) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ 2^j < p ∧ p ≤ 2^k) :
    (j:ℚ)-12/5 ≤ ((k:ℚ)-1) * density S := by
  have h₁ := invariant (j:=j) (S:=S) (fun p h => ⟨(hS _ h).1,(hS _ h).2.1⟩)
  have h₂ := FactorShell.log_mass hjk hS
  have h₃ := density_pos (S:=S) (fun p hp => (hS _ hp).1)
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ h₃.le]

/-- Comparison with the first scale; the coefficient on the right
grows only linearly, rather than as the square of the index. -/
theorem ratio {j k : ℕ} (hjk : j ≤ k) :
    ((j:ℚ)-12/5) * density (through (2^j)) ≤ ((k:ℚ)-1) * density (through (2^k)) := by
  let S := through (2^k) \ through (2^j)
  have hS : ∀ p ∈ S, p.Prime ∧ 2^j < p ∧ p ≤ 2^k := by
    intro p hp
    obtain ⟨h0,h1⟩ := mem_sdiff.mp hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp h0
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact ⟨hp',lt_of_not_ge (fun hh => h1 (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hh⟩,hp'⟩)),hu⟩
  have hs : through (2^j) ⊆ through (2^k) := by
    intro p hp
    obtain ⟨hi,hp'⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hl,hu.trans (Nat.pow_le_pow_right (by decide) hjk)⟩,hp'⟩
  have he : density S * density (through (2^j)) = density (through (2^k)) := prod_sdiff hs
  rw [← he,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (shell_ratio hjk hS)
    (density_pos (S:=through (2^j)) (fun p hp => (mem_filter.mp hp).2)).le

end Legendre.Level
