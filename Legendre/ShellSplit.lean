import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Summation by parts for nested prime slices

The upper estimates may be used on arbitrary subsets. Charge each
label at the final level for which it is eligible, then collect adjacent
coefficient differences. Only one additive error is paid per level.
-/

open Finset
namespace Legendre.LinearSieve

/-- Decompose an aggregate charge over decreasing, possibly repeated
cutoffs. No monotonicity of the multipliers f is needed, and each level
may carry its own additive error. -/
theorem split_shell_at {N : ℕ} (u : ℕ → ℕ) (f : ℕ → ℚ) (a b : ℕ → ℚ) (C : ℕ → ℚ)
    (P : Finset ℕ) (hu : Antitone u) (hp : ∀ p ∈ P, p ≤ u 0)
    (h : ∀ j ≤ N, ∀ Q : Finset ℕ, Q ⊆ P → (∀ p ∈ Q, p ≤ u j ∧ (j < N → u (j+1) < p)) →
      (∑ p ∈ Q, a p) ≤ f j * (∑ p ∈ Q, b p) + C j) :
    (∑ p ∈ P, a p) ≤ f N * (∑ p ∈ P, b p) +
      (∑ j ∈ range N, (f j - f (j+1)) * ∑ p ∈ P with u (j+1) < p, b p) +
      ∑ j ∈ range (N+1), C j := by
  let T (j : ℕ) := P.filter (fun p => u j < p)
  have peeled (r : ℕ) (hr : r ≤ N) :
      (∑ p ∈ T r, a p) ≤ f r * (∑ p ∈ T r, b p) +
        (∑ j ∈ range r, (f j - f (j+1)) * ∑ p ∈ T (j+1), b p) + ∑ j ∈ range r, C j := by
    induction r with
    | zero =>
      have he : T 0 = ∅ := by
        exact filter_eq_empty_iff.mpr (fun p h => not_lt_of_ge (hp p h))
      simp [he]
    | succ r ih =>
      let Q := (T (r+1)).filter (· ≤ u r)
      have hQ : Q ⊆ P := (filter_subset _ _).trans (filter_subset _ _)
      have he : (T (r+1)).filter (fun p => ¬ p ≤ u r) = T r := by
        ext p
        simp only [T,mem_filter,not_le]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,
          fun h => ⟨⟨h.1,(hu (Nat.le_succ r)).trans_lt h.2⟩,h.2⟩⟩
      have decomp (g : ℕ → ℚ) :
          (∑ p ∈ T (r+1), g p) = (∑ p ∈ Q, g p) + ∑ p ∈ T r, g p := by
        have hh := sum_filter_add_sum_filter_not (T (r+1)) (· ≤ u r) g
        rw [he] at hh
        exact hh.symm
      have h₁ := ih (Nat.le_of_succ_le hr)
      have h₂ := h r (Nat.le_of_succ_le hr) Q hQ (fun p hq =>
        ⟨(mem_filter.mp hq).2,fun _ => (mem_filter.mp (mem_filter.mp hq).1).2⟩)
      rw [sum_range_succ, sum_range_succ C, decomp a, decomp b]
      linarith only [h₁,h₂]
  let Q := P.filter (· ≤ u N)
  have decomp (g : ℕ → ℚ) :
      (∑ p ∈ P, g p) = (∑ p ∈ Q, g p) + ∑ p ∈ T N, g p := by
    simpa only [Q,T,not_le] using (sum_filter_add_sum_filter_not P (· ≤ u N) g).symm
  have h₁ := peeled N le_rfl
  have h₂ := h N le_rfl Q (filter_subset _ _) (fun p hq =>
    ⟨(mem_filter.mp hq).2,fun h => absurd h (lt_irrefl N)⟩)
  rw [decomp a,decomp b,sum_range_succ C]
  dsimp only [T] at h₁ ⊢
  linarith only [h₁,h₂]

end Legendre.LinearSieve
