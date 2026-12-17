import Legendre.Dyadic

/-!
# An exact shell inequality

An error for a whole shell of one-step extensions need be paid only a
harmonic number of times, even though the next mask depends on the order
in which labels are exposed. The order is chosen adaptively, so that each
single step costs at most the mean error on the remaining labels.
-/

open Finset
namespace Legendre.LinearSieve.Factor
open Legendre.Reciprocal

private def harmonicQ (n : ℕ) : ℚ := ∑ d ∈ Icc 1 n, (1:ℚ)/d

private theorem next (n : ℕ) : harmonicQ (n+1) = harmonicQ n + 1/(n+1:ℚ) := by
  have he : Icc 1 (n+1) = insert (n+1) (Icc 1 n) := by
    ext d
    simp only [mem_Icc,mem_insert]
    omega
  rw [harmonicQ,he,sum_insert (by simp),add_comm,Nat.cast_succ]
  rfl

private theorem dyadic {L n : ℕ} (hn : n ≤ 2^L) : harmonicQ n ≤ (L:ℚ)+1 := by
  have hc : (harmonicQ n:ℝ) = harmonic n := by
    unfold harmonicQ harmonic
    rw [show (↑(∑ d ∈ Icc 1 n, (1:ℚ)/d):ℝ) =
      ∑ d ∈ Icc 1 n, (↑((1:ℚ)/d):ℝ) from map_sum (Rat.castHom ℝ) _ _]
    push_cast
    rfl
  have hh : harmonic n ≤ harmonic (2^L) :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hn) (fun _ _ _ => by positivity)
  have he := hc.le.trans (hh.trans (harmonic_dyadic L))
  exact_mod_cast he

private theorem chain (F : Finset ℕ → ℚ) (E : ℚ) {S T : Finset ℕ} (ht : T ⊆ S)
    (h : ∀ U : Finset ℕ, T ⊆ U → U ⊆ S → (∑ p ∈ S \ U, (F (insert p U) - F U)) ≤ E) :
    F S - F T ≤ harmonicQ (S \ T).card * E := by
  generalize he : (S \ T).card = n
  induction n generalizing T with
  | zero =>
    have hts : S ⊆ T := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp he)
    simp [Subset.antisymm hts ht,harmonicQ]
  | succ n ih =>
    have hp : (S \ T).Nonempty := card_pos.mp (by omega)
    have hmean : ∃ p ∈ S \ T, F (insert p T) - F T ≤ 1/(n+1:ℚ)*E := by
      apply Finset.exists_le_of_sum_le hp
      refine (h T (Subset.refl _) ht).trans_eq ?_
      rw [sum_const,he,nsmul_eq_mul,Nat.cast_succ,←mul_assoc,mul_one_div_cancel (by positivity),one_mul]
    obtain ⟨p,hp',h₁⟩ := hmean
    have hu := insert_subset (mem_sdiff.mp hp').1 ht
    have hd : (S \ insert p T).card = n := by
      have hh : S \ insert p T = (S \ T).erase p := by
        ext q
        simp only [mem_sdiff,mem_insert,mem_erase]
        tauto
      rw [hh,card_erase_of_mem hp',he,Nat.add_sub_cancel]
    have h₂ := ih hu (fun U hU => h U ((subset_insert _ _).trans hU)) hd
    rw [next,add_mul]
    linarith only [h₁,h₂]

theorem path (F : Finset ℕ → ℚ) {E : ℚ} (hE : 0 ≤ E) {S T : Finset ℕ} (ht : T ⊆ S)
    {L : ℕ} (hs : ∀ q ∈ S, 0 < q ∧ q ≤ 2^L)
    (h : ∀ U : Finset ℕ, T ⊆ U → U ⊆ S → (∑ p ∈ S \ U, (F (insert p U) - F U)) ≤ E) :
    F S - F T ≤ ((L:ℚ)+1)*E := by
  have hcard : (S \ T).card ≤ 2^L := by
    have hi : S \ T ⊆ Ioc 0 (2^L) := fun q hq => mem_Ioc.mpr (hs _ (mem_sdiff.mp hq).1)
    simpa only [Nat.card_Ioc,Nat.sub_zero] using card_le_card hi
  exact (chain F E ht h).trans (mul_le_mul_of_nonneg_right (dyadic hcard) hE)

end Legendre.LinearSieve.Factor
