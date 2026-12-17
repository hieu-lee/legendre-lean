import Legendre.PrecisionFee
import Legendre.LogRatio

/-!
# Precision steps indexed by the actual Euler product

The scale assigned to p is the initial scale times the product of
(1 − 1/q) over larger primes q in the mask. Removing the largest prime
therefore rescales every remaining prime by exactly the same ratio.
-/

open Finset
namespace Legendre.LinearSieve
open Rough

def Fits (P : Finset ℕ) (c : ℚ) : Prop :=
  ∀ p ∈ P, (Nat.log 2 p : ℚ) - 12/5 ≤ c * density (P.filter (p < ·))

theorem fits_initial {P : Finset ℕ} {k : ℕ} (hP : primes P)
    (hb : ∀ p ∈ P, p ≤ 2^k) : Fits P ((k:ℚ)-1) := by
  intro p hp
  have hi := (Nat.log_mono_right (b:=2) (hb p hp)).trans_eq (Nat.log_pow (by decide) _)
  refine Level.shell_ratio hi ?_
  intro q hq
  obtain ⟨hq,hpq⟩ := mem_filter.mp hq
  exact ⟨hP q hq,(Nat.pow_log_le_self 2 (hP p hp).ne_zero).trans_lt hpq,hb q hq⟩

theorem Fits.subset {P T : Finset ℕ} {c : ℚ} (h : Fits P c) (hc : 0 ≤ c)
    (hP : primes P) (ht : T ⊆ P) : Fits T c := by
  intro p hp
  exact (h p (ht hp)).trans (mul_le_mul_of_nonneg_left
    (density_subset (fun q hq => hP q (mem_filter.mp hq).1) (filter_subset_filter _ ht)) hc)

theorem Fits.size {P : Finset ℕ} {c : ℚ} (h : Fits P c) (hc : 0 ≤ c)
    (hP : primes P) {p : ℕ} (hp : p ∈ P) : (Nat.log 2 p : ℚ) + 1 ≤ c+17/5 := by
  have hu : density (P.filter (p < ·)) ≤ 1 := by
    simpa only [density,prod_empty] using density_subset
      (S:=∅) (T:=P.filter (p < ·)) (fun q hq => hP q (mem_filter.mp hq).1) (empty_subset _)
  linarith only [h p hp,mul_le_of_le_one_right hc hu]

private theorem crossing {p : ℕ} (hp : 2^16 < p) :
    4096 * Nat.log 2 p ≤ p := by
  have h (i : ℕ) (hi : 16 ≤ i) : 4096*i ≤ 2^i := by
    induction i,hi using Nat.le_induction with
    | base => decide
    | succ i _ ih => rw [pow_succ]; omega
  exact (h _ (Nat.le_log_of_pow_le (by decide) hp.le)).trans
    (Nat.pow_log_le_self 2 (by omega))

private theorem trim {b c : ℚ} (hc : 0 < c) {P : Finset ℕ}
    (hP : primes P) (h : Fits P c) (hl : b - 1/4096 ≤ c) :
    ∃ T ⊆ P, (Fits T b ∨ ∀ p ∈ T, p ≤ 2^16) ∧
      (b - 1/4096) * density T ≤ c * density P := by
  induction P using Finset.strongInductionOn generalizing c with
  | _ P ih =>
    have mono {d : ℚ} (hd : Fits P d) (he : d ≤ b) : Fits P b := by
      intro p hp
      exact (hd p hp).trans (mul_le_mul_of_nonneg_right he
        (density_pos (fun q hq => hP q (mem_filter.mp hq).1)).le)
    by_cases he : Fits P b
    · exact ⟨P,Subset.rfl,Or.inl he,mul_le_mul_of_nonneg_right hl (density_pos hP).le⟩
    by_cases hs : ∀ p ∈ P, p ≤ 2^16
    · exact ⟨P,Subset.rfl,Or.inr hs,mul_le_mul_of_nonneg_right hl (density_pos hP).le⟩
    push Not at hs
    obtain ⟨q,hq,hq'⟩ := hs
    let p := P.max' ⟨q,hq⟩
    let T := P.erase p
    have hp : p ∈ P := max'_mem _ _
    have hp' : 2^16 < p := hq'.trans_le (le_max' _ _ hq)
    have hbc : b < c := lt_of_not_ge (fun hh => he (mono h hh))
    have hbp : b < Nat.log 2 p := by
      by_contra! hh
      refine he (mono (fits_initial (k:=Nat.log 2 p+1) hP ?_) ?_)
      · intro r hr
        exact (le_max' P r hr).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p).le
      · simpa using hh
    have hT : primes T := fun r hr => hP r (mem_erase.mp hr).2
    have hn : p ∉ T := notMem_erase _ _
    have hi : insert p T = P := insert_erase hp
    let a : ℚ := 1 - 1/p
    have hpos : (1:ℚ) < p := by exact_mod_cast (hP p hp).one_lt
    have ha' : 0 < a := sub_pos.mpr ((div_lt_iff₀ (by linarith : (0:ℚ) < p)).mpr
      (by simpa using hpos))
    have ha : b - 1/4096 ≤ c*a := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hbc.le ha'.le)
      have hh : 4096*(Nat.log 2 p:ℚ) ≤ p := by exact_mod_cast crossing hp'
      have hp0 : (0:ℚ) < p := by linarith
      unfold a
      field_simp
      linarith
    have hf : Fits T (c*a) := by
      intro r hr
      have hrp : r < p := lt_of_le_of_ne (le_max' _ _ (mem_erase.mp hr).2) (mem_erase.mp hr).1
      have heq : P.filter (r < ·) = insert p (T.filter (r < ·)) := by
        rw [← hi,filter_insert,if_pos hrp]
      have hh := h r (mem_erase.mp hr).2
      rw [heq,density_insert (fun z => hn (mem_filter.mp z).1),← mul_assoc] at hh
      exact hh
    obtain ⟨U,hu,hfit,hd⟩ := ih T (erase_ssubset hp) (mul_pos hc ha') hT hf ha
    refine ⟨U,hu.trans (erase_subset _ _),hfit,hd.trans_eq ?_⟩
    rw [← hi,density_insert hn,mul_assoc]

/-- Shift the variable scale by 1/2. This funds a crossing loss
of at most 1/4096, even at the finest step m = 1920. -/
theorem Fits.step {P : Finset ℕ} {c : ℚ} (h : Fits P (c+1/2)) (hc : 0 < c) (hP : primes P)
    {s : ℕ} (hs : 2 ≤ s) :
    let m : ℚ := (min s 1920 : ℕ)
    ∃ T ⊆ P, (Fits T (c*m/(m+1)+1/2) ∨ ∀ p ∈ T, p ≤ 2^16) ∧
      (precisionAllowance s - 50) * density T ≤ precisionAllowance s * density P := by
  intro m
  have hm : (2:ℚ) ≤ m := by unfold m; exact_mod_cast (show 2 ≤ min s 1920 by omega)
  have hm' : m ≤ 1920 := by unfold m; exact_mod_cast min_le_right s 1920
  have hm0 : 0 < m := by linarith
  obtain ⟨T,ht,hf,hd⟩ := trim (b:=c*m/(m+1)+1/2) (by linarith : 0 < c+1/2) hP h
    (by field_simp; linarith)
  refine ⟨T,ht,hf,?_⟩
  have hw : (precisionAllowance s-50)*(c+1/2) ≤ precisionAllowance s*(c*m/(m+1)+1/2-1/4096) := by
    rw [show precisionAllowance s = 50*m+49 from rfl]
    field_simp
    nlinarith only [hm,hm',hc,mul_le_mul_of_nonneg_right hm' hm0.le]
  apply le_of_mul_le_mul_right _ (by linarith : (0:ℚ) < c+1/2)
  linarith only [mul_le_mul_of_nonneg_right hw (density_pos (fun p hp => hP p (ht hp))).le,
    mul_le_mul_of_nonneg_left hd (lt_trans (by norm_num) (precisionAllowance_gt hs)).le]

end Legendre.LinearSieve
