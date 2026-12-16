import Mathlib.Algebra.Order.Ring.Pow
import Legendre.CleanRatio

/-!
# Repeated-prime losses on a short initial segment of the square window
A cubic lower bound for the product density uses the fact that primes
above three occupy distinct bins under p ↦ ⌊p/3⌋. This gives a relative
squarefree-loss estimate even after shortening the interval.
-/

namespace Legendre.Repeated
open Legendre.Rough Finset

private theorem residue {p : ℕ} (h : Nat.Prime p) (hp : 3 < p) :
    p % 3 ≠ 0 ∧ p % 2 = 1 := by
  constructor
  · intro hm
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three h).mp (Nat.dvd_of_mod_eq_zero hm)
    omega
  · have := h.eq_two_or_odd
    omega

private theorem bin_count {z : ℕ} {S : Finset ℕ}
    (hS : ∀ p ∈ S, Nat.Prime p ∧ 3 < p ∧ p ≤ z) :
    S.card ≤ z / 3 := by
  have hm : S.card ≤ (Ioc 0 (z / 3)).card := by
    refine card_le_card_of_injOn (fun p => p / 3) ?_ ?_
    · intro p hp
      obtain ⟨_,h1,h2⟩ := hS p hp
      change p / 3 ∈ Ioc 0 (z / 3)
      rw [mem_Ioc]
      omega
    · intro p hp q hq h
      obtain ⟨hp0,hp1,_⟩ := hS p hp
      obtain ⟨hq0,hq1,_⟩ := hS q hq
      obtain ⟨h1,h2⟩ := residue hp0 hp1
      obtain ⟨h3,h4⟩ := residue hq0 hq1
      change p / 3 = q / 3 at h
      omega
  simpa only [Nat.card_Ioc, Nat.sub_zero] using hm

private theorem bins {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p ∧ 3 < p) :
    1 ≤ (3*(S.card:ℚ)+1) * density S ^ 3 := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hn : S.Nonempty
    · let p := S.max' hn
      have hp : p ∈ S := max'_mem _ _
      obtain ⟨hpp,hp3⟩ := hS p hp
      have hcard := bin_count (z := p) (S := S)
        (fun q hq => ⟨(hS _ hq).1,(hS _ hq).2, le_max' S q hq⟩)
      have hr := residue hpp hp3
      have h1 : 3*(S.card:ℚ)+1 ≤ p := by
        exact_mod_cast (show 3*S.card+1 ≤ p by omega)
      have ht : ∀ q ∈ S.erase p, Nat.Prime q ∧ 3 < q :=
        fun q hq => hS q (mem_erase.mp hq).2
      have h2 := ih _ (erase_ssubset hp) ht
      have h3 : ((S.erase p).card:ℚ) + 1 = S.card := by
        exact_mod_cast card_erase_add_one hp
      have h4 : 0 < (p:ℚ) := by exact_mod_cast hpp.pos
      have h5 : 1 ≤ (p:ℚ) := by exact_mod_cast hpp.one_lt.le
      have h6 : (3*(S.erase p).card + 1:ℚ) ≤
          (3*(S.card:ℚ)+1) * (1 - 1/(p:ℚ))^3 := by
        have h7 : -2 ≤ -(1/(p:ℚ)) := by
          have hh : (1:ℚ)/p ≤ 1 := (div_le_iff₀ h4).mpr (by simpa using h5)
          linarith
        have h8 := one_add_mul_le_pow h7 3
        rw [← sub_eq_add_neg] at h8
        have h9 := mul_le_mul_of_nonneg_left h8 (by positivity : 0 ≤ 3*(S.card:ℚ)+1)
        push_cast at h9
        have h10 : (3*(S.card:ℚ)+1)*(1/(p:ℚ)) ≤ 1 := by
          rw [← mul_div_assoc, mul_one, div_le_iff₀ h4, one_mul]
          exact h1
        linarith
      have he : density S = (1-1/(p:ℚ))*density (S.erase p) := by
        simpa only [insert_erase hp] using density_insert (notMem_erase p S)
      rw [he,mul_pow,← mul_assoc]
      exact h2.trans (mul_le_mul_of_nonneg_right h6
        (pow_pos (density_pos (fun q hq => (ht q hq).1)) 3).le)
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simp [density]

/-- At every cutoff z ≥ 3 the density is at least (54z)^(-1/3). -/
theorem density_cubic {z : ℕ} (hz : 3 ≤ z) :
    1 ≤ 54*(z:ℚ) * density (through z)^3 := by
  let S := (through z).filter (fun p => ¬p ≤ 3)
  have hS : ∀ p ∈ S, Nat.Prime p ∧ 3 < p ∧ p ≤ z := by
    intro p hp
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    exact ⟨hp,lt_of_not_ge hu,(mem_Ioc.mp h).2⟩
  have h1 := bins (S := S) (fun p hp => ⟨(hS _ hp).1,(hS _ hp).2.1⟩)
  have h2 := bin_count hS
  have h3 : 3*(S.card:ℚ)+1 ≤ 2*z := by
    exact_mod_cast (show 3*S.card+1 ≤ 2*z by omega)
  have h4 : (through z).filter (· ≤ 3) = through 3 := by
    ext p
    simp only [through, mem_filter, mem_Ioc]
    constructor
    · rintro ⟨⟨⟨h,_⟩,hp⟩,hle⟩
      exact ⟨⟨h,hle⟩,hp⟩
    · rintro ⟨⟨h,hle⟩,hp⟩
      exact ⟨⟨⟨h,hle.trans hz⟩,hp⟩,hle⟩
  have he : density ((through z).filter (· ≤ 3)) * density S = density (through z) :=
    prod_filter_mul_prod_filter_not (through z) (· ≤ 3) _
  rw [h4,show density (through 3) = 1/3 by decide +kernel] at he
  rw [← he]
  have h5 := mul_le_mul_of_nonneg_right h3
    (pow_pos (density_pos (S := S) (fun p hp => (hS _ hp).1)) 3).le
  linarith only [h1,h5]

private theorem density_short {k : ℕ} (hk : 128 ≤ k) :
    (40000:ℚ) * 2^(k/2) ≤ 2^k * density (through (2^k)) := by
  have hz : 3 ≤ 2^k := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h := density_cubic hz
  push_cast at h
  have h1 : (40000:ℚ)^3 * 54 ≤ 2^64 := by norm_num
  have h2 : (2:ℚ) ^ (64 + k/2*3) ≤ 2^(k*2) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_add,pow_mul,pow_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right h1
    (by positivity : 0 ≤ ((2:ℚ) ^ (k/2))^3)
  have h4 := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ ((2:ℚ)^k)^2)
  have h5 : ((40000:ℚ) * 2^(k/2))^3 ≤ (2^k * density (through (2^k)))^3 := by
    linarith only [h2,h3,h4]
  have h6 : 0 < density (through (2^k)) := density_pos (fun _ hp => (mem_filter.mp hp).2)
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) h5

/-- Uniform second-layer loss in a translated subinterval of the window. -/
theorem clean_translated {n k x a : ℕ} (hk : 128 ≤ k) (hn : (2^k)^3 ≤ n)
    (ha : n^2 ≤ a) (hx : a+x ≤ n^2+2*n) (hwide : n ≤ x * 2^(k/2)) :
    let A := sift (through (2^k)) a (a+x)
    (A.card : ℚ) ≤ (A.filter Squarefree).card +
      (1/10000 : ℚ) * x * density (through (2^k)) := by
  let z := 2^k
  let A := sift (through z) a (a+x)
  have hs : A ⊆ A.filter Squarefree ∪ (hits n z n).image reconstruct := by
    intro m hm
    obtain ⟨hm1,hm2⟩ := mem_filter.mp hm
    have hf : m ∈ sift (through z) (n^2) (n^2+2*n) :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨ha.trans_lt (mem_Ioc.mp hm1).1, (mem_Ioc.mp hm1).2.trans hx⟩,hm2⟩
    rcases mem_union.mp (lost_covered n z hf) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hm,(mem_filter.mp h).2⟩)
    · exact mem_union_right _ h
  have h1 := joint_bound n z (by unfold z; positivity)
  have h2 := (card_le_card hs).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have h3 : z * A.card ≤ z * (A.filter Squarefree).card + 4*(x * 2^(k/2)) := by
    have h0 : z^3 ≤ n := hn
    nlinarith [Nat.mul_le_mul_left z h2]
  have h4 : (z:ℚ) * A.card ≤ z * (A.filter Squarefree).card + 4*(x * 2^(k/2)) := by
    exact_mod_cast h3
  have hz : (0:ℚ) < z := by unfold z; positivity
  have h5 : (40000:ℚ)*2^(k/2) ≤ z * density (through z) := by
    simpa only [z,Nat.cast_pow,Nat.cast_ofNat] using density_short hk
  apply le_of_mul_le_mul_left _ hz
  change (z:ℚ) * A.card ≤ z * ((A.filter Squarefree).card +
    (1/10000 : ℚ) * x * density (through z))
  linarith only [h4,mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg x)]

/-- The initial-segment specialization. -/
theorem clean_short {n k x : ℕ} (hk : 128 ≤ k) (hn : (2^k)^3 ≤ n)
    (hx : x ≤ 2*n) (hwide : n ≤ x * 2^(k/2)) :
    let A := sift (through (2^k)) (n^2) (n^2+x)
    (A.card : ℚ) ≤ (A.filter Squarefree).card +
      (1/10000 : ℚ) * x * density (through (2^k)) :=
  clean_translated hk hn le_rfl (Nat.add_le_add_left hx _) hwide

end Legendre.Repeated

