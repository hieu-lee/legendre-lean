import Legendre.Repeated

/-!
# Size of the repeated-prime loss relative to the sieve main term

For even z, the squared product density telescopes over the odd numbers
to give 1 ≤ 4(z-1)V(z)². This turns the joint bound for repeated divisors
of numbers in a square interval into a relative loss estimate.
-/

namespace Legendre.Repeated
open Legendre.Rough Finset

private theorem next (z : ℕ) :
    through (z+1) = if Nat.Prime (z+1) then insert (z+1) (through z) else through z := by
  have he : Ioc 0 (z+1) = insert (z+1) (Ioc 0 z) := by
    ext p
    simp only [mem_Ioc, mem_insert]
    omega
  unfold through
  rw [he, filter_insert]

private theorem pos (z : ℕ) : 0 < density (through z) :=
  density_pos (fun _ hp => (mem_filter.mp hp).2)

private theorem pair {t : ℕ} (ht : 1 ≤ t) :
    (2*(t:ℚ)) * density (through (2*t)) ≤
      (2*(t:ℚ)+1) * density (through (2*(t+1))) := by
  have he : ¬Nat.Prime (2*(t+1)) := by
    intro hp
    have := hp.eq_two_or_odd
    omega
  have hu : 2*(t+1) = 2*t+1+1 := by omega
  rw [hu] at he ⊢
  rw [next (2*t+1), if_neg he, next (2*t)]
  split_ifs with h
  · have hn : 2*t+1 ∉ through (2*t) := by simp [through]
    rw [density_insert hn]
    push_cast
    have hp : (0:ℚ) < 2*t+1 := by positivity
    field_simp
    linarith
  · linarith [pos (2*t)]

/-- A lower bound for the squared density at any even cutoff. -/
theorem density_even {t : ℕ} (ht : 1 ≤ t) :
    1 ≤ 4 * (2*(t:ℚ)-1) * density (through (2*t))^2 := by
  induction t,ht using Nat.le_induction with
  | base => decide +kernel
  | succ t ht ih =>
    have h := pair ht
    have hp : (0:ℚ) < 2*t+1 := by positivity
    have hn := mul_nonneg (by positivity : 0 ≤ 2*(t:ℚ)) (pos (2*t)).le
    have h2 := pow_le_pow_left₀ hn h 2
    push_cast
    apply le_of_mul_le_mul_left _ hp
    have h3 := mul_le_mul_of_nonneg_left ih hp.le
    linarith only [h2,h3,sq_nonneg (density (through (2*t)))]

/-- At dyadic cutoffs z≥2³², z V(z) exceeds 20000. -/
theorem density_strong {k : ℕ} (hk : 32 ≤ k) :
    (20000:ℚ) ≤ 2^k * density (through (2^k)) := by
  let z := 2^k
  have hz : 2^32 ≤ z := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have he : 2 ∣ z := dvd_pow_self 2 (by omega : k ≠ 0)
  obtain ⟨t,ht⟩ := he
  have h1 := density_even (by omega : 1 ≤ t)
  have he' : (z:ℚ) = 2*t := by exact_mod_cast ht
  rw [← ht, ← he'] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg z)
  have h3 : 2^32 ≤ (z:ℚ) := by exact_mod_cast hz
  have h4 := mul_nonneg (Nat.cast_nonneg (α := ℚ) z) (sq_nonneg (density (through z)))
  have h5 := mul_nonneg (Nat.cast_nonneg (α := ℚ) z) (pos z).le
  have h6 : (20000:ℚ) ≤ z * density (through z) := by
    nlinarith only [h2,h3,h4,h5]
  simpa only [z, Nat.cast_pow, Nat.cast_ofNat] using h6

/-- A loss of at most one ten-thousandth of the sieve main term to
the squarefree restriction throughout this dyadic range. -/
theorem clean_ratio {n k : ℕ} (hk : 32 ≤ k) (hn : (2^k)^3 ≤ n) :
    ((sift (through (2^k)) (n^2) (n^2+2*n)).card : ℚ) ≤
      (clean n (2^k)).card + (1/10000 : ℚ) * (2*n) * density (through (2^k)) := by
  let z := 2^k
  have h1 := joint_bound n z (by unfold z; positivity)
  have h2 := (card_le_card (lost_covered n z)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have h3 : z * (sift (through z) (n^2) (n^2+2*n)).card ≤ z * (clean n z).card + 4*n := by
    have h0 : z^3 ≤ n := hn
    nlinarith [Nat.mul_le_mul_left z h2]
  have h4 : (z:ℚ) * (sift (through z) (n^2) (n^2+2*n)).card ≤
      z * (clean n z).card + 4*n := by exact_mod_cast h3
  have hz : (0:ℚ) < z := by unfold z; positivity
  have h5 : (20000:ℚ) ≤ z * density (through z) := by
    simpa only [z,Nat.cast_pow,Nat.cast_ofNat] using density_strong hk
  apply le_of_mul_le_mul_left _ hz
  change (z:ℚ) * (sift (through z) (n^2) (n^2+2*n)).card ≤
    z * ((clean n z).card + (1/10000 : ℚ) * (2*n) * density (through z))
  linarith only [h4,mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg n)]

end Legendre.Repeated

