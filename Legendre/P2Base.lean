import Legendre.DivisorSieve
import Legendre.Mertens
import Legendre.Repeated

/-!
# Weighted cofactor charges in a square window

Keep the common base sieve through 2^(2501 k) and use its signed
profile at 159/40. The second-layer losses and the aggregate divisor
error are each charged against the same survivor mass. No comparison
of Euler products across different cutoffs is needed.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough Legendre.Repeated

private theorem scale {l : ℕ} (hl : 32 ≤ l) : 300000*l ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l hl ih => rw [pow_succ]; omega

private theorem relative (n : ℕ) {l d : ℕ} (hl : 1000000000 ≤ l) (hd : 300000*l ≤ d) :
    4*(n:ℚ)/d ≤ (2*n*density (through (2^l)))/100000 := by
  have hp : (0:ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  have he := Mertens.euler_lower hl
  have hden : 0 ≤ density (through (2^l)) :=
    (density_pos (fun _ hp => (mem_filter.mp hp).2)).le
  have hd' : 300000*(l:ℚ) ≤ d := by exact_mod_cast hd
  rw [div_le_div_iff₀ hp (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℚ) n),
    mul_le_mul_of_nonneg_left hd' (mul_nonneg (Nat.cast_nonneg (α := ℚ) n) hden),
    Nat.cast_nonneg (α := ℚ) n]

private theorem square_loss {k n : ℕ} (hk : 1000000000 ≤ k) (hn : 2^(10000*k) ≤ n) :
    let S := through (2^(2501*k))
    let A := sift S (n^2) (n^2+2*n)
    (A.card:ℚ) ≤ (A.filter Squarefree).card + 2*n*density S/100000 := by
  intro S A
  let z := 2^(2501*k)
  have hl : 1000000000 ≤ 2501*k := by omega
  have hp : 0 < z := by unfold z; positivity
  have hcube : z^3 ≤ n := by
    unfold z
    rw [← Nat.pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans hn
  have hsize : z*(hits n z n).card ≤ 4*n := by
    have := joint_bound n z hp
    omega
  have hh : ((hits n z n).card:ℚ) ≤ 4*(n:ℚ)/z := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact_mod_cast hsize
  have h : A.card ≤ (A.filter Squarefree).card + (hits n z n).card :=
    (card_le_card (lost_covered n z)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  refine le_trans ?_ (add_le_add_right
    (hh.trans (relative n hl (scale (by omega)))) ((A.filter Squarefree).card:ℚ))
  exact_mod_cast h

private theorem residue_loss {k n : ℕ} (hk : 1000000000 ≤ k) (hn : 2^(10000*k) ≤ n) :
    (n:ℚ)/(Nat.log 2 n:ℚ)^5 ≤ (2*n*density (through (2^(2501*k))))/100000 := by
  let t := Nat.log 2 n
  have ht : 10000*k ≤ t := Nat.le_log_of_pow_le (by decide) hn
  have hm : 300000*(2501*k) ≤ t^5 := by
    have h₁ : 300000*(2501*k) ≤ t*t := by
      have hh := Nat.mul_le_mul_right t (show 100000 ≤ t by omega)
      omega
    rw [← pow_two] at h₁
    exact h₁.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hr := relative n (by omega) hm
  rw [Nat.cast_pow] at hr
  exact le_trans (div_le_div_of_nonneg_right
    (by linarith [Nat.cast_nonneg (α := ℚ) n] : (n:ℚ) ≤ 4*n) (by positivity)) hr

/-- Simultaneous baseline and cofactor estimates. The second assertion
is uniform in the choice of outer labels, nonnegative weights and eligible
precision, with the aggregate divisor remainder stated explicitly. -/
theorem p2_base : ∃ K : ℕ, ∀ k n : ℕ, K ≤ k → 2^(10000*k) ≤ n →
    let S := through (2^(2501*k))
    let A := (sift S (n^2) (n^2+2*n)).filter Squarefree
    let M := (2:ℚ)*n*density S
    (971/1000:ℚ)*M ≤ A.card ∧
    ∀ s v : ℕ, 2 ≤ s → 2501*s + 40 ≤ 40*v →
    ∀ (P : Finset ℕ) (w : ℕ → ℚ), (∀ p ∈ P, 0 < p ∧ 0 ≤ w p) →
    (∑ d ∈ Icc 1 (2^(v*k)), |B n P w d ∅ - X n P w/d|) ≤ n / ((Nat.log 2 n:ℚ)^5) →
    (∑ p ∈ P, w p*(A.filter (p ∣ ·)).card) ≤
      (1+fee false s)*M*(∑ p ∈ P, w p/p) + M/100000 := by
  obtain ⟨H,h⟩ := profile
  obtain ⟨J,g⟩ := aggregate_profile
  refine ⟨1000000000+H+J, ?_⟩
  intro k n hk hn S A M
  have hS : ∀ p ∈ S, p.Prime ∧ p ≤ 2^(2501*k) :=
    fun p h => ⟨(mem_filter.mp h).2,(mem_Ioc.mp (mem_filter.mp h).1).2⟩
  have hl : 40 ≤ 2501*k := by omega
  constructor
  · have he := aligned_square n
    have hwidth : 2^(H + 2501*k*159/40) ≤ 2*(n:ℚ) := by
      have hh := (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show H+2501*k*159/40 ≤ 10000*k by omega)).trans hn
      exact_mod_cast (show 2^(H + 2501*k*159/40) ≤ 2*n by omega)
    have hroot := (h _ hl 159 _ _ _ (by decide) he hwidth S hS).1
    have hfee : (97101/100000:ℚ) ≤ 1 - fee true 159 := by decide +kernel
    have hm : 0 ≤ M := mul_nonneg (by positivity) (density_pos (fun p h => (hS p h).1)).le
    have hlow := (mul_le_mul_of_nonneg_right hfee hm).trans hroot
    have hsq := square_loss (by omega : 1000000000 ≤ k) hn
    dsimp only [A,M,S] at hlow hsq ⊢
    linarith only [hlow,hsq]
  intro s v hs hv P w hw hr
  have hd : 2^(J+2501*k*s/40) ≤ (2:ℕ)^(v*k) := by
    have hprod := Nat.mul_le_mul_right k hv
    rw [add_mul,mul_assoc 40] at hprod
    rw [show 2501*k*s = 2501*s*k by ring]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hu := (g _ _ n _ hl hs hd P w (fun p h => (hw p h).2) S hS).2
  have hbound : (∑ p ∈ P, w p*(A.filter (p ∣ ·)).card) ≤ B n P w 1 S := by
    unfold B
    refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hw p hp).2
    rw [mul_one]
    have hsub : A.filter (p ∣ ·) ⊆ (sift S (n^2) (n^2+2*n)).filter (p ∣ ·) :=
      fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    exact_mod_cast (card_le_card hsub).trans (quotient_card (hw p hp).1)
  refine (hbound.trans hu).trans ?_
  have he : (1+fee false s)*(X n P w*density S) = (1+fee false s)*M*(∑ p ∈ P, w p/p) := by
    unfold X M
    ring
  rw [he]
  exact add_le_add_right (hr.trans (residue_loss (by omega : 1000000000 ≤ k) hn)) _

end Legendre.LinearSieve
