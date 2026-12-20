import Legendre.P2.Moment.Envelope
import Legendre.P2.Moment.AbsoluteEulerData

/-! The smaller absolute-moment cap. -/

namespace Legendre.P2.Moment

open Finset Real Selberg ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

noncomputable section

private theorem sigma_two_ratio {k : ℕ} (hk : Squarefree k) :
    (∑ d ∈ k.divisors, (d : ℝ)^2)/(k.totient : ℝ) = Selberg.ampProd 1 k := by
  have hσ := sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 2) hk.ne_zero
  have hσ' : σ 2 k = ∏ p ∈ k.primeFactors, (1+p^2) := by
    rw [hσ]
    apply prod_congr rfl
    intro p hp
    have hm := Nat.mem_primeFactors.mp hp
    have h₁ := le_antisymm (hk.natFactorization_le_one p)
      (hm.1.factorization_pos_of_dvd hk.ne_zero hm.2.1)
    rw [h₁]
    norm_num [sum_range_succ]
  have hnum : (∑ d ∈ k.divisors, (d : ℝ)^2) = ∏ p ∈ k.primeFactors, (1+(p : ℝ)^2) := by
    exact_mod_cast ((sigma_apply (k := 2) (n := k)).symm.trans hσ')
  rw [hnum, Selberg.totient_eq_prod hk, ← prod_div_distrib]
  rfl

private theorem count_first_moment {y : ℝ} (hy : 0 ≤ y) :
    (∑ m ∈ range ⌈y⌉₊ with m.Coprime 1, (m : ℝ)^1) ≤ 2*y^(1+1)/(1+1) + 0*y^1 := by
  have hf : (range ⌈y⌉₊).filter (fun m : ℕ => m.Coprime 1) = range ⌈y⌉₊ := by
    ext m
    simp
  rw [hf]
  simp only [pow_one, zero_mul, add_zero]
  have he : (∑ m ∈ range ⌈y⌉₊, (m : ℝ)) = ∑ m ∈ Ioo 0 ⌈y⌉₊, (m : ℝ) := by
    symm
    apply sum_subset (fun m h => mem_range.mpr (mem_Ioo.mp h).2)
    intro m hm hn
    have hz : m = 0 := by
      by_contra h
      exact hn (mem_Ioo.mpr ⟨Nat.pos_of_ne_zero h, mem_range.mp hm⟩)
    simp [hz]
  have hcard : ((Ioo 0 ⌈y⌉₊).card : ℝ) ≤ y := by
    rw [Nat.card_Ioo, Nat.sub_zero]
    rcases Nat.eq_zero_or_pos ⌈y⌉₊ with h | h
    · simpa [h] using hy
    · rw [Nat.cast_sub h, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hy]
  rw [he, show 2*y^(1+1 : ℕ)/(1+1 : ℝ) = y^2 by ring]
  calc
    _ ≤ ∑ _m ∈ Ioo 0 ⌈y⌉₊, y := sum_le_sum fun m h => (Nat.lt_ceil.mp (mem_Ioo.mp h).2).le
    _ ≤ _ := by rw [sum_const, nsmul_eq_mul, pow_two]; gcongr

private theorem count_first_moment_sharp {y : ℝ} (hy : 0 ≤ y) :
    (∑ m ∈ range ⌈y⌉₊ with m.Coprime 1, (m : ℝ)^1) ≤ 1*y^(1+1)/(1+1) + (1/2)*y^1 := by
  have hf : (range ⌈y⌉₊).filter (fun m : ℕ => m.Coprime 1) = range ⌈y⌉₊ := by
    ext m
    simp
  rw [hf]
  simp only [pow_one, one_mul]
  rcases Nat.eq_zero_or_pos ⌈y⌉₊ with h | h
  · rw [h, sum_range_zero]
    positivity
  · have he : (∑ m ∈ range ⌈y⌉₊, (m : ℝ))*2 =
        (⌈y⌉₊ : ℝ)*((⌈y⌉₊ - 1 : ℕ) : ℝ) := by
      have hcast := congrArg (fun n : ℕ => (n : ℝ)) (Finset.sum_range_id_mul_two ⌈y⌉₊)
      simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using hcast
    have hc : (⌈y⌉₊ : ℝ) < y + 1 := Nat.ceil_lt_add_one hy
    have hc' : ((⌈y⌉₊ - 1 : ℕ) : ℝ) ≤ y := by
      rw [Nat.cast_sub h, Nat.cast_one]
      linarith
    have hprod := mul_le_mul hc.le hc' (Nat.cast_nonneg _) (by linarith : 0 ≤ y+1)
    nlinarith only [he, hprod]

private theorem absoluteEuler {n : ℕ} (hn : n ≠ 0) {U : ℚ}
    (hU : eulerPrefix n 4096 false * (Interval.expPoint 16 (eulerTailArg n 4096)).hi ≤ U)
    (x : ℝ) :
    (∏ p ∈ classPrimes 1 x, (1 + excess 1 p / (p : ℝ) ^ (1/n : ℝ))) ≤ (U : ℝ) :=
  euler_le (classPrimes 1 x)
    (fun _ h => (Nat.mem_primesBelow.mp (mem_filter.mp h).1).2) hn (by decide)
    false (by simp) U hU

private theorem absoluteEuler_one (x : ℝ) :
    (∏ p ∈ classPrimes 1 x, (1 + excess 1 p / p)) ≤ (2.412 : ℝ) := by
  have h := absoluteEuler (n := 1) (by decide) absoluteEulerOneCertified x
  norm_num [rpow_one] at h ⊢
  exact h

private theorem absoluteEuler_half (x : ℝ) :
    (∏ p ∈ classPrimes 1 x, (1 + excess 1 p / (p : ℝ) ^ (1/2 : ℝ))) ≤ (4.25 : ℝ) := by
  have h := absoluteEuler (n := 2) (by decide) absoluteEulerHalfCertified x
  exact_mod_cast h

/-- The smaller absolute-moment cap at radius `T`. -/
def mixedMomentCap (T : ℝ) : ℝ := min (5/2) (1.206 + 2.125 / √T)

/-- Full class mass controls the first absolute moment. -/
theorem classMass_le_mixedMomentCap {T : ℝ} (hT : 0 < T) :
    classMass 1 1 T ≤ T^2 * mixedMomentCap T := by
  have hprimary := (sum_le_prod 1 T (fun p => excess 1 p / p)
    (fun p hp => div_nonneg (excess_nonneg _ hp) (Nat.cast_nonneg p))).trans (absoluteEuler_one T)
  have hcoarse := classMass_le_sums 1 1 (ρ := 2) (E := 0)
    (fun _ h => by simpa only [Nat.cast_one] using count_first_moment h) hT.le
  have hsharp := classMass_le_sums 1 1 (ρ := 1) (E := 1/2)
    (fun _ h => by simpa only [Nat.cast_one] using count_first_moment_sharp h) hT.le
  norm_num only [Nat.reduceAdd, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, pow_one, zero_mul,
    add_zero, one_mul] at hcoarse hsharp
  have h₁ : classMass 1 1 T ≤ T^2 * (5/2) := by
    calc
      _ ≤ (2*T^2/2) * 2.412 :=
        hcoarse.trans (mul_le_mul_of_nonneg_left hprimary (by positivity))
      _ = T^2 * (2.412 : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg T)
  have herror := (excess_sum_le_power 1 hT.le (by norm_num : 0 ≤ (1/2 : ℝ))).trans
    (mul_le_mul_of_nonneg_left (absoluteEuler_half T) (rpow_nonneg hT.le _))
  have h₂ : classMass 1 1 T ≤ T^2 * (1.206 + 2.125 / √T) := by
    have hmainCoef : 0 ≤ T^2/2 := by positivity
    have herrCoef : 0 ≤ (1/2 : ℝ)*T := by positivity
    refine hsharp.trans ((add_le_add
      (mul_le_mul_of_nonneg_left hprimary hmainCoef)
      (mul_le_mul_of_nonneg_left herror herrCoef)).trans_eq ?_)
    rw [← sqrt_eq_rpow]
    have hroot₀ := sqrt_pos.mpr hT
    have hs : T * √T = T^2 / √T := by
      apply (eq_div_iff hroot₀.ne').mpr
      rw [mul_assoc, ← pow_two, sq_sqrt hT.le, pow_two]
    calc
      _ = 1.206 * T^2 + 2.125 * (T * √T) := by ring
      _ = _ := by rw [hs]; ring
  unfold mixedMomentCap
  rw [mul_min_of_nonneg _ _ (sq_nonneg T)]
  exact le_min h₁ h₂

/-- The optimal weight on any downward-closed squarefree support has an exact
absolute-moment expansion in the positive dual-label weights. -/
theorem absoluteMoment_eq (D : Finset ℕ) (h1 : 1 ∈ D)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) (hsq : ∀ k ∈ D, Squarefree k) :
    (∑ d ∈ D, (d : ℝ)*|weight D d|) =
      (∑ k ∈ D, ampProd 1 k) / gram D := by
  let G := gram D
  have hG : 0 < G := gram_pos D h1
  have hweight (d : ℕ) (hd : d ∈ D) :
      (d : ℝ)*|weight D d| * G = ∑ k ∈ D with d ∣ k, (d : ℝ)^2/(k.totient : ℝ) := by
    have hsum : 0 ≤ ∑ k ∈ D with d ∣ k, (1 : ℝ)/(k.totient : ℝ) := by positivity
    have hμ : |(μ d : ℝ)| = 1 := by
      rw [← Int.cast_abs, abs_moebius_eq_one_of_squarefree (hsq d hd), Int.cast_one]
    rw [weight_eq D hsq, abs_mul, abs_div, abs_mul, hμ, one_mul,
      abs_of_nonneg (Nat.cast_nonneg d), abs_of_pos hG, abs_of_nonneg hsum]
    calc
      _ = (d : ℝ)^2 * (∑ k ∈ D with d ∣ k, 1/(k.totient : ℝ)) := by field_simp [hG.ne']
      _ = _ := by rw [mul_sum]; simp only [mul_one_div]
  have hswap : (∑ d ∈ D, ∑ k ∈ D with d ∣ k, (d : ℝ)^2/(k.totient : ℝ)) =
      ∑ k ∈ D, ∑ d ∈ k.divisors, (d : ℝ)^2/(k.totient : ℝ) := by
    apply sum_comm'
    intro d k
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h, hd⟩
      exact ⟨⟨hd, (hsq k h).ne_zero⟩, h⟩
    · rintro ⟨⟨hd, _⟩, h⟩
      exact ⟨hclosed k h d hd, h, hd⟩
  apply (eq_div_iff hG.ne').mpr
  rw [sum_mul]
  calc
    _ = ∑ k ∈ D, ∑ d ∈ k.divisors, (d : ℝ)^2/(k.totient : ℝ) :=
      (sum_congr rfl hweight).trans hswap
    _ = _ := by
      apply sum_congr rfl
      intro k h
      rw [← sum_div]
      exact sigma_two_ratio (hsq k h)

/-- The smaller quotient bound applies to arbitrary divisor-closed squarefree
supports, including supports with any prime excluded. -/
theorem absoluteMoment_le (D : Finset ℕ) (h1 : 1 ∈ D)
    (hclosed : ∀ k ∈ D, ∀ d, d ∣ k → d ∈ D) {T : ℝ} (hT : 0 < T)
    (hD : ∀ k ∈ D, (k : ℝ) < T ∧ Squarefree k) :
    (∑ d ∈ D, (d : ℝ)*|weight D d|) ≤ T^2 * mixedMomentCap T / gram D := by
  rw [absoluteMoment_eq D h1 hclosed (fun k hk => (hD k hk).2)]
  apply div_le_div_of_nonneg_right _ (gram_pos D h1).le
  refine le_trans ?_ (classMass_le_mixedMomentCap hT)
  unfold classMass
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => ampProd_nonneg 1 k)
  intro k hk
  obtain ⟨hlt, hsq⟩ := hD k hk
  refine mem_filter.mpr ⟨mem_support.mpr ⟨hlt, hsq, ?_⟩, by simp⟩
  intro p hp
  refine lt_of_le_of_lt ?_ hlt
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) (Nat.dvd_of_mem_primeFactors hp)

end
end Legendre.P2.Moment
