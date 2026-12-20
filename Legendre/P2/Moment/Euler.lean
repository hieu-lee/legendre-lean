import Legendre.P2.Selberg.ClassMass
import Legendre.P2.Interval.Exp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Finite Euler products with a telescoping bound for the remaining factors. -/

namespace Legendre.P2.Moment

open Finset Real Selberg
noncomputable section

def rootScale : ℕ := 2^24

def rootLower (n p : ℕ) : ℚ :=
  (Nat.nthRoot n (p * rootScale^n) : ℚ) / rootScale

private theorem rootLower_pos {n p : ℕ} (hn : n ≠ 0) (hp : 0 < p) : 0 < rootLower n p := by
  have h : Nat.nthRoot n (p * rootScale^n) ≠ 0 := by
    intro he
    have h := Nat.lt_pow_nthRoot_add_one hn (p * rootScale^n)
    simp only [he, zero_add, one_pow] at h
    exact (Nat.not_lt_of_ge (Nat.mul_pos hp (by unfold rootScale; positivity))) h
  unfold rootLower
  exact div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) (by unfold rootScale; positivity)

private theorem rootLower_le {n p : ℕ} (hn : n ≠ 0) :
    (rootLower n p : ℝ) ≤ (p : ℝ) ^ (1 / n : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have h := Nat.pow_nthRoot_le (a := p * rootScale^n) (Or.inl hn)
  have hcast : (Nat.nthRoot n (p * rootScale^n) : ℝ)^n ≤ (p : ℝ) * (rootScale : ℝ)^n := by
    exact_mod_cast h
  have hs : (0 : ℝ) < rootScale := by unfold rootScale; positivity
  have hdiv : ((rootLower n p : ℚ) : ℝ)^n ≤ p := by
    rw [rootLower, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_pow,
      div_le_iff₀ (pow_pos hs _)]
    exact hcast
  have hpow : ((p : ℝ) ^ (1 / n : ℝ)) ^ n = (p : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
      one_div, inv_mul_cancel₀ hnR, Real.rpow_one]
  have hle : ((rootLower n p : ℚ) : ℝ)^n ≤ ((p : ℝ) ^ (1 / n : ℝ)) ^ n := by rwa [hpow]
  exact le_of_pow_le_pow_left₀ hn (Real.rpow_nonneg (Nat.cast_nonneg p) _) hle

def primeFactor (n p : ℕ) : ℚ :=
  1 + ((p : ℚ)+1) / (((p : ℚ)-1)*p) / rootLower n p

private theorem primeFactor_le {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    1 + excess 1 p / (p : ℝ) ^ (1 / n : ℝ) ≤ (primeFactor n p : ℝ) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hr : (0 : ℝ) < (rootLower n p : ℝ) := by exact_mod_cast rootLower_pos hn hp.pos
  unfold primeFactor
  push_cast
  rw [excess_eq 1 hp, pow_one, add_comm 1 (p : ℝ)]
  gcongr
  exact rootLower_le hn

private theorem excess_rpow_le_difference {p a : ℝ} (hp : 1 < p) (ha : 0 < a) (ha1 : a ≤ 1) :
    1 / p / p^a ≤ ((p-1)^(-a) - p^(-a)) / a := by
  have hp0 : 0 < p := by linarith
  have hrecip : 1 / p ≤ 1 := (div_le_one hp0).mpr hp.le
  have hBern := rpow_one_add_le_one_add_mul_self
    (s := -(1/p)) (p := a) (by linarith) ha.le ha1
  have hrat : 1 + -(1/p) = (p-1)/p := by field_simp; ring
  rw [hrat, Real.div_rpow (by linarith : 0 ≤ p - 1) hp0.le] at hBern
  have hpw : 0 < p^a := Real.rpow_pos_of_pos hp0 _
  have hmw : 0 < (p-1)^a := Real.rpow_pos_of_pos (by linarith) _
  have hlo : a/p ≤ 1 - (p-1)^a/p^a := by
    rw [mul_neg, mul_one_div] at hBern
    linarith
  rw [Real.rpow_neg (by linarith : 0 ≤ p-1), Real.rpow_neg hp0.le, le_div_iff₀ ha]
  calc
    _ = (a/p) / p^a := by ring
    _ ≤ (a/p) / (p-1)^a := div_le_div_of_nonneg_left (by positivity) hmw
      (Real.rpow_le_rpow (by linarith) (by linarith) ha.le)
    _ ≤ (1-(p-1)^a/p^a)/(p-1)^a := div_le_div_of_nonneg_right hlo hmw.le
    _ = _ := by field_simp

private theorem tail_diff_sum_le (c M : ℕ) (a : ℝ) :
    (∑ p ∈ Ioc c M, (((p : ℝ)-1)^(-a) - (p : ℝ)^(-a))) ≤ (c : ℝ)^(-a) := by
  have key : ∀ k, (∑ p ∈ Ioc c (c+k), (((p : ℝ)-1)^(-a) - (p : ℝ)^(-a))) =
      (c : ℝ)^(-a) - ((c+k : ℕ) : ℝ)^(-a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, sum_Ioc_succ_top (by omega), ih]
      have he : (((c+k+1 : ℕ) : ℝ)-1) = (c+k : ℕ) := by push_cast; ring
      rw [he]
      ring
  rcases le_or_gt M c with h | h
  · rw [Ioc_eq_empty_of_le h, sum_empty]
    positivity
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [key]
    exact sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private theorem excess_eq_of_one_lt {p : ℕ} (hp : (1 : ℝ) < p) :
    excess 1 p = (((p : ℝ)+1)/((p : ℝ)-1)) * (1/(p : ℝ)) := by
  unfold excess amp
  norm_num
  have : (0 : ℝ) < p := by linarith
  field_simp
  ring

private theorem tail_sum_le {s : Finset ℕ} {c : ℕ} (hc : 1 ≤ c) {n : ℕ} (hn : n ≠ 0) :
    (∑ p ∈ s with c < p, excess 1 p / (p : ℝ) ^ (1 / n : ℝ)) ≤
      ((1 : ℝ) + 2/c) * n / (c : ℝ) ^ (1 / n : ℝ) := by
  let a := 1 / (n : ℝ)
  have hnR : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ha : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    exact (div_le_one hnR).mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
  let M := s.sup id
  let L : ℝ := 1 + 2 / c
  have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hL : 0 ≤ L := by unfold L; positivity
  have hbig (p : ℕ) (hp : c < p) : (1 : ℝ) < p := by exact_mod_cast hc.trans_lt hp
  have hsub : s.filter (c < ·) ⊆ Ioc c M := by
    intro p hp
    exact mem_Ioc.mpr ⟨(mem_filter.mp hp).2, le_sup (f := id) (mem_filter.mp hp).1⟩
  calc
    _ ≤ ∑ p ∈ Ioc c M, excess 1 p / (p : ℝ)^a := by
      refine sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
      have hp' := hbig p (mem_Ioc.mp hp).1
      rw [excess_eq_of_one_lt hp']
      positivity
    _ ≤ ∑ p ∈ Ioc c M, (L/a) * (((p : ℝ)-1)^(-a)-(p : ℝ)^(-a)) := by
      refine sum_le_sum fun p hp => ?_
      have hp' := hbig p (mem_Ioc.mp hp).1
      have hpp : (0 : ℝ) < p := by linarith
      have hpc : (c : ℝ) ≤ (p : ℝ) - 1 := by
        have h : (c : ℝ) + 1 ≤ p := by exact_mod_cast Nat.succ_le_of_lt (mem_Ioc.mp hp).1
        linarith
      have hratio : ((p : ℝ)+1)/((p : ℝ)-1) ≤ L := by
        unfold L
        rw [show ((p : ℝ)+1)/((p : ℝ)-1) = 1+2/((p : ℝ)-1) by field_simp; ring]
        gcongr
      rw [excess_eq_of_one_lt hp']
      calc
        _ ≤ L * (1 / (p : ℝ) / (p : ℝ)^a) := by rw [mul_div_assoc]; gcongr
        _ ≤ L * ((((p : ℝ)-1)^(-a)-(p : ℝ)^(-a))/a) :=
          mul_le_mul_of_nonneg_left (excess_rpow_le_difference hp' ha ha1) hL
        _ = _ := by ring
    _ ≤ (L/a) * (c : ℝ)^(-a) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (tail_diff_sum_le c M a) (div_nonneg hL ha.le)
    _ = _ := by
      rw [Real.rpow_neg (Nat.cast_nonneg c)]
      unfold a L
      field_simp

/-- The finite part of the Euler estimate, rounded by rational lower roots. -/
def eulerPrefix (n c : ℕ) (oddWheel : Bool) : ℚ :=
  ∏ p ∈ (range (c+1)).filter (fun p => p.Prime ∧ (oddWheel = true → ¬ p ∣ 210)),
    primeFactor n p

/-- Rational upper bound on the exponent of the Euler tail. -/
def eulerTailArg (n c : ℕ) : ℚ := (1 + 2/(c : ℚ)) * n / rootLower n c

/-- A rational upper bound on the full finite Euler product for any included prime support. -/
theorem euler_le (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime)
    {n c : ℕ} (hn : n ≠ 0) (hc : 1 ≤ c) (oddWheel : Bool)
    (hodd : oddWheel = true → ∀ p ∈ s, ¬ p ∣ 210)
    (U : ℚ) (hU : eulerPrefix n c oddWheel * (Interval.expPoint 16 (eulerTailArg n c)).hi ≤ U) :
    (∏ p ∈ s, (1 + excess 1 p / (p : ℝ) ^ (1 / n : ℝ))) ≤ (U : ℝ) := by
  let S := s.filter (· ≤ c)
  let T := s.filter (c < ·)
  let f (p : ℕ) : ℝ := excess 1 p / (p : ℝ)^ (1 / n : ℝ)
  have hf (p : ℕ) (hp : p.Prime) : 0 ≤ f p :=
    div_nonneg (excess_nonneg _ hp) (rpow_nonneg (Nat.cast_nonneg _) _)
  have hS : (∏ p ∈ S, (1 + f p)) ≤ (eulerPrefix n c oddWheel : ℝ) := by
    have hsub : S ⊆ (range (c+1)).filter (fun p => p.Prime ∧ (oddWheel = true → ¬ p ∣ 210)) := by
      intro p hp
      obtain ⟨hps, hpc⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpc), hs p hps,
        fun h => hodd h p hps⟩
    refine (prod_le_prod_of_subset_of_one_le₀ hsub (fun p hp => ?_) (fun p hp _ => ?_)).trans ?_
    · linarith [hf p (hs p (mem_filter.mp hp).1)]
    · linarith [hf p (mem_filter.mp hp).2.1]
    · unfold eulerPrefix
      rw [Rat.cast_prod]
      exact prod_le_prod₀ (fun p hp => by linarith [hf p (mem_filter.mp hp).2.1])
        (fun p hp => primeFactor_le hn (mem_filter.mp hp).2.1)
  have htarg : ((1 : ℝ) + 2/c) * n / (c : ℝ) ^ (1 / n : ℝ) ≤ (eulerTailArg n c : ℝ) := by
    have hr : (0 : ℝ) < (rootLower n c : ℝ) := by
      exact_mod_cast rootLower_pos hn (Nat.one_le_iff_ne_zero.mp hc |> Nat.pos_of_ne_zero)
    unfold eulerTailArg
    push_cast
    gcongr
    exact rootLower_le hn
  have hT : (∏ p ∈ T, (1 + f p)) ≤ (Interval.expPoint 16 (eulerTailArg n c)).hi := by
    calc
      _ ≤ exp (∑ p ∈ T, f p) := by
        rw [exp_sum]
        exact prod_le_prod₀ (fun p hp => by linarith [hf p (hs p (mem_filter.mp hp).1)])
          (fun p _ => by simpa [add_comm] using add_one_le_exp (f p))
      _ ≤ exp (eulerTailArg n c : ℝ) := exp_le_exp.mpr ((tail_sum_le hc hn).trans htarg)
      _ ≤ _ := (Interval.expPoint_sound 16 (eulerTailArg n c)).2
  have hT₀ : 0 ≤ ∏ p ∈ T, (1+f p) :=
    prod_nonneg fun p hp => add_nonneg zero_le_one (hf p (hs p (mem_filter.mp hp).1))
  have hS₀ : (0 : ℝ) ≤ (eulerPrefix n c oddWheel : ℝ) :=
    (prod_nonneg fun p hp => add_nonneg zero_le_one (hf p (hs p (mem_filter.mp hp).1))).trans hS
  change (∏ p ∈ s, (1+f p)) ≤ (U : ℝ)
  rw [← prod_filter_mul_prod_filter_not s (fun p => p ≤ c) (fun p => 1+f p)]
  simp only [not_le]
  change (∏ p ∈ S, (1+f p)) * (∏ p ∈ T, (1+f p)) ≤ (U : ℝ)
  refine (mul_le_mul hS hT hT₀ hS₀).trans ?_
  exact_mod_cast hU

end
end Legendre.P2.Moment
