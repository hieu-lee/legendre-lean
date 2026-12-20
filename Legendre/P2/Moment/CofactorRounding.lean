import Legendre.P2.Moment.CofactorLower
import Mathlib.Data.Rat.Floor

/-! Rounding directions for finite cofactor prefixes and the disjoint residual tail. -/

namespace Legendre.P2.Moment

open Finset Real Selberg

/-- Squarefree, 210-coprime cofactor labels through an inclusive integer edge. -/
def cofactorPrefix (N : ℕ) : Finset ℕ :=
  (range (N+1)).filter fun k => Squarefree k ∧ k.Coprime 210

/-- Exact rational weight of a squarefree label. -/
def rationalMass (k : ℕ) : ℚ :=
  (∏ p ∈ k.primeFactors, (1 + (p : ℚ)^2)) / k.totient

private theorem rationalMass_cast {k : ℕ} (hk : Squarefree k) :
    (rationalMass k : ℝ) = ampProd 1 k := by
  rw [← numerator_div_totient hk]
  unfold rationalMass numerator
  push_cast
  rfl

/-- Round the mass downward at scale `Q`. -/
def floorMass (Q : ℕ) (D : Finset ℕ) : ℕ :=
  ∑ i ∈ D, ⌊(Q : ℚ) * rationalMass i⌋₊

/-- Round the mass upward at scale `Q`. -/
def ceilMass (Q : ℕ) (D : Finset ℕ) : ℕ :=
  ∑ i ∈ D, ⌈(Q : ℚ) * rationalMass i⌉₊

/-- Round the short-cofactor inverse moment downward at scale `Q`. -/
def floorInverseMass (Q : ℕ) (D : Finset ℕ) : ℕ :=
  ∑ i ∈ D, ⌊(Q : ℚ) * rationalMass i / (i : ℚ)^2⌋₊

theorem floorMass_le (Q : ℕ) (D : Finset ℕ) (hD : ∀ i ∈ D, Squarefree i) :
    (floorMass Q D : ℝ) ≤ (Q : ℝ) * ∑ i ∈ D, ampProd 1 i := by
  unfold floorMass
  rw [Nat.cast_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h₀ : (0 : ℚ) ≤ (Q : ℚ) * rationalMass i := by
    have h : (0 : ℝ) ≤ (rationalMass i : ℝ) := by
      rw [rationalMass_cast (hD i hi)]
      exact ampProd_nonneg _ _
    have h' : (0 : ℚ) ≤ rationalMass i := by exact_mod_cast h
    positivity
  have h := (Rat.cast_le (K := ℝ)).mpr (Nat.floor_le h₀)
  push_cast at h
  rwa [rationalMass_cast (hD i hi)] at h

theorem ceilMass_ge (Q : ℕ) (D : Finset ℕ) (hD : ∀ i ∈ D, Squarefree i) :
    (Q : ℝ) * ∑ i ∈ D, ampProd 1 i ≤ (ceilMass Q D : ℝ) := by
  unfold ceilMass
  rw [Nat.cast_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil ((Q : ℚ)*rationalMass i))
  push_cast at h
  rwa [rationalMass_cast (hD i hi)] at h

theorem floorInverseMass_le (Q : ℕ) (D : Finset ℕ) (hD : ∀ i ∈ D, Squarefree i) :
    (floorInverseMass Q D : ℝ) ≤ (Q : ℝ) * ∑ i ∈ D, ampProd 1 i / (i : ℝ)^2 := by
  unfold floorInverseMass
  rw [Nat.cast_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h₀ : (0 : ℚ) ≤ (Q : ℚ)*rationalMass i/(i : ℚ)^2 := by
    have h : (0 : ℝ) ≤ (rationalMass i : ℝ) := by
      rw [rationalMass_cast (hD i hi)]
      exact ampProd_nonneg _ _
    have h' : (0 : ℚ) ≤ rationalMass i := by exact_mod_cast h
    positivity
  have h := (Rat.cast_le (K := ℝ)).mpr (Nat.floor_le h₀)
  push_cast at h
  rw [rationalMass_cast (hD i hi)] at h
  simpa only [mul_div_assoc'] using h

private theorem prefix_squarefree (N : ℕ) (i : ℕ) (hi : i ∈ cofactorPrefix N) :
    Squarefree i := (mem_filter.mp hi).2.1

/-- A finite lower quote on the strict real interval `n < Y ≤ n+1`. -/
theorem lowerCofactorPrefix (Q n : ℕ) (hQ : 0 < Q) {Y : ℝ}
    (hn : (n : ℝ) < Y) (hY : Y ≤ (n : ℝ)+1) :
    (floorMass Q (cofactorPrefix n) : ℝ) / (Q : ℝ) / ((n : ℝ)+1)^2 ≤
      classMass 1 210 Y / Y^2 := by
  have hY₀ : 0 < Y := (Nat.cast_nonneg n).trans_lt hn
  have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hsub : cofactorPrefix n ⊆ fullCofactors Y := by
    intro i hi
    obtain ⟨hiN,hsq,hcop⟩ := mem_filter.mp hi
    have hle : (i : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hiN)
    exact mem_fullCofactors_iff.mpr ⟨hle.trans_lt hn, hsq, hcop⟩
  have h : (floorMass Q (cofactorPrefix n) : ℝ) / Q ≤ classMass 1 210 Y := by
    apply (div_le_iff₀ hQ₀).mpr
    have hsum : (∑ i ∈ cofactorPrefix n, ampProd 1 i) ≤ classMass 1 210 Y :=
      sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ampProd_nonneg 1 k
    rw [mul_comm]
    exact (floorMass_le Q (cofactorPrefix n) (prefix_squarefree n)).trans
      (mul_le_mul_of_nonneg_left hsum hQ₀.le)
  have h₁ : 0 ≤ (floorMass Q (cofactorPrefix n) : ℝ) / (Q : ℝ) := by positivity
  calc
    _ ≤ (floorMass Q (cofactorPrefix n) : ℝ) / (Q : ℝ) / Y^2 :=
      div_le_div_of_nonneg_left h₁ (sq_pos_of_pos hY₀) (pow_le_pow_left₀ hY₀.le hY _)
    _ ≤ _ := div_le_div_of_nonneg_right h (sq_nonneg _)

/-- Uniform analytic lower quote from the first tail threshold onward. -/
theorem classMass_lower_tail_at_cutoff {Y : ℝ} (hY : 65536 ≤ Y) :
    (3/7)*(8/35) - (106/35)*(257/65536) ≤ classMass 1 210 Y / Y^2 := by
  have hY₀ : 0 < Y := by linarith
  have hsqrt : 256 ≤ √Y := by
    refine Real.le_sqrt_of_sq_le ?_
    norm_num
    exact hY
  have hrecip : 1/Y + 1/√Y ≤ (257/65536 : ℝ) := by
    have h₁ := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 65536) hY
    have h₂ := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) < 256) hsqrt
    linarith
  exact (sub_le_sub_left (mul_le_mul_of_nonneg_left hrecip
    (by norm_num : (0 : ℝ) ≤ 106/35)) _).trans (classMass_lower_tail hY₀)

/-- From the analytic lower quote, deduct the entire upper prefix before
charging cofactors strictly greater than `N`. -/
theorem lowerLongCofactorPrefix (Q N : ℕ) (hQ : 0 < Q) {Y : ℝ} (hY : 65536 ≤ Y) :
    (3/7)*(8/35) - (106/35)*(257/65536) -
      ((ceilMass Q (cofactorPrefix N) : ℝ) / Q) / Y^2 ≤
        (∑ k ∈ fullCofactors Y with N < k, ampProd 1 k) / Y^2 := by
  have hY₀ : 0 < Y := by linarith
  have hQ₀ : (0 : ℝ) < Q := by exact_mod_cast hQ
  have htail := classMass_lower_tail_at_cutoff hY
  have hsub : (fullCofactors Y).filter (· ≤ N) ⊆ cofactorPrefix N := by
    intro k hk
    obtain ⟨hpre, hN⟩ := mem_filter.mp hk
    obtain ⟨_, hsq, hcop⟩ := mem_fullCofactors_iff.mp hpre
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hN), hsq, hcop⟩
  have hshort : (∑ k ∈ fullCofactors Y with k ≤ N, ampProd 1 k) ≤ (ceilMass Q (cofactorPrefix N) : ℝ)/Q := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => ampProd_nonneg 1 p)).trans ?_
    apply (le_div_iff₀ hQ₀).mpr
    rw [mul_comm]
    exact ceilMass_ge Q (cofactorPrefix N) (prefix_squarefree N)
  have hsplit := sum_filter_add_sum_filter_not (fullCofactors Y) (· ≤ N) (ampProd 1)
  simp only [not_le] at hsplit
  change _ = classMass 1 210 Y at hsplit
  rw [← hsplit, add_div] at htail
  have herr := div_le_div_of_nonneg_right hshort (sq_nonneg Y)
  linarith

end Legendre.P2.Moment
