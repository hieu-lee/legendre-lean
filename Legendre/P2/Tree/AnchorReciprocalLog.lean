import Legendre.P2.Tree.AnchorGrid
import Legendre.P2.Tree.AnchorReciprocalData

namespace Legendre.P2.Tree.Anchor
open Finset Real

private theorem ceil_le (a b : ℕ) (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (bandCeilDiv a b : ℝ) := round_up a b hb

private theorem log_term_le (A B j : ℕ) (hB : 0 < B) (hj : 0 < j) :
    ((A : ℝ) / (B : ℝ))^j / (j : ℝ) ≤
      (bandCeilDiv (10^9*A^j) (j*B^j) : ℝ) / 10^9 := by
  have h := ceil_le (10^9*A^j) (j*B^j) (Nat.mul_pos hj (Nat.pow_pos hB))
  apply (le_div_iff₀ (by norm_num)).mpr
  refine le_trans (le_of_eq ?_) h
  push_cast
  rw [div_pow, div_div]
  ring

private theorem log_tail_le {A B : ℕ} (hAB : A < B) :
    2 * ((A : ℝ) / (B : ℝ))^13 / (1 - ((A : ℝ) / (B : ℝ))^2) ≤
      (bandCeilDiv (2*10^9*A^13) (B^11*(B^2-A^2)) : ℝ) / 10^9 := by
  have hB : 0 < B := Nat.zero_lt_of_lt hAB
  have hsq : A^2 < B^2 := Nat.pow_lt_pow_left hAB (by decide)
  have h := ceil_le (2*10^9*A^13) (B^11*(B^2-A^2))
    (Nat.mul_pos (Nat.pow_pos hB) (Nat.sub_pos_of_lt hsq))
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hAR : (A : ℝ) < B := by exact_mod_cast hAB
  have hd : 0 < (B : ℝ)^2 - (A : ℝ)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hAR) (show (0 : ℝ) < B + A by positivity)]
  refine (le_div_iff₀ (by norm_num)).mpr (?_ : _)
  refine le_trans (le_of_eq ?_) h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_sub hsq.le, Nat.cast_pow, Nat.cast_pow]
  have hunit : 0 < 1 - ((A : ℝ) / (B : ℝ))^2 := by
    have ha : (0 : ℝ) ≤ (A : ℝ) / (B : ℝ) := by positivity
    have hb : (A : ℝ) / (B : ℝ) < 1 := (div_lt_one hBR).mpr (by exact_mod_cast hAB)
    exact sub_pos.mpr (by nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 1 + (A : ℝ) / B by linarith)])
  field_simp [hBR.ne', hd.ne', hunit.ne']
  push_cast
  ring

private theorem le_log_term (A B j : ℕ) (hB : 0 < B) (hj : 0 < j) :
    ((10^9*A^j / (j*B^j) : ℕ) : ℝ) / 10^9 ≤
      ((A : ℝ) / (B : ℝ))^j / (j : ℝ) := by
  have h := round_down (10^9*A^j) (j*B^j) (Nat.mul_pos hj (Nat.pow_pos hB))
  apply (div_le_iff₀ (by norm_num)).mpr
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [div_pow, div_div]
  ring

/-- The two fixed-point bounds for a reduced logarithm argument. -/
theorem reciprocalLogBounds_spec {k N D : ℕ} (hD : 0 < D) (hND : D ≤ N) :
    ((reciprocalLogBounds k N D).1 : ℝ) / reciprocalLogScale ≤
        log ((2:ℝ)^k * ((N : ℝ) / D)) ∧
      log ((2:ℝ)^k * ((N : ℝ) / D)) ≤
        ((reciprocalLogBounds k N D).2 : ℝ) / reciprocalLogScale := by
  unfold reciprocalLogBounds reciprocalLogScale
  dsimp only
  set A := N - D with hA
  set B := N + D with hBdef
  let z : ℝ := (A : ℝ) / (B : ℝ)
  have hAB : A < B := by omega
  have hB := Nat.zero_lt_of_lt hAB
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hNR : (0 : ℝ) < N := by exact_mod_cast hD.trans_le hND
  have hz₀ : 0 ≤ z := by unfold z; positivity
  have hz₁ : z < 1 := (div_lt_one hBR).mpr (by exact_mod_cast hAB)
  have hz : (1 + z) / (1 - z) = (N : ℝ) / D := by
    unfold z
    rw [hA, hBdef, Nat.cast_sub hND]
    push_cast
    field_simp [hDR.ne', hBR.ne', (sub_pos.mpr hz₁).ne']
    ring
  have hy := div_pos hNR hDR
  rw [log_mul (by positivity : (2:ℝ)^k ≠ 0) hy.ne', log_pow]
  have hlow := sum_range_le_log_div hz₀ hz₁ 6
  have hupp := log_div_le_sum_range_add hz₀ hz₁ 6
  rw [hz] at hlow hupp
  norm_num [Finset.sum_range_succ] at hlow hupp
  have hl₂ : (k : ℝ) * (693147180 / 10^9) ≤ (k : ℝ) * log 2 :=
    mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9]) (Nat.cast_nonneg _)
  have hu₂ : (k : ℝ) * log 2 ≤ (k : ℝ) * (693147181 / 10^9) :=
    mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9]) (Nat.cast_nonneg _)
  have hlo (j : ℕ) (hj : 0 < j) :
      ((10^9*A^j / (j*B^j) : ℕ) : ℝ) / 10^9 ≤ z^j / (j : ℝ) :=
    le_log_term A B j hB hj
  have hhi (j : ℕ) (hj : 0 < j) : z^j / (j : ℝ) ≤
      (bandCeilDiv (10^9*A^j) (j*B^j) : ℝ) / 10^9 := log_term_le A B j hB hj
  have ht : 2*z^13 / (1-z^2) ≤
      (bandCeilDiv (2*10^9*A^13) (B^11*(B^2-A^2)) : ℝ) / 10^9 := log_tail_le hAB
  have hl₁ := hlo 1 (by decide)
  have hl₃ := hlo 3 (by decide)
  have hl₅ := hlo 5 (by decide)
  have hl₇ := hlo 7 (by decide)
  have hl₉ := hlo 9 (by decide)
  have hl₁₁ := hlo 11 (by decide)
  have hu₁ := hhi 1 (by decide)
  have hu₃ := hhi 3 (by decide)
  have hu₅ := hhi 5 (by decide)
  have hu₇ := hhi 7 (by decide)
  have hu₉ := hhi 9 (by decide)
  have hu₁₁ := hhi 11 (by decide)
  constructor
  · push_cast
    norm_num [pow_one, one_mul] at hl₁ hl₃ hl₅ hl₇ hl₉ hl₁₁ hl₂ ⊢
    ring_nf at hlow hl₂ hl₁ hl₃ hl₅ hl₇ hl₉ hl₁₁ ⊢
    linarith only [hlow, hl₂, hl₁, hl₃, hl₅, hl₇, hl₉, hl₁₁]
  · push_cast
    norm_num [pow_one, one_mul] at hu₁ hu₃ hu₅ hu₇ hu₉ hu₁₁ hu₂ ht ⊢
    ring_nf at hupp hu₂ hu₁ hu₃ hu₅ hu₇ hu₉ hu₁₁ ht ⊢
    linarith only [hupp, hu₂, hu₁, hu₃, hu₅, hu₇, hu₉, hu₁₁, ht]

/-- Fixed-point logarithm bounds at a natural endpoint. -/
theorem reciprocalLog_endpoint {k a : ℕ} (ha : 2^k ≤ a) :
    ((reciprocalLogBounds k a (2^k)).1 : ℝ) / reciprocalLogScale ≤ log (a : ℝ) ∧
      log (a : ℝ) ≤ ((reciprocalLogBounds k a (2^k)).2 : ℝ) / reciprocalLogScale := by
  have h := reciprocalLogBounds_spec (k := k) (by positivity : 0 < (2 : ℕ)^k) ha
  rw [show (2:ℝ)^k * ((a : ℝ) / ((2^k : ℕ) : ℝ)) = a by push_cast; field_simp] at h
  exact h

end Legendre.P2.Tree.Anchor
