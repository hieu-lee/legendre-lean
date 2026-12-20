import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Rat.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-! Finite Euler products for the two g,e moment constants. The certificate
uses scaled integer rounding as in `Legendre.P2.Gram.EulerProduct`. -/

namespace Legendre.P2.Fourier

open Finset
noncomputable section

/-- The nonnegative powers use two (p^{-3/2}) terms. The negative power
uses (p^{-5/2}) and (p^{-2}). -/
def eulerFactor (harmonic : Bool) (p : ℝ) : ℝ :=
  let U := (p/(p-1))^2
  1+(U-1)/p+U*(if harmonic then 1/(p^2*Real.sqrt p)+1/p^2 else 2/(p*Real.sqrt p))

private abbrev precision : ℕ := 1000000

private def scaledRoot (p : ℕ) : ℕ := Nat.sqrt (precision^2*p)

private def rootLower (p : ℕ) : ℚ := (scaledRoot p : ℚ)/precision

private theorem scaledRoot_pos {p : ℕ} (hp : 0 < p) : 0 < scaledRoot p :=
  Nat.sqrt_pos.mpr (Nat.mul_pos (by decide) hp)

private theorem rootLower_pos {p : ℕ} (hp : 0 < p) : 0 < rootLower p := by
  unfold rootLower
  exact div_pos (Nat.cast_pos.mpr (scaledRoot_pos hp)) (by decide)

private theorem rootLower_le (p : ℕ) : (rootLower p : ℝ) ≤ Real.sqrt p := by
  have h : (Nat.sqrt (precision^2*p) : ℝ)^2 ≤ (precision : ℝ)^2*p := by
    exact_mod_cast Nat.sqrt_le' (precision^2*p)
  have hQ : (0 : ℝ) < (precision : ℝ) := by norm_num [precision]
  have hR := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  unfold rootLower scaledRoot
  push_cast
  apply (div_le_iff₀ hQ).2
  have he : (Real.sqrt (p : ℝ)*precision)^2 = (precision : ℝ)^2*p := by
    rw [mul_pow, hR, mul_comm]
  exact (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp (h.trans_eq he.symm)

private def factorUpper (harmonic : Bool) (p : ℕ) : ℚ :=
  let r : ℚ := p
  let U := (r/(r-1))^2
  1+(U-1)/r+U*(if harmonic then 1/(r^2*rootLower p)+1/r^2 else 2/(r*rootLower p))

private theorem eulerFactor_le_rat (harmonic : Bool) {p : ℕ} (hp : p.Prime) :
    eulerFactor harmonic p ≤ (factorUpper harmonic p : ℝ) := by
  have hr : 0 < (rootLower p : ℝ) := by exact_mod_cast rootLower_pos hp.pos
  have hroot := rootLower_le p
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  cases harmonic
  · simp only [factorUpper, eulerFactor, Bool.false_eq_true, ite_false]
    push_cast
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hroot hp'.le)
  · simp only [factorUpper, eulerFactor, ite_true]
    push_cast
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact add_le_add_left
      (one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_left hroot (sq_nonneg _))) _

private def prefixPrimes : Finset ℕ := (range 4097).filter Nat.Prime

private def wheel : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def includeFactor (p : ℕ) : Bool :=
  decide (2 ≤ p) && wheel.all fun q => p == q || p % q != 0

private theorem prime_included {p : ℕ} (hp : p.Prime) : includeFactor p = true := by
  simp only [includeFactor, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun q hq => ?_⟩
  have hq1 : q ≠ 1 := fun he => (by decide : 1 ∉ wheel) (he ▸ hq)
  by_cases hd : p % q = 0
  · have he := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd)).resolve_left hq1
    simp [he]
  · simp [hd]

private def factorDenom (p : ℕ) : ℕ := p*(p-1)^2*scaledRoot p

private def factorNumer (harmonic : Bool) (p : ℕ) : ℕ :=
  factorDenom p + (2*p-1)*scaledRoot p +
    (if harmonic then p*(precision+scaledRoot p) else 2*p^2*precision)

private theorem denom_pos {p : ℕ} (hp : 2 ≤ p) : 0 < factorDenom p :=
  Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos (by omega) _)) (scaledRoot_pos (by omega))

private theorem factorUpper_eq_fraction (harmonic : Bool) {p : ℕ} (hp : 2 ≤ p) :
    factorUpper harmonic p = (factorNumer harmonic p : ℚ)/factorDenom p := by
  have hp' : (1 : ℚ) < p := by exact_mod_cast (show 1 < p by omega)
  have hp₀ : (0 : ℚ) < p := zero_lt_one.trans hp'
  have hr : (0 : ℚ) < scaledRoot p := by exact_mod_cast scaledRoot_pos (show 0 < p by omega)
  have hpr : (0 : ℚ) < precision := by norm_num [precision]
  have hsub : (p : ℚ)-1 ≠ 0 := (sub_pos.mpr hp').ne'
  have h₁ : 1 ≤ p := by omega
  have h₂ : 1 ≤ 2*p := by omega
  cases harmonic
  all_goals
    simp [factorUpper, factorNumer, factorDenom, rootLower, Nat.cast_sub h₁, Nat.cast_sub h₂]
    field_simp [hp₀.ne', hr.ne', hpr.ne', hsub]
    ring

private theorem factorUpper_one_le (harmonic : Bool) {p : ℕ} (hp : 2 ≤ p) :
    1 ≤ factorUpper harmonic p := by
  rw [factorUpper_eq_fraction harmonic hp, one_le_div (by exact_mod_cast denom_pos hp)]
  exact_mod_cast (show factorDenom p ≤ factorNumer harmonic p by
    unfold factorNumer
    omega)

private def nextBound (harmonic : Bool) (p v : ℕ) : ℕ :=
  if includeFactor p then v * factorNumer harmonic p / factorDenom p + 1 else v

private def runBound (harmonic : Bool) (a v : ℕ) : ℕ → ℕ
  | 0 => v
  | k+1 => nextBound harmonic (a+k+1) (runBound harmonic a v k)

private theorem rounding (harmonic : Bool) {p : ℕ} (hp : 2 ≤ p) (v : ℕ) :
    (v : ℚ)*factorUpper harmonic p ≤ (↑(v*factorNumer harmonic p/factorDenom p+1 : ℕ) : ℚ) := by
  rw [factorUpper_eq_fraction harmonic hp, ← mul_div_assoc]
  apply (div_le_iff₀ (by exact_mod_cast denom_pos hp)).2
  exact_mod_cast (Nat.lt_mul_div_succ (v*factorNumer harmonic p) (denom_pos hp)).le.trans_eq
    (Nat.mul_comm _ _)

private theorem next_ge (harmonic : Bool) (p v : ℕ) : (v : ℚ) ≤ nextBound harmonic p v := by
  unfold nextBound
  split_ifs with h
  · have hp : 2 ≤ p := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) (factorUpper_one_le harmonic hp)).trans
      (rounding harmonic hp v)
  · exact le_rfl

private def rationalPrefix (harmonic : Bool) (a : ℕ) : ℚ :=
  ∏ p ∈ Nat.primesLE a, factorUpper harmonic p

private theorem run_sound (harmonic : Bool) {a v : ℕ}
    (hv : (precision : ℚ)*rationalPrefix harmonic a ≤ v) (k : ℕ) :
    (precision : ℚ)*rationalPrefix harmonic (a+k) ≤ runBound harmonic a v k := by
  induction k with
  | zero => simpa only [Nat.add_zero, runBound] using hv
  | succ k ih =>
    let p := a+k+1
    change (precision : ℚ)*rationalPrefix harmonic (a+k+1) ≤
      nextBound harmonic p (runBound harmonic a v k)
    unfold rationalPrefix
    rw [Nat.primesLE_succ]
    split_ifs with hp
    · rw [prod_insert (Nat.notMem_primesLE _)]
      change (precision : ℚ)*(factorUpper harmonic p*rationalPrefix harmonic (a+k)) ≤ _
      rw [mul_comm (factorUpper harmonic p), ← mul_assoc]
      have hpp : p.Prime := hp
      calc
        _ ≤ (runBound harmonic a v k : ℚ)*factorUpper harmonic p :=
          mul_le_mul_of_nonneg_right ih (zero_le_one.trans (factorUpper_one_le harmonic hpp.two_le))
        _ ≤ _ := by
          rw [nextBound, ite_eq_left (prime_included hpp)]
          exact rounding harmonic hpp.two_le (runBound harmonic a v k)
    · exact ih.trans (next_ge harmonic p _)

private theorem block (harmonic : Bool) {a v w k : ℕ}
    (hv : (precision : ℚ)*rationalPrefix harmonic a ≤ v)
    (h : runBound harmonic a v k = w) :
    (precision : ℚ)*rationalPrefix harmonic (a+k) ≤ w :=
  h ▸ run_sound harmonic hv k

private theorem prefix_0 :
    (precision : ℚ)*rationalPrefix false 0 ≤ (1000000 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 0 ≤ (1000000 : ℕ) := by
  norm_num [rationalPrefix, Nat.primesLE_zero, precision]

-- The block bounds are computed with the integer rounding in `nextBound`.
-- Each certificate reduces only its own block of 128 integers.

section

set_option maxRecDepth 4096

private theorem prefix_128 :
    (precision : ℚ)*rationalPrefix false 128 ≤ (28965683 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 128 ≤ (11100691 : ℕ) :=
  ⟨block false (k := 128) (w := 28965683) prefix_0.1 (by decide +kernel),
    block true (k := 128) (w := 11100691) prefix_0.2 (by decide +kernel)⟩

private theorem prefix_256 :
    (precision : ℚ)*rationalPrefix false 256 ≤ (29567747 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 256 ≤ (11125451 : ℕ) :=
  ⟨block false (k := 128) (w := 29567747) prefix_128.1 (by decide +kernel),
    block true (k := 128) (w := 11125451) prefix_128.2 (by decide +kernel)⟩

private theorem prefix_384 :
    (precision : ℚ)*rationalPrefix false 384 ≤ (29818912 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 384 ≤ (11133213 : ℕ) :=
  ⟨block false (k := 128) (w := 29818912) prefix_256.1 (by decide +kernel),
    block true (k := 128) (w := 11133213) prefix_256.2 (by decide +kernel)⟩

private theorem prefix_512 :
    (precision : ℚ)*rationalPrefix false 512 ≤ (29958980 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 512 ≤ (11136827 : ℕ) :=
  ⟨block false (k := 128) (w := 29958980) prefix_384.1 (by decide +kernel),
    block true (k := 128) (w := 11136827) prefix_384.2 (by decide +kernel)⟩

private theorem prefix_640 :
    (precision : ℚ)*rationalPrefix false 640 ≤ (30040330 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 640 ≤ (11138675 : ℕ) :=
  ⟨block false (k := 128) (w := 30040330) prefix_512.1 (by decide +kernel),
    block true (k := 128) (w := 11138675) prefix_512.2 (by decide +kernel)⟩

private theorem prefix_768 :
    (precision : ℚ)*rationalPrefix false 768 ≤ (30108600 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 768 ≤ (11140093 : ℕ) :=
  ⟨block false (k := 128) (w := 30108600) prefix_640.1 (by decide +kernel),
    block true (k := 128) (w := 11140093) prefix_640.2 (by decide +kernel)⟩

private theorem prefix_896 :
    (precision : ℚ)*rationalPrefix false 896 ≤ (30158098 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 896 ≤ (11141035 : ℕ) :=
  ⟨block false (k := 128) (w := 30158098) prefix_768.1 (by decide +kernel),
    block true (k := 128) (w := 11141035) prefix_768.2 (by decide +kernel)⟩

private theorem prefix_1024 :
    (precision : ℚ)*rationalPrefix false 1024 ≤ (30195620 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 1024 ≤ (11141701 : ℕ) :=
  ⟨block false (k := 128) (w := 30195620) prefix_896.1 (by decide +kernel),
    block true (k := 128) (w := 11141701) prefix_896.2 (by decide +kernel)⟩

private theorem prefix_1152 :
    (precision : ℚ)*rationalPrefix false 1152 ≤ (30227185 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 1152 ≤ (11142230 : ℕ) :=
  ⟨block false (k := 128) (w := 30227185) prefix_1024.1 (by decide +kernel),
    block true (k := 128) (w := 11142230) prefix_1024.2 (by decide +kernel)⟩

private theorem prefix_1280 :
    (precision : ℚ)*rationalPrefix false 1280 ≤ (30252236 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 1280 ≤ (11142627 : ℕ) :=
  ⟨block false (k := 128) (w := 30252236) prefix_1152.1 (by decide +kernel),
    block true (k := 128) (w := 11142627) prefix_1152.2 (by decide +kernel)⟩

private theorem prefix_1408 :
    (precision : ℚ)*rationalPrefix false 1408 ≤ (30271576 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 1408 ≤ (11142923 : ℕ) :=
  ⟨block false (k := 128) (w := 30271576) prefix_1280.1 (by decide +kernel),
    block true (k := 128) (w := 11142923) prefix_1280.2 (by decide +kernel)⟩

private theorem prefix_1536 :
    (precision : ℚ)*rationalPrefix false 1536 ≤ (30293761 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 1536 ≤ (11143249 : ℕ) :=
  ⟨block false (k := 128) (w := 30293761) prefix_1408.1 (by decide +kernel),
    block true (k := 128) (w := 11143249) prefix_1408.2 (by decide +kernel)⟩

private theorem prefix_1664 :
    (precision : ℚ)*rationalPrefix false 1664 ≤ (30312292 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 1664 ≤ (11143510 : ℕ) :=
  ⟨block false (k := 128) (w := 30312292) prefix_1536.1 (by decide +kernel),
    block true (k := 128) (w := 11143510) prefix_1536.2 (by decide +kernel)⟩

private theorem prefix_1792 :
    (precision : ℚ)*rationalPrefix false 1792 ≤ (30326973 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 1792 ≤ (11143710 : ℕ) :=
  ⟨block false (k := 128) (w := 30326973) prefix_1664.1 (by decide +kernel),
    block true (k := 128) (w := 11143710) prefix_1664.2 (by decide +kernel)⟩

private theorem prefix_1920 :
    (precision : ℚ)*rationalPrefix false 1920 ≤ (30338575 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 1920 ≤ (11143864 : ℕ) :=
  ⟨block false (k := 128) (w := 30338575) prefix_1792.1 (by decide +kernel),
    block true (k := 128) (w := 11143864) prefix_1792.2 (by decide +kernel)⟩

private theorem prefix_2048 :
    (precision : ℚ)*rationalPrefix false 2048 ≤ (30349793 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 2048 ≤ (11144010 : ℕ) :=
  ⟨block false (k := 128) (w := 30349793) prefix_1920.1 (by decide +kernel),
    block true (k := 128) (w := 11144010) prefix_1920.2 (by decide +kernel)⟩

private theorem prefix_2176 :
    (precision : ℚ)*rationalPrefix false 2176 ≤ (30360711 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 2176 ≤ (11144146 : ℕ) :=
  ⟨block false (k := 128) (w := 30360711) prefix_2048.1 (by decide +kernel),
    block true (k := 128) (w := 11144146) prefix_2048.2 (by decide +kernel)⟩

private theorem prefix_2304 :
    (precision : ℚ)*rationalPrefix false 2304 ≤ (30370044 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 2304 ≤ (11144259 : ℕ) :=
  ⟨block false (k := 128) (w := 30370044) prefix_2176.1 (by decide +kernel),
    block true (k := 128) (w := 11144259) prefix_2176.2 (by decide +kernel)⟩

private theorem prefix_2432 :
    (precision : ℚ)*rationalPrefix false 2432 ≤ (30379749 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 2432 ≤ (11144375 : ℕ) :=
  ⟨block false (k := 128) (w := 30379749) prefix_2304.1 (by decide +kernel),
    block true (k := 128) (w := 11144375) prefix_2304.2 (by decide +kernel)⟩

private theorem prefix_2560 :
    (precision : ℚ)*rationalPrefix false 2560 ≤ (30387206 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 2560 ≤ (11144465 : ℕ) :=
  ⟨block false (k := 128) (w := 30387206) prefix_2432.1 (by decide +kernel),
    block true (k := 128) (w := 11144465) prefix_2432.2 (by decide +kernel)⟩

private theorem prefix_2688 :
    (precision : ℚ)*rationalPrefix false 2688 ≤ (30394078 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 2688 ≤ (11144543 : ℕ) :=
  ⟨block false (k := 128) (w := 30394078) prefix_2560.1 (by decide +kernel),
    block true (k := 128) (w := 11144543) prefix_2560.2 (by decide +kernel)⟩

private theorem prefix_2816 :
    (precision : ℚ)*rationalPrefix false 2816 ≤ (30402281 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 2816 ≤ (11144638 : ℕ) :=
  ⟨block false (k := 128) (w := 30402281) prefix_2688.1 (by decide +kernel),
    block true (k := 128) (w := 11144638) prefix_2688.2 (by decide +kernel)⟩

private theorem prefix_2944 :
    (precision : ℚ)*rationalPrefix false 2944 ≤ (30408317 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 2944 ≤ (11144708 : ℕ) :=
  ⟨block false (k := 128) (w := 30408317) prefix_2816.1 (by decide +kernel),
    block true (k := 128) (w := 11144708) prefix_2816.2 (by decide +kernel)⟩

private theorem prefix_3072 :
    (precision : ℚ)*rationalPrefix false 3072 ≤ (30413961 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 3072 ≤ (11144768 : ℕ) :=
  ⟨block false (k := 128) (w := 30413961) prefix_2944.1 (by decide +kernel),
    block true (k := 128) (w := 11144768) prefix_2944.2 (by decide +kernel)⟩

private theorem prefix_3200 :
    (precision : ℚ)*rationalPrefix false 3200 ≤ (30418550 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 3200 ≤ (11144820 : ℕ) :=
  ⟨block false (k := 128) (w := 30418550) prefix_3072.1 (by decide +kernel),
    block true (k := 128) (w := 11144820) prefix_3072.2 (by decide +kernel)⟩

private theorem prefix_3328 :
    (precision : ℚ)*rationalPrefix false 3328 ≤ (30423871 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 3328 ≤ (11144884 : ℕ) :=
  ⟨block false (k := 128) (w := 30423871) prefix_3200.1 (by decide +kernel),
    block true (k := 128) (w := 11144884) prefix_3200.2 (by decide +kernel)⟩

private theorem prefix_3456 :
    (precision : ℚ)*rationalPrefix false 3456 ≤ (30428294 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 3456 ≤ (11144930 : ℕ) :=
  ⟨block false (k := 128) (w := 30428294) prefix_3328.1 (by decide +kernel),
    block true (k := 128) (w := 11144930) prefix_3328.2 (by decide +kernel)⟩

private theorem prefix_3584 :
    (precision : ℚ)*rationalPrefix false 3584 ≤ (30434235 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 3584 ≤ (11144990 : ℕ) :=
  ⟨block false (k := 128) (w := 30434235) prefix_3456.1 (by decide +kernel),
    block true (k := 128) (w := 11144990) prefix_3456.2 (by decide +kernel)⟩

private theorem prefix_3712 :
    (precision : ℚ)*rationalPrefix false 3712 ≤ (30438731 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 3712 ≤ (11145038 : ℕ) :=
  ⟨block false (k := 128) (w := 30438731) prefix_3584.1 (by decide +kernel),
    block true (k := 128) (w := 11145038) prefix_3584.2 (by decide +kernel)⟩

private theorem prefix_3840 :
    (precision : ℚ)*rationalPrefix false 3840 ≤ (30442472 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 3840 ≤ (11145080 : ℕ) :=
  ⟨block false (k := 128) (w := 30442472) prefix_3712.1 (by decide +kernel),
    block true (k := 128) (w := 11145080) prefix_3712.2 (by decide +kernel)⟩

private theorem prefix_3968 :
    (precision : ℚ)*rationalPrefix false 3968 ≤ (30446797 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 3968 ≤ (11145131 : ℕ) :=
  ⟨block false (k := 128) (w := 30446797) prefix_3840.1 (by decide +kernel),
    block true (k := 128) (w := 11145131) prefix_3840.2 (by decide +kernel)⟩

private theorem prefix_4096 :
    (precision : ℚ)*rationalPrefix false 4096 ≤ (30450423 : ℕ) ∧
    (precision : ℚ)*rationalPrefix true 4096 ≤ (11145176 : ℕ) :=
  ⟨block false (k := 128) (w := 30450423) prefix_3968.1 (by decide +kernel),
    block true (k := 128) (w := 11145176) prefix_3968.2 (by decide +kernel)⟩

end

private theorem prefix_rat_false :
    ∏ p ∈ prefixPrimes, factorUpper false p ≤ (30.6 : ℚ) := by
  change rationalPrefix false 4096 ≤ _
  have h := prefix_4096.1
  norm_num [precision] at h
  linarith only [h]

private theorem prefix_rat_true :
    ∏ p ∈ prefixPrimes, factorUpper true p ≤ (11.18 : ℚ) := by
  change rationalPrefix true 4096 ≤ _
  have h := prefix_4096.2
  norm_num [precision] at h
  linarith only [h]

/-- The prefix at 4096 leaves room for multiplying by the tail factor (15/14). -/
theorem euler_prefix_le (harmonic : Bool) :
    ∏ p ∈ (range 4097).filter Nat.Prime, eulerFactor harmonic p ≤
      if harmonic then 11.18 else 30.6 := by
  let S := prefixPrimes
  have hp (p : ℕ) (h : p ∈ S) : p.Prime := (mem_filter.mp h).2
  change ∏ p ∈ S, eulerFactor harmonic p ≤ _
  calc
    _ ≤ ∏ p ∈ S, (factorUpper harmonic p : ℝ) := by
      apply prod_le_prod₀
      · intro p h
        have hp' : (1 : ℝ) < p := by exact_mod_cast (hp p h).one_lt
        have h₁ : 1 ≤ ((p : ℝ)/(p-1))^2 := by
          have h := (one_le_div (sub_pos.mpr hp')).2 (sub_le_self _ zero_le_one)
          nlinarith [sq_nonneg ((p : ℝ)/(p-1)-1)]
        unfold eulerFactor
        dsimp only
        split <;> positivity [show 0 ≤ ((p : ℝ)/(p-1))^2-1 from sub_nonneg.mpr h₁]
      · intro p h
        exact eulerFactor_le_rat harmonic (hp p h)
    _ ≤ _ := by
      rw [← Rat.cast_prod]
      cases harmonic
      · calc
          _ ≤ ((30.6 : ℚ) : ℝ) := Rat.cast_le.mpr prefix_rat_false
          _ = (30.6 : ℝ) := by norm_num
      · calc
          _ ≤ ((11.18 : ℚ) : ℝ) := Rat.cast_le.mpr prefix_rat_true
          _ = (11.18 : ℝ) := by norm_num

end
end Legendre.P2.Fourier
