-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G13/EulerProduct.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Gram.EulerDefs
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-! Finite absolute Euler moment in S1 SINGLETON (1). A wheel through 19
majorizes the prime support. Every cube root and every multiplication of
the running product is rounded upwards using integer arithmetic. -/
namespace Legendre.P2.Gram.Euler

private def wheel : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19]
private def includeFactor (p : ℕ) : Bool :=
  decide (2 ≤ p) && wheel.all fun q => p == q || p % q != 0
private def upperRoot (p : ℕ) : ℕ := Nat.nthRoot 3 (p*1000^3) + 1
private def denom (p : ℕ) : ℕ := p*(p-1)*1000^2
private def numer (p : ℕ) : ℕ := denom p + upperRoot p * (1000 + upperRoot p)
private def nextBound (p v : ℕ) : ℕ :=
  if includeFactor p then v * numer p / denom p + 1 else v
private def runBound (a v : ℕ) : ℕ → ℕ
  | 0 => v
  | k+1 => nextBound (a+k+1) (runBound a v k)

private theorem prime_included {p : ℕ} (hp : p.Prime) : includeFactor p = true := by
  simp only [includeFactor, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun q hq => ?_⟩
  have hq1 : q ≠ 1 := by
    intro he
    subst q
    exact (by decide : 1 ∉ wheel) hq
  by_cases hd : p % q = 0
  · have he := ((Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hd)).resolve_left hq1
    simp [he]
  · simp [hd]

private theorem root_upper (p : ℕ) : root p ≤ (upperRoot p : ℝ) / 1000 := by
  have h : (p : ℝ)*1000^3 ≤ (upperRoot p : ℝ)^3 := by
    exact_mod_cast (Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) (p*1000^3)).le
  apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
  rw [root_cube (Nat.cast_nonneg p), div_pow]
  exact (le_div_iff₀ (by norm_num)).2 h

private theorem denom_pos {p : ℕ} (hp : 2 ≤ p) : 0 < denom p :=
  Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by decide)

private theorem factor_le {p : ℕ} (hp : 2 ≤ p) :
    1 + mterm p ≤ (numer p : ℝ) / denom p := by
  have hd : (0 : ℝ) < denom p := by exact_mod_cast denom_pos hp
  have hpr : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hu := root_upper p
  have hz : 0 ≤ root p := Real.rpow_nonneg (by positivity) _
  have hu2 := pow_le_pow_left₀ hz hu 2
  rw [mterm, κ, root_square (Nat.cast_nonneg p)]
  apply (le_div_iff₀ hd).2
  simp only [numer, denom, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, Nat.cast_ofNat]
  rw [show (1 + ((p : ℝ)*(p-1))⁻¹ * (root p + root p ^ 2)) *
        ((p : ℝ)*(p-1)*1000^2) =
      (p : ℝ)*(p-1)*1000^2 + (root p + root p ^ 2)*1000^2 by
    field_simp]
  nlinarith only [hu, hu2]

private theorem rounding {p : ℕ} (hp : 2 ≤ p) (v : ℕ) :
    (v : ℝ)*((numer p : ℝ) / denom p) ≤ (↑(v * numer p / denom p + 1 : ℕ) : ℝ) := by
  rw [← mul_div_assoc]
  apply (div_le_iff₀ (by exact_mod_cast denom_pos hp)).2
  exact_mod_cast (Nat.lt_mul_div_succ (v*numer p) (denom_pos hp)).le.trans_eq (Nat.mul_comm _ _)

private theorem next_ge (p v : ℕ) : (v : ℝ) ≤ nextBound p v := by
  unfold nextBound
  split_ifs with h
  · have hp : 2 ≤ p := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
    have hd : (0 : ℝ) < denom p := by exact_mod_cast denom_pos hp
    apply le_trans _ (rounding hp v)
    apply le_mul_of_one_le_right (by positivity)
    rw [le_div_iff₀ hd, one_mul]
    exact_mod_cast Nat.le_add_right (denom p) _
  · exact le_rfl

private theorem run_sound {a v : ℕ} (hv : 1000000 * primeProd a ≤ v) (k : ℕ) :
    1000000 * primeProd (a+k) ≤ runBound a v k := by
  induction k with
  | zero => simpa [runBound] using hv
  | succ k ih =>
    let p := a+k+1
    change 1000000 * primeProd (a+k+1) ≤ nextBound p (runBound a v k)
    unfold primeProd
    rw [Nat.primesLE_succ]
    split_ifs with hp
    · rw [Finset.prod_insert (Nat.notMem_primesLE _)]
      change 1000000 * ((1+mterm p)*primeProd (a+k)) ≤ _
      rw [mul_comm (1+_) (primeProd _), ← mul_assoc]
      have hp' : p.Prime := hp
      have hf : 0 ≤ 1+mterm p := by
        have h : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_le
        unfold mterm κ root
        positivity
      calc
        _ ≤ (runBound a v k : ℝ) * (1+mterm p) := mul_le_mul_of_nonneg_right ih hf
        _ ≤ (runBound a v k : ℝ) * ((numer p : ℝ) / denom p) :=
          mul_le_mul_of_nonneg_left (factor_le hp'.two_le) (by positivity)
        _ ≤ _ := by simp only [nextBound, prime_included hp', ite_true]; exact rounding hp'.two_le _
    · exact ih.trans (next_ge p _)

private theorem block {a v w k : ℕ} (hv : 1000000 * primeProd a ≤ v)
    (h : runBound a v k = w) : 1000000 * primeProd (a+k) ≤ w :=
  h ▸ run_sound hv k

set_option maxRecDepth 7000 in
set_option maxHeartbeats 8000000 in
theorem moment_prefix : primeProd 8000 ≤ 8.05 := by
  have h0 : 1000000 * primeProd 0 ≤ (1000000 : ℕ) := by norm_num [primeProd]
  have h250 := block (k := 250) (w := 7572777) h0 (by decide +kernel)
  have h500 := block (k := 250) (w := 7718494) h250 (by decide +kernel)
  have h750 := block (k := 250) (w := 7784551) h500 (by decide +kernel)
  have h1000 := block (k := 250) (w := 7828092) h750 (by decide +kernel)
  have h1250 := block (k := 250) (w := 7859121) h1000 (by decide +kernel)
  have h1500 := block (k := 250) (w := 7882667) h1250 (by decide +kernel)
  have h1750 := block (k := 250) (w := 7901989) h1500 (by decide +kernel)
  have h2000 := block (k := 250) (w := 7917201) h1750 (by decide +kernel)
  have h2250 := block (k := 250) (w := 7930085) h2000 (by decide +kernel)
  have h2500 := block (k := 250) (w := 7942298) h2250 (by decide +kernel)
  have h2750 := block (k := 250) (w := 7952661) h2500 (by decide +kernel)
  have h3000 := block (k := 250) (w := 7961242) h2750 (by decide +kernel)
  have h3250 := block (k := 250) (w := 7969105) h3000 (by decide +kernel)
  have h3500 := block (k := 250) (w := 7976369) h3250 (by decide +kernel)
  have h3750 := block (k := 250) (w := 7983268) h3500 (by decide +kernel)
  have h4000 := block (k := 250) (w := 7989015) h3750 (by decide +kernel)
  have h4250 := block (k := 250) (w := 7994944) h4000 (by decide +kernel)
  have h4500 := block (k := 250) (w := 7999945) h4250 (by decide +kernel)
  have h4750 := block (k := 250) (w := 8004699) h4500 (by decide +kernel)
  have h5000 := block (k := 250) (w := 8008826) h4750 (by decide +kernel)
  have h5250 := block (k := 250) (w := 8013073) h5000 (by decide +kernel)
  have h5500 := block (k := 250) (w := 8016784) h5250 (by decide +kernel)
  have h5750 := block (k := 250) (w := 8020792) h5500 (by decide +kernel)
  have h6000 := block (k := 250) (w := 8024168) h5750 (by decide +kernel)
  have h6250 := block (k := 250) (w := 8027511) h6000 (by decide +kernel)
  have h6500 := block (k := 250) (w := 8030682) h6250 (by decide +kernel)
  have h6750 := block (k := 250) (w := 8033491) h6500 (by decide +kernel)
  have h7000 := block (k := 250) (w := 8036295) h6750 (by decide +kernel)
  have h7250 := block (k := 250) (w := 8039033) h7000 (by decide +kernel)
  have h7500 := block (k := 250) (w := 8041465) h7250 (by decide +kernel)
  have h7750 := block (k := 250) (w := 8043908) h7500 (by decide +kernel)
  have h8000 := block (k := 250) (w := 8046196) h7750 (by decide +kernel)
  change 1000000 * primeProd 8000 ≤ (8046196 : ℕ) at h8000
  norm_num at h8000
  linarith

end Legendre.P2.Gram.Euler
