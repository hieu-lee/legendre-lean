-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G13/EulerTail.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Gram.EulerDefs

/-! Telescoping majorants for the prime tails in S1 SINGLETON (1). -/
noncomputable section
open Finset Real
namespace Legendre.P2.Gram.Euler

private theorem center_step {n : ℕ} (hn : 1 ≤ n) :
    cterm (n+1) + crem (n+1) ≤ crem n := by
  let z := (n : ℝ)
  have hz : 1 ≤ z := by dsimp [z]; exact_mod_cast hn
  have hzp : 0 < z := by linarith
  have hp : 0 < z + 1 := by linarith
  have hq : 0 < z + 1 + 1 := by linarith
  have hlog := log_le_sub_one_of_pos (div_pos hq hp)
  rw [log_div hq.ne' hp.ne'] at hlog
  simp only [cterm, κ, crem, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  change ((z+1)*z)⁻¹ * log (z+1) + (log (z+1+1)+2)/(z+1) ≤ (log (z+1)+2)/z
  have hdiff : (log (z+1+1) - log (z+1))*(z+1) ≤ 1 := by
    calc _ ≤ ((z+1+1)/(z+1)-1)*(z+1) := mul_le_mul_of_nonneg_right hlog hp.le
         _ = 1 := by field_simp; ring
  have hlog0 := log_le_log hp (show z+1 ≤ z+1+1 by linarith)
  field_simp
  nlinarith

theorem center_nonneg {p : ℕ} (hp : p.Prime) : 0 ≤ cterm p := by
  have h : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_le
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (by positivity) (by linarith))) (log_nonneg h)

private theorem moment_step {n : ℕ} (hn : 8000 ≤ n) :
    mterm (n+1) ≤ mrem n - mrem (n+1) := by
  let z := (n : ℝ)
  have hz : 8000 ≤ z := by dsimp [z]; exact_mod_cast hn
  let a := root z
  let b := root (z+1)
  have ha : 0 < a := rpow_pos_of_pos (show 0 < z by linarith) _
  have hb : 0 < b := rpow_pos_of_pos (show 0 < z+1 by linarith) _
  have ha3 : a^3 = z := root_cube (by linarith)
  have hb3 : b^3 = z+1 := root_cube (by linarith)
  have hab : a ≤ b := rpow_le_rpow (by linarith : 0 ≤ z) (by linarith : z ≤ z+1) (by norm_num)
  have ha20 : 20 ≤ a := le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) ha.le (by nlinarith only [ha3, hz])
  have hbnd : b ≤ (17/16)*a := by
    apply le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity)
    rw [mul_pow, ha3, hb3]
    linarith
  have hnum : b + b^2 ≤ 4/3 * a^2 := by
    have h1 : b ≤ b^2 / 16 := by nlinarith only [mul_nonneg hb.le (show 0 ≤ b-16 by linarith)]
    have h2 := pow_le_pow_left₀ hb.le hbnd 2
    nlinarith only [h1, h2, sq_nonneg a]
  have hden : 1 ≤ (b-a) * (3*b^2) := by
    calc 1 = (b-a)*(b^2+b*a+a^2) := by nlinarith only [ha3,hb3]
         _ ≤ _ := mul_le_mul_of_nonneg_left (by
           nlinarith only [mul_le_mul_of_nonneg_left hab hb.le, pow_le_pow_left₀ ha.le hab 2])
           (sub_nonneg.mpr hab)
  have hfrac : b+b^2 ≤ 4*a^2*((b-a)*(b^2)) := by
    calc _ ≤ 4/3 * a^2 := hnum
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hden (sq_nonneg a)]
  simp only [mterm, κ, mrem, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    root_square (show 0 ≤ (n : ℝ)+1 by positivity)]
  change ((z+1)*z)⁻¹ * (b+b^2) ≤ 4/a - 4/b
  have he : (z+1)*z = b^3*a^3 := by rw [hb3,ha3]
  rw [he]
  field_simp
  apply (mul_le_mul_iff_of_pos_left hb).mp
  nlinarith only [hfrac]

theorem sum_mono : Monotone primeSum := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg (Nat.primesLE_mono hab)
    fun p hp _ => center_nonneg (Nat.prime_of_mem_primesLE hp)

theorem center_tail {B n : ℕ} (hB : 1 ≤ B) (hn : B ≤ n) :
    primeSum n ≤ primeSum B + crem B := by
  have H : primeSum n + crem n ≤ primeSum B + crem B := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hs := center_step (hB.trans hn)
      simp only [primeSum, Nat.primesLE_succ]
      split_ifs with hp
      · rw [sum_insert (Nat.notMem_primesLE _)]
        change cterm (n+1) + primeSum n + _ ≤ primeSum B + crem B
        linarith
      · have hz : 0 ≤ cterm (n+1) := by
          simp only [cterm, κ, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
          exact mul_nonneg (by positivity) (log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
        change primeSum n + _ ≤ primeSum B + crem B
        linarith
  have h0 : 0 ≤ crem n := div_nonneg (by linarith [log_nonneg (show 1 ≤ (n : ℝ)+1 by linarith [Nat.cast_nonneg (α := ℝ) n])]) (by positivity)
  linarith

theorem prod_nonneg (n : ℕ) : 0 ≤ primeProd n := by
  apply Finset.prod_nonneg
  intro p hp
  have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_le
  unfold mterm κ root
  positivity

theorem moment_tail {B n : ℕ} (hB : 8000 ≤ B) (hn : B ≤ n) :
    primeProd n ≤ primeProd B * exp (mrem B) := by
  have H : primeProd n * exp (mrem n) ≤ primeProd B * exp (mrem B) := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have hs := moment_step (hB.trans hn)
      have hz : 0 ≤ mterm (n+1) := by
        simp only [mterm, κ, root, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        positivity
      have hx : (1 + mterm (n+1)) * exp (mrem (n+1)) ≤ exp (mrem n) := by
        calc _ ≤ exp (mrem n - mrem (n+1)) * exp (mrem (n+1)) :=
                  mul_le_mul_of_nonneg_right ((by linarith [add_one_le_exp (mterm (n+1))] :
                    1+mterm (n+1) ≤ exp (mterm (n+1))).trans (exp_le_exp.mpr hs)) (exp_pos _).le
             _ = _ := by rw [← exp_add]; congr 1; ring
      unfold primeProd at ⊢
      rw [Nat.primesLE_succ]
      split_ifs with hp
      · rw [prod_insert (Nat.notMem_primesLE _)]
        change (1+_) * primeProd n * _ ≤ _
        rw [mul_comm (1+_), mul_assoc]
        exact (mul_le_mul_of_nonneg_left hx (prod_nonneg n)).trans ih
      · exact (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (prod_nonneg n)).trans ih
  apply le_trans _ H
  apply le_mul_of_one_le_right (prod_nonneg _) (one_le_exp_iff.mpr _)
  exact div_nonneg (by norm_num) (rpow_nonneg (Nat.cast_nonneg _) _)

end Legendre.P2.Gram.Euler
