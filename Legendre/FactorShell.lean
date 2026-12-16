import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A single factorial budget for an arbitrary dyadic prime shell

For P ⊆ (2^l,2^k], the entire first layer of the valuations of (2^k)!
at P fits simultaneously after reserving 2^(k-l) copies of (2^l)!.
A balanced central-binomial expansion prices this quotient. The resulting
bound charges one rounding loss at the top instead of one per dyadic slice.

This is an elementary shared-label estimate: it uses the *same* shell at
every node. It does not import an external adelic or analytic comparison.
-/

open Finset
namespace Legendre.FactorShell

/-- Pack as many identical factorials as the ambient size permits. -/
private theorem repeated (n r : ℕ) :
    n.factorial ^ r ∣ (r * n).factorial := by
  simpa only [prod_const, sum_const, smul_eq_mul, card_range] using
    Nat.prod_factorial_dvd_factorial_sum (range r) (fun _ => n)

private theorem power_charge {p : ℕ} (hp : 0 < p) (T : ℕ) :
    p ^ (T / p) ∣ T.factorial :=
  (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp le_rfl) _).trans
    ((repeated p (T / p)).trans (Nat.factorial_dvd_factorial (Nat.div_mul_le_self T p)))

private theorem shell_charge {P : Finset ℕ} (hp : ∀ p ∈ P, p.Prime) (T : ℕ) :
    (∏ p ∈ P, p ^ (T / p)) ∣ T.factorial := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P h ih =>
      have hpp := hp p (mem_insert_self _ _)
      have hP : ∀ q ∈ P, q.Prime := fun q hq => hp q (mem_insert_of_mem hq)
      have hc : Nat.Coprime (p ^ (T / p)) (∏ q ∈ P, q ^ (T / q)) := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact ((Nat.coprime_primes hpp (hP q hq)).mpr (by rintro rfl; contradiction)).pow _ _
      rw [prod_insert h]
      exact hc.mul_dvd_of_dvd_of_dvd (power_charge hpp.pos T) (ih hP)

private theorem joint_charge {P : Finset ℕ} {Y : ℕ} (r : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ Y < p) :
    (∏ p ∈ P, p ^ (r * Y / p)) * (Y.factorial ^ r) ∣ (r * Y).factorial := by
  have hc : Nat.Coprime (∏ p ∈ P, p ^ (r * Y / p)) (Y.factorial ^ r) := by
    apply Nat.Coprime.prod_left
    intro p h
    obtain ⟨hq,hlt⟩ := hp p h
    exact (hq.coprime_iff_not_dvd.mpr (mt hq.dvd_factorial.mp hlt.not_ge)).pow _ _
  exact hc.mul_dvd_of_dvd_of_dvd (shell_charge (fun p h => (hp p h).1) _) (repeated Y r)

/-- A binary tree of central binomial coefficients bounds the factorial
quotient. The cost at each depth is at most the total ambient width. -/
private theorem unpack (Y d : ℕ) :
    (2 ^ d * Y).factorial ≤ 2 ^ (d * (2 ^ d * Y)) * Y.factorial ^ (2 ^ d) := by
  induction d with
  | zero => simp
  | succ d ih =>
      let N := 2 ^ d * Y
      have he : 2 ^ (d + 1) * Y = N + N := by
        dsimp only [N]
        rw [pow_succ', mul_assoc, two_mul]
      have hN : N.factorial ≤ 2 ^ (d * N) * Y.factorial ^ (2 ^ d) := ih
      rw [he, ← Nat.add_choose_mul_factorial_mul_factorial N N]
      calc
        _ ≤ 2 ^ (N+N) * (2 ^ (d*N) * Y.factorial ^ (2 ^ d)) *
              (2 ^ (d*N) * Y.factorial ^ (2 ^ d)) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.choose_le_two_pow _ _) hN) hN
        _ = _ := by
          rw [show (d + 1) * (N + N) = N + N + d*N + d*N by ring,
            show (2 : ℕ) ^ (d+1) = 2^d + 2^d by rw [pow_succ, mul_two],
            pow_add _ (N+N+d*N), pow_add _ (N+N), pow_add Y.factorial]
          ring

private theorem floor_log_mass {l k : ℕ} (hlk : l ≤ k) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ l < p) :
    (∑ p ∈ P, Nat.log 2 p * (2 ^ k / p)) ≤ (k-l) * 2 ^ k := by
  have he : 2 ^ (k-l) * 2 ^ l = (2 : ℕ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hlk]
  have low : 2 ^ (∑ p ∈ P, Nat.log 2 p * (2 ^ k / p)) ≤ ∏ p ∈ P, p ^ (2 ^ k / p) := by
    rw [← prod_pow_eq_pow_sum]
    refine prod_le_prod (fun p _ => Nat.zero_le _) ?_
    intro p h
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (hp p h).1.ne_zero) _
  have hc := joint_charge (2 ^ (k-l)) hp
  have hu := unpack (2 ^ l) (k-l)
  rw [he] at hc hu
  have h := Nat.le_of_mul_le_mul_right ((Nat.le_of_dvd (Nat.factorial_pos _) hc).trans hu)
    (pow_pos (Nat.factorial_pos _) _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (low.trans h)

private theorem round_log_mass {k : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p ≤ 2 ^ k) :
    (∑ p ∈ P, Nat.log 2 p) ≤ 2 * 2 ^ k := by
  have hc : P ⊆ (range (2^k + 1)).filter Nat.Prime :=
    fun p h => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (hp p h).2), (hp p h).1⟩
  have hd : (∏ p ∈ P, p) ∣ primorial (2^k) :=
    prod_dvd_prod_of_subset P _ id hc
  have hlo : (2 : ℕ) ^ (∑ p ∈ P, Nat.log 2 p) ≤ ∏ p ∈ P, p := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun p _ => Nat.zero_le _) (fun p h =>
      Nat.pow_log_le_self _ (hp p h).1.ne_zero)
  have he := hlo.trans ((Nat.le_of_dvd (primorial_pos _) hd).trans (primorial_le_4_pow _))
  rw [show (4 : ℕ) = 2^2 by decide, ← pow_mul] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

/-- A logarithmic Mertens upper bound on any prime subset. -/
theorem log_mass {l k : ℕ} (hlk : l ≤ k) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ l < p ∧ p ≤ 2 ^ k) :
    (∑ p ∈ P, (Nat.log 2 p : ℚ) / p) ≤ (k : ℚ) - l + 2 := by
  have hc : (∑ p ∈ P, Nat.log 2 p * (2 ^ k / p + 1)) ≤ (k-l+2) * 2 ^ k := by
    simp only [mul_add,mul_one,sum_add_distrib,add_mul]
    exact Nat.add_le_add (floor_log_mass hlk (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩))
      (round_log_mass (fun p h => ⟨(hp p h).1,(hp p h).2.2⟩))
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℚ)^k)
  rw [sum_mul]
  calc
    _ ≤ ((∑ p ∈ P, Nat.log 2 p * (2 ^ k / p + 1) : ℕ) : ℚ) := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun p h => ?_
      rw [Nat.cast_mul,div_mul_eq_mul_div, mul_div_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [div_le_iff₀ (by exact_mod_cast (hp p h).1.pos : 0 < (p:ℚ)),mul_comm]
      exact_mod_cast (Nat.lt_mul_div_succ (2^k) (hp p h).1.pos).le
    _ ≤ _ := by
      have hh := Nat.cast_le (α := ℚ) |>.mpr hc
      push_cast [Nat.cast_sub hlk] at hh ⊢
      exact hh

/-- Reciprocal mass of any prime subfamily in a dyadic shell. -/
theorem reciprocal {l k : ℕ} (hl : 0 < l) (hlk : l ≤ k) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ l < p ∧ p ≤ 2 ^ k) :
    (∑ p ∈ P, 1 / (p : ℚ)) ≤ ((k - l + 2 : ℕ) : ℚ) / l := by
  rw [le_div_iff₀ (by exact_mod_cast hl : 0 < (l:ℚ)), sum_mul]
  push_cast [Nat.cast_sub hlk]
  apply le_trans _ (log_mass hlk hp)
  apply sum_le_sum
  intro p h
  rw [div_mul_eq_mul_div,one_mul]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast Nat.le_log_of_pow_le (by decide : 1 < 2) (hp p h).2.1.le)
    (Nat.cast_nonneg _)

end Legendre.FactorShell

