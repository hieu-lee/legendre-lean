import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factors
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

/-- Each prime contributes at every multiple up to T. Unlike a shell-by-shell
bound, the rounding occurs only once, at the common endpoint. -/
theorem floor_mass {l k : ℕ} (hlk : l ≤ k) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ l < p) :
    l * (∑ p ∈ P, 2 ^ k / p) ≤ (k-l) * 2 ^ k := by
  have he : 2 ^ (k-l) * 2 ^ l = (2 : ℕ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hlk]
  have low : 2 ^ (l * (∑ p ∈ P, 2 ^ k / p)) ≤ ∏ p ∈ P, p ^ (2 ^ k / p) := by
    rw [pow_mul, ← prod_pow_eq_pow_sum]
    exact prod_le_prod (fun p _ => Nat.zero_le _)
      (fun p h => Nat.pow_le_pow_left (hp p h).2.le _)
  have hc := joint_charge (2 ^ (k-l)) hp
  have hu := unpack (2 ^ l) (k-l)
  rw [he] at hc hu
  have h := Nat.le_of_mul_le_mul_right ((Nat.le_of_dvd (Nat.factorial_pos _) hc).trans hu)
    (pow_pos (Nat.factorial_pos _) _)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (low.trans h)

/-- The extra charge for rounding up once per prime in the shell. -/
theorem round_mass {l k : ℕ} {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ l < p ∧ p ≤ 2 ^ k) :
    l * P.card ≤ 2 * 2 ^ k := by
  have hc : P ⊆ (range (2^k + 1)).filter Nat.Prime :=
    fun p h => mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (hp p h).2.2), (hp p h).1⟩
  have hd : (∏ p ∈ P, p) ∣ primorial (2^k) :=
    prod_dvd_prod_of_subset P _ id hc
  have hlo : (2 ^ l) ^ P.card ≤ ∏ p ∈ P, p := by
    rw [← prod_const]
    exact prod_le_prod (fun p _ => Nat.zero_le _) (fun p h => (hp p h).2.1.le)
  have he := hlo.trans ((Nat.le_of_dvd (primorial_pos _) hd).trans (primorial_le_4_pow _))
  rw [← pow_mul, show (4 : ℕ) = 2^2 by decide, ← pow_mul] at he
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he

/-- Reciprocal mass of any prime subfamily in a dyadic shell. -/
theorem reciprocal {l k : ℕ} (hl : 0 < l) (hlk : l ≤ k) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ 2 ^ l < p ∧ p ≤ 2 ^ k) :
    (∑ p ∈ P, 1 / (p : ℚ)) ≤ ((k - l + 2 : ℕ) : ℚ) / l := by
  have hc : l * (∑ p ∈ P, (2 ^ k / p + 1 : ℕ)) ≤ (k-l+2) * 2 ^ k := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, mul_add, add_mul]
    exact Nat.add_le_add (floor_mass hlk (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩))
      (round_mass hp)
  have ht : 0 < (2 : ℚ) ^ k := by positivity
  have hs : (∑ p ∈ P, (2 : ℚ) ^ k * (1 / (p : ℚ))) ≤
      ((∑ p ∈ P, (2 ^ k / p + 1 : ℕ) : ℕ) : ℚ) := by
    rw [Nat.cast_sum]
    refine sum_le_sum fun p h => ?_
    have hpos : (0 : ℚ) < p := by exact_mod_cast (hp p h).1.pos
    rw [← mul_div_assoc, mul_one, div_le_iff₀ hpos, mul_comm _ (p : ℚ)]
    exact_mod_cast (Nat.lt_mul_div_succ (2^k) (hp p h).1.pos).le
  rw [← mul_sum] at hs
  have hpos : (0 : ℚ) < l := by exact_mod_cast hl
  have hmain : (l : ℚ) * ((∑ p ∈ P, (2 ^ k / p + 1 : ℕ) : ℕ) : ℚ)
      ≤ ((k-l+2 : ℕ) : ℚ) * 2 ^ k := by exact_mod_cast hc
  rw [le_div_iff₀ hpos]
  apply le_of_mul_le_mul_left _ ht
  linarith only [hmain, mul_le_mul_of_nonneg_left hs hpos.le]

end Legendre.FactorShell

