import Legendre.ExplicitMertens
import Legendre.P2.Primes.Finite

/-!
# Prime reciprocal sums above 2^16

The Abel sums of the ledger over the outer primes need Σ_{y < q ≤ x} 1/q on
intervals above the kernel tables. Under Schoenfeld's bound for ψ the Mertens
products of `Legendre.ExplicitMertens` give, for 65536 ≤ y ≤ x,

  log log x − log log y − E₂(y) − 1/y ≤ Σ_{y < q ≤ x} 1/q
    ≤ log log x − log log y − log(1 − E(y) − 1/y),

since 1/q ≤ −log(1 − 1/q) ≤ 1/(q − 1) = 1/q + 1/(q(q − 1)) and
Σ_{q > y} 1/(q(q − 1)) ≤ 1/y (`recip_lower`, `recip_upper`). Below 2^16 the
sums are kernel-computable: the ported block classifier gives
Σ_{lo ≤ p < lo+n} 1/p within n/Q of F/Q, where F = Σ ⌊Q/p⌋ (`recip_block`).
-/

open Finset Real
namespace Legendre.P2.Ledger
open Legendre.ExplicitMertens Legendre.Rough

/-- The primes in (y, x]. -/
def primesBetween (y x : ℕ) : Finset ℕ := (through x).filter (y < ·)

private theorem mem_between {y x q : ℕ} (hq : q ∈ primesBetween y x) : q.Prime ∧ y < q ∧ q ≤ x := by
  obtain ⟨hq, hyq⟩ := mem_filter.mp hq
  obtain ⟨hq, hp⟩ := mem_filter.mp hq
  exact ⟨hp, hyq, (mem_Ioc.mp hq).2⟩

private theorem log_density (y x : ℕ) :
    Real.log ((density (primesBetween y x) : ℚ) : ℝ) =
      ∑ q ∈ primesBetween y x, Real.log (1 - 1 / (q : ℝ)) := by
  unfold density
  push_cast
  rw [Real.log_prod]
  intro q hq
  have := (mem_between hq).1.one_lt
  have : (1 : ℝ) < q := by exact_mod_cast this
  have : 1 / (q : ℝ) < 1 := (div_lt_one (by linarith)).mpr this
  linarith

/-- E(y) + 1/y < 1 above 2^16. -/
private theorem err_small {y : ℝ} (hy : 65536 ≤ y) : err y + 1 / y < 1 := by
  have h := slack_le hy
  have hr : 1 ≤ log y / log 2 :=
    (one_le_div (log_pos (by norm_num))).mpr (log_le_log (by norm_num) (by linarith))
  have hE : err y + 2 / y ≤ 1 / 8 := by
    by_contra hc
    have hE : 1 / 8 < err y + 2 / y := lt_of_not_ge hc
    have := mul_le_mul_of_nonneg_right hr (le_of_lt (by linarith : 0 < err y + 2 / y))
    linarith
  have : 1 / y ≤ 2 / y := div_le_div_of_nonneg_right (by norm_num) (by linarith)
  linarith

/-- **Prime reciprocals, upper bound.** -/
theorem recip_upper (hS : SchoenfeldPsi) {y x : ℕ} (hy : 65536 ≤ y) (hyx : y ≤ x) :
    ∑ q ∈ primesBetween y x, 1 / (q : ℝ) ≤
      log (log x) - log (log y) - log (1 - err y - 1 / y) := by
  have hy' : (65536 : ℝ) ≤ y := by exact_mod_cast hy
  have hyx' : (y : ℝ) ≤ x := by exact_mod_cast hyx
  have hly : 0 < log (y : ℝ) := log_pos (by linarith)
  have hlx : 0 < log (x : ℝ) := log_pos (by linarith)
  have he : 0 < 1 - err y - 1 / y := by linarith [err_small hy']
  have hd := density_lower hS hy hyx
  have hpos : 0 < log y / log x * (1 - err y - 1 / y) := by positivity
  have hlog := log_le_log hpos hd
  rw [log_mul (by positivity) he.ne', log_div hly.ne' hlx.ne'] at hlog
  change _ ≤ Real.log ((density (primesBetween y x) : ℚ) : ℝ) at hlog
  rw [log_density] at hlog
  have hterm : ∀ q ∈ primesBetween y x, 1 / (q : ℝ) ≤ -Real.log (1 - 1 / (q : ℝ)) := fun q hq => by
    have : (1 : ℝ) < q := by exact_mod_cast (mem_between hq).1.one_lt
    have hpos : 0 < 1 - 1 / (q : ℝ) := by
      have : 1 / (q : ℝ) < 1 := (div_lt_one (by linarith)).mpr this
      linarith
    linarith [log_le_sub_one_of_pos hpos]
  calc ∑ q ∈ primesBetween y x, 1 / (q : ℝ)
      ≤ ∑ q ∈ primesBetween y x, -Real.log (1 - 1 / (q : ℝ)) := sum_le_sum hterm
    _ = -∑ q ∈ primesBetween y x, Real.log (1 - 1 / (q : ℝ)) := by rw [sum_neg_distrib]
    _ ≤ _ := by linarith

/-- Σ_{y < q ≤ x} 1/(q(q − 1)) ≤ 1/y over the integers. -/
private theorem tail_le (y x : ℕ) (hy : 1 ≤ y) :
    ∑ q ∈ Ioc y x, 1 / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 1 / y := by
  have key : ∀ k, ∑ q ∈ Ioc y (y + k), 1 / ((q : ℝ) * ((q : ℝ) - 1)) = 1 / y - 1 / (y + k : ℕ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, sum_Ioc_succ_top (by omega), ih]
      have h1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
      push_cast
      have h2 : (y : ℝ) + k ≠ 0 := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
      have h3 : (y : ℝ) + k + 1 ≠ 0 := by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
      rw [show (y : ℝ) + k + 1 - 1 = y + k by ring]
      field_simp
      ring
  rcases le_or_gt x y with h | h
  · rw [Ioc_eq_empty_of_le h, sum_empty]; positivity
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h.le
    rw [key]
    have : 0 ≤ 1 / ((y + k : ℕ) : ℝ) := by positivity
    linarith

/-- **Prime reciprocals, lower bound.** -/
theorem recip_lower (hS : SchoenfeldPsi) {y x : ℕ} (hy : 65536 ≤ y) (hyx : y ≤ x) :
    log (log x) - log (log y) - err₂ y - 1 / y ≤ ∑ q ∈ primesBetween y x, 1 / (q : ℝ) := by
  have hy' : (65536 : ℝ) ≤ y := by exact_mod_cast hy
  have hyx' : (y : ℝ) ≤ x := by exact_mod_cast hyx
  have hly : 0 < log (y : ℝ) := log_pos (by linarith)
  have hlx : 0 < log (x : ℝ) := log_pos (by linarith)
  have hd := density_upper hS hy hyx
  have hpos : 0 < ((density (primesBetween y x) : ℚ) : ℝ) := by
    exact_mod_cast density_pos fun q hq => (mem_between hq).1
  have hlog := log_le_log hpos hd
  rw [log_mul (by positivity) (exp_pos _).ne', log_div hly.ne' hlx.ne', log_exp] at hlog
  change Real.log ((density (primesBetween y x) : ℚ) : ℝ) ≤ _ at hlog
  rw [log_density] at hlog
  have hterm : ∀ q ∈ primesBetween y x,
      -Real.log (1 - 1 / (q : ℝ)) ≤ 1 / (q : ℝ) + 1 / ((q : ℝ) * ((q : ℝ) - 1)) := fun q hq => by
    have : (1 : ℝ) < q := by exact_mod_cast (mem_between hq).1.one_lt
    have hpos : 0 < 1 - 1 / (q : ℝ) := by
      have : 1 / (q : ℝ) < 1 := (div_lt_one (by linarith)).mpr this
      linarith
    have h := log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [log_inv] at h
    have e : (1 - 1 / (q : ℝ))⁻¹ - 1 = 1 / (q : ℝ) + 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
      have : (q : ℝ) - 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsub : primesBetween y x ⊆ Ioc y x := fun q hq => by
    obtain ⟨-, h1, h2⟩ := mem_between hq
    exact mem_Ioc.mpr ⟨h1, h2⟩
  have htail : ∑ q ∈ primesBetween y x, 1 / ((q : ℝ) * ((q : ℝ) - 1)) ≤ 1 / y :=
    (sum_le_sum_of_subset_of_nonneg hsub fun q hq _ => by
      have := (mem_Ioc.mp hq).1
      have : (1 : ℝ) ≤ q - 1 := by
        have : (y : ℝ) + 1 ≤ q := by exact_mod_cast this
        linarith
      positivity).trans (tail_le y x (by omega))
  have hsum : -∑ q ∈ primesBetween y x, Real.log (1 - 1 / (q : ℝ)) ≤
      ∑ q ∈ primesBetween y x, 1 / (q : ℝ) + ∑ q ∈ primesBetween y x, 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
    rw [← sum_neg_distrib, ← sum_add_distrib]
    exact sum_le_sum hterm
  linarith

/-- **Prime reciprocals below 2^16.** With F the scaled block sum Σ ⌊Q/p⌋ over the
primes p ∈ [lo, lo + n), F/Q ≤ Σ 1/p ≤ (F + n)/Q. -/
theorem recip_block (Q lo n : ℕ) (hQ : 0 < Q) (hn : lo + n ≤ 65537) :
    (Legendre.P2.Primes.fixedBlock Q 256 (Legendre.P2.Primes.divisorMask 256) lo n : ℝ) / Q ≤
        ∑ p ∈ (Ico lo (lo + n)).filter Nat.Prime, 1 / (p : ℝ) ∧
      ∑ p ∈ (Ico lo (lo + n)).filter Nat.Prime, 1 / (p : ℝ) ≤
        ((Legendre.P2.Primes.fixedBlock Q 256 (Legendre.P2.Primes.divisorMask 256) lo n : ℝ) + n) / Q := by
  have h := Legendre.P2.Primes.fixedBlock_bounds (q := Q) (b := 256) (a := lo) (n := n)
    (by norm_num) (by norm_num; omega)
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have e : ∑ i ∈ range n, (if (lo + i).Prime then (Q : ℝ) * ((lo + i : ℕ) : ℝ)⁻¹ else 0) =
      Q * ∑ p ∈ (Ico lo (lo + n)).filter Nat.Prime, 1 / (p : ℝ) := by
    rw [sum_filter, mul_sum, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [one_div]
    · rw [mul_zero]
  simp only [e] at h
  obtain ⟨h1, h2⟩ := h
  constructor
  · rw [div_le_iff₀ hQ']; linarith
  · rw [le_div_iff₀ hQ']; linarith

end Legendre.P2.Ledger
