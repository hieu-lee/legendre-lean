-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Interval/Exp.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Interval.Box
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Enclosures for the real exponential (blueprint §2, C1)

Split the argument into `k = max 1 ⌈|q|⌉` equal pieces. Evaluate the Taylor
polynomial on one piece using integer Horner arithmetic, bound its remainder
by Mathlib's `Real.exp_bound`, and raise the nonnegative bounds to power `k`.
The order parameter counts Taylor terms beyond the constant term.
-/

namespace Legendre.P2.Interval

/-- Evaluate the nested Taylor polynomial with terminal rational `u / v`.
Postponing reduction to lowest terms avoids a gcd at each Horner step. -/
private def expHorner (a : ℤ) (b : ℕ) : ℕ → ℤ → ℕ → ℚ
  | 0, u, v => (u : ℚ) / v
  | k + 1, u, v =>
    let w := (k + 1) * b * v
    expHorner a b k ((w : ℤ) + a * u) w

private theorem expHorner_spec (a : ℤ) (b : ℕ) (hb : 0 < b) (n : ℕ) (u : ℤ)
    (v : ℕ) (hv : 0 < v) :
    ((expHorner a b n u v : ℚ) : ℝ) =
      Real.expNear n ((a : ℝ) / b) ((u : ℝ) / v) := by
  induction n generalizing u v with
  | zero => simp [expHorner]
  | succ k ih =>
    simp only [expHorner, Real.expNear_succ]
    rw [ih _ _ (by positivity)]
    congr 1
    push_cast
    have hb' : (b : ℝ) ≠ 0 := by positivity
    have hv' : (v : ℝ) ≠ 0 := by positivity
    have hk' : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp

private def expCenter (q : ℚ) (n : ℕ) : ℚ :=
  expHorner q.num q.den n 0 1

private theorem expCenter_spec (q : ℚ) (n : ℕ) :
    ((expCenter q n : ℚ) : ℝ) = Real.expNear n q 0 := by
  simpa [expCenter, Rat.cast_def q] using expHorner_spec q.num q.den q.den_pos n 0 1 Nat.one_pos

private def expUnit (prec : ℕ) (q : ℚ) : Box :=
  let n := prec + 1
  let c := expCenter q n
  let r : ℚ := 2 / n.factorial
  ⟨max 0 (c - r), c + r⟩

private theorem expUnit_sound (prec : ℕ) (q : ℚ) (hq : |q| ≤ 1) :
    Real.exp (q : ℝ) ∈ expUnit prec q := by
  let n := prec + 1
  have hn : 0 < n := Nat.succ_pos _
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfac : (0 : ℝ) < n.factorial := by positivity
  have hq' : |(q : ℝ)| ≤ 1 := by exact_mod_cast hq
  have hp : |(q : ℝ)| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) hq'
  have hcoef : (n.succ : ℝ) / (n.factorial * n) ≤ 2 / n.factorial := by
    rw [div_le_div_iff₀ (by positivity) hfac]
    push_cast
    nlinarith [mul_nonneg hfac.le (sub_nonneg.mpr hn₁)]
  have ht := Real.exp_bound (n := n) hq' hn
  have hr : |Real.exp (q : ℝ) - (expCenter q n : ℝ)| ≤ 2 / n.factorial := by
    rw [expCenter_spec]
    simp only [Real.expNear, mul_zero, add_zero]
    apply ht.trans
    exact (mul_le_of_le_one_left (by positivity) hp).trans hcoef
  change ((max 0 (_ - _) : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((_ + _ : ℚ) : ℝ)
  push_cast
  constructor
  · apply max_le (Real.exp_pos _).le
    linarith [(abs_le.mp hr).1]
  · linarith [(abs_le.mp hr).2]

/-- Point enclosure, with `prec + 1` Taylor terms after range reduction. -/
def expPoint (prec : ℕ) (q : ℚ) : Box :=
  let k := max 1 ⌈|q|⌉₊
  let J := expUnit prec (q / k)
  ⟨J.lo ^ k, J.hi ^ k⟩

theorem expPoint_sound (prec : ℕ) (q : ℚ) : Real.exp (q : ℝ) ∈ expPoint prec q := by
  let k := max 1 ⌈|q|⌉₊
  have hk : 0 < k := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hkQ : (0 : ℚ) < k := by exact_mod_cast hk
  have hq : |q / (k : ℚ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hkQ, div_le_one hkQ]
    exact (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 1 ⌈|q|⌉₊))
  let J := expUnit prec (q / k)
  have hJ : Real.exp ((q / k : ℚ) : ℝ) ∈ J := expUnit_sound prec _ hq
  obtain ⟨hl, hu⟩ := hJ
  have hpos : (0 : ℝ) ≤ J.lo := by
    change (0 : ℝ) ≤ ((max 0 _ : ℚ) : ℝ)
    exact_mod_cast le_max_left 0 _
  have he : Real.exp (q : ℝ) = Real.exp ((q / k : ℚ) : ℝ) ^ k := by
    rw [← Real.exp_nat_mul]
    push_cast
    congr 1
    have hkR : (k : ℝ) ≠ 0 := by positivity
    field_simp
  change ((J.lo ^ k : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((J.hi ^ k : ℚ) : ℝ)
  rw [he, Rat.cast_pow, Rat.cast_pow]
  exact ⟨pow_le_pow_left₀ hpos hl _, pow_le_pow_left₀ (Real.exp_pos _).le hu _⟩

/-- Exponentiate both endpoints, using monotonicity to enclose the full image. -/
def expBox (prec : ℕ) (I : Box) : Box :=
  ⟨(expPoint prec I.lo).lo, (expPoint prec I.hi).hi⟩

theorem expBox_sound (prec : ℕ) {I : Box} {x : ℝ} (hx : x ∈ I) :
    Real.exp x ∈ expBox prec I := by
  exact ⟨(expPoint_sound prec I.lo).1.trans (Real.exp_le_exp.mpr hx.1),
    (Real.exp_le_exp.mpr hx.2).trans (expPoint_sound prec I.hi).2⟩

end Legendre.P2.Interval
