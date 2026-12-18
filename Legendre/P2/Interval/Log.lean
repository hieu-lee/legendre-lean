-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Interval/Log.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Interval.Box
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Rational enclosures for the real logarithm

Blueprint §2 (C1) and §5. Extract a power of two and evaluate the odd series
for the remaining logarithm using an integer Horner recursion and a geometric
tail. The precision parameter counts terms of the odd series.
-/

namespace Legendre.P2.Interval

open Finset

/-- Numerator and denominator of the Horner sum, starting at odd index
`2*k+1`, with common ratio `a/b`. Normalization is deferred to the final sum. -/
private def horner (a b : ℤ) (k : ℕ) : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | n + 1 =>
    let (p, d) := horner a b (k + 1) n
    let odd : ℤ := 2 * k + 1
    (b * d + odd * a * p, odd * b * d)

private theorem horner_den_pos (a : ℤ) {b : ℤ} (hb : 0 < b) (k n : ℕ) :
    0 < (horner a b k n).2 := by
  induction n generalizing k with
  | zero => simp [horner]
  | succ n ih =>
    simp only [horner]
    exact mul_pos (mul_pos (by positivity) hb) (ih (k + 1))

private theorem horner_value (a : ℤ) {b : ℤ} (hb : 0 < b) (k n : ℕ) :
    ((horner a b k n).1 : ℝ) / (horner a b k n).2 =
    ∑ i ∈ range n, ((a : ℝ) / b) ^ i / (2 * ((k : ℝ) + i) + 1) := by
  induction n generalizing k with
  | zero => simp [horner]
  | succ n ih =>
    let r := horner a b (k + 1) n
    have hd : (r.2 : ℝ) ≠ 0 := by exact_mod_cast (horner_den_pos a hb (k+1) n).ne'
    have hbr : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
    have ho : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    rw [sum_range_succ']
    simp only [horner, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat,
      Int.cast_natCast, Nat.cast_zero, add_zero, pow_zero]
    change ((b : ℝ) * r.2 + (2 * k + 1) * a * r.1) / ((2 * k + 1) * b * r.2) = _
    calc
      _ = (a / (b : ℝ)) * ((r.1 : ℝ) / r.2) + 1 / (2 * k + 1) := by
        field_simp
        ring
      _ = _ := by
        dsimp only [r]
        rw [ih, mul_sum]
        congr 1
        apply sum_congr rfl
        intro i _
        push_cast
        rw [pow_succ]
        ring_nf

private def series (t : ℚ) (n : ℕ) : ℚ :=
  let r := horner (t.num ^ 2) ((t.den : ℤ) ^ 2) 0 n
  t * Rat.divInt r.1 r.2

private theorem series_value (t : ℚ) (n : ℕ) :
    (series t n : ℝ) = ∑ i ∈ range n, (t : ℝ) ^ (2*i+1) / (2*(i : ℝ)+1) := by
  have hb : (0 : ℤ) < (t.den : ℤ) ^ 2 := by
    have : (0 : ℤ) < (t.den : ℤ) := by exact_mod_cast t.den_pos
    positivity
  simp only [series, Rat.cast_mul, Rat.cast_divInt, horner_value _ hb, Nat.cast_zero,
    zero_add, Int.cast_pow, Int.cast_natCast]
  rw [← div_pow, ← Rat.cast_def, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [pow_succ (t : ℝ) (2*i), pow_mul]
  ring

private def nearLog (n : ℕ) (q : ℚ) : Box :=
  let t := (q - 1) / (q + 1)
  let s := 2 * series t n
  ⟨s, s + 2 * t ^ (2*n+1) / (1 - t^2)⟩

private theorem nearLog_sound (n : ℕ) {q : ℚ} (hq : 1 ≤ q) :
    Real.log (q : ℝ) ∈ nearLog n q := by
  let t : ℚ := (q - 1) / (q + 1)
  have ht : (t : ℝ) = ((q : ℝ) - 1) / ((q : ℝ) + 1) := by simp [t]
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : (0 : ℝ) < q + 1 := by linarith
  have h0 : (0 : ℝ) ≤ t := ht ▸ div_nonneg (by linarith) hp.le
  have h1 : (t : ℝ) < 1 := by rw [ht, div_lt_iff₀ hp]; linarith
  have heq : (1 + (t : ℝ)) / (1 - t) = q := by
    apply (div_eq_iff (by linarith : (1 : ℝ) - t ≠ 0)).2
    rw [ht]
    field_simp
    ring
  have hlo := Real.sum_range_le_log_div h0 h1 n
  have hhi := Real.log_div_le_sum_range_add h0 h1 n
  rw [heq, ← series_value t n] at hlo hhi
  change ((2 * series t n : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((2 * series t n + 2*t^(2*n+1)/(1-t^2) : ℚ) : ℝ)
  push_cast
  rw [mul_div_assoc]
  constructor <;> linarith

private def scaleExp (q : ℚ) : ℕ := (⌊q⌋₊).log2

private def largeLog (n : ℕ) (q : ℚ) : Box :=
  let k := scaleExp q
  let y := q / 2 ^ k
  let two := nearLog n 2
  let part := nearLog n y
  ⟨k * two.lo + part.lo, k * two.hi + part.hi⟩

private theorem largeLog_sound (n : ℕ) {q : ℚ} (hq : 1 ≤ q) :
    Real.log (q : ℝ) ∈ largeLog n q := by
  let k := scaleExp q
  let y := q / 2 ^ k
  have hf := (Nat.floor_pos.mpr hq).ne'
  have hk : (2:ℕ)^k ≤ ⌊q⌋₊ := (Nat.le_log2 hf).mp le_rfl
  have hk' : (2:ℚ)^k ≤ q :=
    (show (2:ℚ)^k ≤ (⌊q⌋₊ : ℚ) by exact_mod_cast hk).trans (Nat.floor_le (by linarith))
  have hy : 1 ≤ y := by dsimp [y]; rw [le_div_iff₀ (by positivity)]; simpa using hk'
  have hd := nearLog_sound n hy
  have ht := nearLog_sound n (show 1 ≤ (2:ℚ) by decide)
  have eqn : Real.log (q : ℝ) = k * Real.log 2 + Real.log (y : ℝ) := by
    have hqr : (0 : ℝ) < q := by exact_mod_cast (lt_of_lt_of_le (by decide : (0:ℚ)<1) hq)
    simp only [y, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    rw [Real.log_div hqr.ne' (pow_ne_zero k (by norm_num)), Real.log_pow]
    ring
  rw [eqn]
  change ((k * (nearLog n 2).lo + (nearLog n y).lo : ℚ) : ℝ) ≤ _ ∧
    _ ≤ ((k * (nearLog n 2).hi + (nearLog n y).hi : ℚ) : ℝ)
  push_cast
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left ht.1 (by positivity)) hd.1,
    add_le_add (mul_le_mul_of_nonneg_left ht.2 (by positivity)) hd.2⟩

private def pointLog (n : ℕ) (q : ℚ) : Box :=
  if 1 ≤ q then largeLog n q else
    let b := largeLog n q⁻¹
    ⟨-b.hi, -b.lo⟩

private theorem pointLog_sound (n : ℕ) {q : ℚ} (hq : 0 < q) :
    Real.log (q : ℝ) ∈ pointLog n q := by
  unfold pointLog
  split
  · exact largeLog_sound n ‹_›
  · have hr : 1 ≤ q⁻¹ := (one_le_inv₀ hq).mpr (le_of_not_ge ‹_›)
    have h := largeLog_sound n hr
    rw [Rat.cast_inv, Real.log_inv] at h
    change ((- (largeLog n q⁻¹).hi : ℚ) : ℝ) ≤ _ ∧ _ ≤ ((- (largeLog n q⁻¹).lo : ℚ) : ℝ)
    push_cast
    exact ⟨neg_le.mp h.2, le_neg.mp h.1⟩

/-- Evaluate log on a strictly positive box by monotonicity at its endpoints. -/
def logBox (prec : ℕ) (I : Box) : Option Box :=
  if 0 < I.lo then some ⟨(pointLog prec I.lo).lo, (pointLog prec I.hi).hi⟩ else none

theorem logBox_pos {prec : ℕ} {I J : Box} (h : logBox prec I = some J) : 0 < I.lo := by
  unfold logBox at h
  split at h
  · assumption
  · contradiction

theorem logBox_sound {prec : ℕ} {I J : Box} {x : ℝ} (hx : x ∈ I)
    (h : logBox prec I = some J) : Real.log x ∈ J := by
  unfold logBox at h
  split at h <;> simp_all only [Option.some.injEq, reduceCtorEq]
  subst J
  have hl : 0 < (I.lo : ℝ) := by exact_mod_cast ‹0 < I.lo›
  have hxp := hl.trans_le hx.1
  have hh : 0 < I.hi := by exact_mod_cast hxp.trans_le hx.2
  exact ⟨(pointLog_sound prec ‹0 < I.lo›).1.trans (Real.log_le_log hl hx.1),
    (Real.log_le_log hxp hx.2).trans (pointLog_sound prec hh).2⟩

end Legendre.P2.Interval
