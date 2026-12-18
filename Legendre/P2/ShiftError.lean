import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Floor errors summed over translates

Σ_{j<N} ⌊j/m⌋ = (N² − N·m + r(m − r))/(2m) with r = N mod m, so the number
of multiples of m summed over S translates (a+s, b+s] of one interval is
within m/4 of S·(b − a)/m, against up to S for the separate intervals.
-/

open Finset
namespace Legendre.P2.Shifts

/-- The exact sum of floors below N. -/
theorem floor_sum (m N : ℕ) (hm : 0 < m) :
    2 * (m:ℤ) * ∑ j ∈ range N, ((j / m : ℕ) : ℤ) - (N:ℤ)^2 + N * m
      = (N % m : ℕ) * ((m:ℤ) - (N % m : ℕ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add]
    have h1 := Nat.div_add_mod N m
    have h2 := Nat.div_add_mod (N+1) m
    have r1 := Nat.mod_lt N hm
    have r2 := Nat.mod_lt (N+1) hm
    set q := N / m
    set r := N % m
    set q' := (N+1) / m
    set r' := (N+1) % m
    have a : (m:ℤ) * ((q':ℤ) - q) = r + 1 - r' := by
      have e1 : (m:ℤ) * q + r = N := by exact_mod_cast h1
      have e2 : (m:ℤ) * q' + r' = N + 1 := by exact_mod_cast h2
      linarith
    have hm' : (0:ℤ) < m := by exact_mod_cast hm
    have r1' : (r:ℤ) < m := by exact_mod_cast r1
    have r2' : (r':ℤ) < m := by exact_mod_cast r2
    have b1 : (q:ℤ) ≤ q' := by
      by_contra hc
      have : (m:ℤ) * ((q':ℤ) - q) ≤ -m := by nlinarith
      have : (0:ℤ) ≤ r' := by positivity
      linarith
    have b2 : (q':ℤ) ≤ q + 1 := by
      by_contra hc
      have : (m:ℤ) * 2 ≤ (m:ℤ) * ((q':ℤ) - q) := by nlinarith
      have : (0:ℤ) ≤ r := by positivity
      linarith
    have e1 : (m:ℤ) * q + r = N := by exact_mod_cast h1
    rcases (show (q':ℤ) = q ∨ (q':ℤ) = q + 1 by omega) with hk | hk
    · rw [hk, sub_self, mul_zero] at a
      have hr : (r':ℤ) = r + 1 := by linarith
      rw [hr]
      simp only [Nat.cast_add, Nat.cast_one]
      linear_combination ih + 2 * e1
    · rw [hk, add_sub_cancel_left, mul_one] at a
      have hr : (r':ℤ) = 0 := by linarith
      have hmr : (m:ℤ) = r + 1 := by linarith
      rw [hr]
      simp only [Nat.cast_add, Nat.cast_one]
      linear_combination ih + 2 * e1 + (1 + (r:ℤ)) * hmr

/-- The remainder term of `floor_sum` lies in [0, m²/4]. -/
private theorem rem_bound (m N : ℕ) (hm : 0 < m) :
    0 ≤ ((N % m : ℕ) : ℤ) * ((m:ℤ) - (N % m : ℕ)) ∧
      4 * (((N % m : ℕ) : ℤ) * ((m:ℤ) - (N % m : ℕ))) ≤ (m:ℤ)^2 := by
  have h := Nat.mod_lt N hm
  have h' : ((N % m : ℕ) : ℤ) < m := by exact_mod_cast h
  constructor
  · exact mul_nonneg (by positivity) (by linarith)
  · nlinarith [sq_nonneg (2 * ((N % m : ℕ) : ℤ) - m)]

/-- S translates of one interval: the summed floor error for the modulus m is
at most m/4. -/
theorem shift_error (a b S m : ℕ) (hab : a ≤ b) (hm : 0 < m) :
    |((∑ s ∈ range S, ((b + s) / m - (a + s) / m : ℕ) : ℕ) : ℚ) - S * (b - a : ℕ) / m|
      ≤ m / 4 := by
  have hsplit : ∀ c, ∑ s ∈ range S, (((c + s) / m : ℕ) : ℤ) =
      ∑ j ∈ range (c + S), ((j / m : ℕ) : ℤ) - ∑ j ∈ range c, ((j / m : ℕ) : ℤ) := by
    intro c
    rw [sum_range_add]
    ring
  have hle : ∀ s, (a + s) / m ≤ (b + s) / m := fun s => Nat.div_le_div_right (by omega)
  have hsum : ((∑ s ∈ range S, ((b + s) / m - (a + s) / m : ℕ) : ℕ) : ℤ) =
      ∑ s ∈ range S, (((b + s) / m : ℕ) : ℤ) - ∑ s ∈ range S, (((a + s) / m : ℕ) : ℤ) := by
    push_cast [Nat.cast_sum, Nat.cast_sub (hle _)]
    rw [sum_sub_distrib]
  have fb := floor_sum m (b + S) hm
  have fb0 := floor_sum m b hm
  have fa := floor_sum m (a + S) hm
  have fa0 := floor_sum m a hm
  have e1 := rem_bound m (b + S) hm
  have e2 := rem_bound m b hm
  have e3 := rem_bound m (a + S) hm
  have e4 := rem_bound m a hm
  set T := ((∑ s ∈ range S, ((b + s) / m - (a + s) / m : ℕ) : ℕ) : ℤ) with hT
  set E₁ := ((((b + S) % m : ℕ) : ℤ) * ((m:ℤ) - ((b + S) % m : ℕ)))
  set E₂ := (((b % m : ℕ) : ℤ) * ((m:ℤ) - (b % m : ℕ)))
  set E₃ := ((((a + S) % m : ℕ) : ℤ) * ((m:ℤ) - ((a + S) % m : ℕ)))
  set E₄ := (((a % m : ℕ) : ℤ) * ((m:ℤ) - (a % m : ℕ)))
  have hX : 2 * (m:ℤ) * T - 2 * S * ((b:ℤ) - a) = E₁ - E₂ - E₃ + E₄ := by
    rw [hsum, hsplit b, hsplit a]
    rw [Nat.cast_add] at fb fa
    linear_combination fb - fb0 - fa + fa0
  have hb : -(m:ℤ)^2 ≤ 2 * (2 * (m:ℤ) * T - 2 * S * ((b:ℤ) - a)) ∧
      2 * (2 * (m:ℤ) * T - 2 * S * ((b:ℤ) - a)) ≤ (m:ℤ)^2 := by
    rw [hX]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  have hm' : (0:ℚ) < m := by exact_mod_cast hm
  have hbq : -(m:ℚ)^2 ≤ 2 * (2 * (m:ℚ) * T - 2 * S * ((b:ℚ) - a)) ∧
      2 * (2 * (m:ℚ) * T - 2 * S * ((b:ℚ) - a)) ≤ (m:ℚ)^2 := by
    exact_mod_cast hb
  have hTq : ((T:ℤ):ℚ) = ((∑ s ∈ range S, ((b + s) / m - (a + s) / m : ℕ) : ℕ) : ℚ) := by
    rw [hT]; push_cast; rfl
  rw [← hTq, Nat.cast_sub hab]
  have key : (T:ℚ) - S * ((b:ℚ) - a) / m = (2 * m * T - 2 * S * ((b:ℚ) - a)) / (2 * m) := by
    field_simp
  rw [key, abs_le]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith [hbq.1]
  · rw [div_le_iff₀ (by positivity)]; nlinarith [hbq.2]

end Legendre.P2.Shifts
