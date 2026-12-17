import Legendre.Aggregate
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean

/-!
# Convert the aggregate divisor remainder into sawtooth sums

A single sign per cofactor divisor suffices. In particular these signs
do not depend on the outer prime, so the resulting coefficients separate.
-/

open Finset
namespace Legendre.LinearSieve
open Legendre.Rough

private theorem floor_count (a p d : ℕ) :
    (↑(a / (p*d)) : ℝ) = (a:ℝ)/(p*d:ℝ) - Int.fract ((a:ℝ)/(p*d:ℝ)) := by
  rw [Int.self_sub_fract, ← Nat.cast_mul, Int.floor_div_natCast, Int.floor_natCast,
    ← Int.natCast_ediv, Int.cast_natCast]

private theorem label_error (n p d : ℕ) (u : ℚ) :
    (u:ℝ) * (sift ∅ (n^2/(p*d)) ((n^2+2*n)/(p*d))).card - 2*n*((u:ℝ)/p)/d =
      u * (Int.fract ((n:ℝ)^2/(p*d:ℝ)) - 1/2) -
      u * (Int.fract (((n:ℝ)^2 + 2*n)/(p*d:ℝ)) - 1/2) := by
  have h : n^2/(p*d) ≤ (n^2+2*n)/(p*d) := Nat.div_le_div_right (by omega)
  simp only [sift,notMem_empty,false_implies,implies_true,filter_true,Nat.card_Ioc,
    Nat.cast_sub h,floor_count]
  push_cast
  ring

private theorem cast_sum {S : Finset ℕ} (f : ℕ → ℚ) :
    (↑(∑ i ∈ S, f i) : ℝ) = ∑ i ∈ S, (f i:ℝ) :=
  map_sum (Rat.castHom ℝ) f S

private theorem cofactor_error (n d : ℕ) (P : Finset ℕ) (w : ℕ → ℚ) :
    (↑(B n P w d ∅ - X n P w/d) : ℝ) =
      ∑ p ∈ P, ((w p:ℝ) * (Int.fract ((n:ℝ)^2/(p*d:ℝ)) - 1/2) -
        (w p:ℝ) * (Int.fract (((n:ℝ)^2+2*n)/(p*d:ℝ)) - 1/2)) := by
  unfold B X
  push_cast
  rw [cast_sum,cast_sum]
  push_cast
  rw [mul_sum,div_eq_mul_inv (∑ p ∈ P, 2 * (n:ℝ)*((w p:ℝ)/p)) (d:ℝ), sum_mul,← sum_sub_distrib]
  exact sum_congr rfl fun p _ => label_error n p d (w p)

/-- A signed decomposition of the entire absolute divisor remainder.
The same inner coefficients work simultaneously at both endpoints. -/
theorem aggregate_discrepancy (n D : ℕ) (P : Finset ℕ) (w : ℕ → ℚ) :
    ∃ β : ℕ → ℝ, (∀ d, |β d| ≤ 1) ∧
    (↑(∑ d ∈ Icc 1 D, |B n P w d ∅ - X n P w/d|) : ℝ) ≤
      |∑ p ∈ P, ∑ d ∈ Icc 1 D, ((w p:ℝ)*β d)*(Int.fract ((n:ℝ)^2/(p*d:ℝ))-1/2)| +
      |∑ p ∈ P, ∑ d ∈ Icc 1 D, ((w p:ℝ)*β d)*(Int.fract (((n:ℝ)^2+2*n)/(p*d:ℝ))-1/2)| := by
  let R (d : ℕ) : ℝ := ↑(B n P w d ∅ - X n P w/d)
  let β (d : ℕ) : ℝ := if 0 ≤ R d then 1 else -1
  refine ⟨β,fun d => by unfold β; split <;> norm_num,?_⟩
  have he (d : ℕ) : (↑|B n P w d ∅ - X n P w/d| : ℝ) = β d * R d := by
    rw [Rat.cast_abs]
    change |R d| = _
    unfold β
    split
    · rename_i h
      rw [abs_of_nonneg h,one_mul]
    · rename_i h
      rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]
  let Z (x : ℝ) := ∑ p ∈ P, ∑ d ∈ Icc 1 D,
    ((w p:ℝ)*β d)*(Int.fract (x/(p*d:ℝ))-1/2)
  have hc : (↑(∑ d ∈ Icc 1 D, |B n P w d ∅ - X n P w/d|) : ℝ) =
      Z ((n:ℝ)^2) - Z ((n:ℝ)^2 + 2*n) := by
    rw [cast_sum]
    unfold Z
    rw [sum_comm (s := P),sum_comm (s := P),← sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    change (↑|B n P w d ∅ - X n P w/d| : ℝ) = _
    rw [he,show R d = _ from cofactor_error n d P w,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun p _ => by ring
  rw [hc]
  exact (le_abs_self _).trans (abs_sub _ _)

end Legendre.LinearSieve
