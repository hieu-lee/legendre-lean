-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Greaves/Defs.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic

/-!
# The finite Greaves weights

S1, WEIGHTS (3), (4a), and the minimum-prime correction preceding (6a).
S5, ASSEMBLY §1. The strict upper endpoints are real. Marks are distinct
prime divisors of the current integer. Division removes just one occurrence.
-/
namespace Legendre.P2.Greaves
noncomputable section
open scoped BigOperators
open Classical

def factorsBetween (m : ℕ) (u v : ℝ) : Finset ℕ :=
  m.primeFactors.filter fun p => u ≤ (p : ℝ) ∧ (p : ℝ) < v

def Rough (m : ℕ) (u : ℝ) : Prop := ∀ p ∈ m.primeFactors, u ≤ (p : ℝ)

def I (m : ℕ) (u : ℝ) : ℝ := if Rough m u then 1 else 0

structure Params where
  D : ℝ
  g : ℝ
  U : ℝ
  V : ℝ
  z : ℝ
  Z : ℝ

namespace Params
variable (P : Params)

def y : ℝ := P.D ^ P.U
def W : ℝ := P.U - P.V
def t (p : ℕ) : ℝ := Real.log p / Real.log P.D

/-- The middle branch is only queried on marks in [z,y). -/
def w (p : ℕ) : ℝ := min (P.t p - P.V) (min (9 * (P.U - 1/3) * (P.t p)^2) P.W)
def C (q : ℕ) : ℝ := P.W - P.w q
def cut (q : ℕ) : ℝ := max P.z (min (q : ℝ) (Real.sqrt (P.D / q)))

structure Admissible : Prop where
  one_lt_D : 1 < P.D
  V_pos : 0 < P.V
  V_lt_U : P.V < P.U
  third_lt_U : 1/3 < P.U
  g_eq : P.g = 2 * P.U + P.V
  balance : 2 * P.V + P.U = 1
  lower : P.D ^ P.V ≤ P.z
  z_le_Z : P.z ≤ P.Z
  Z_le_y : P.Z ≤ P.y
  cube_lt : P.Z ^ (3 : ℕ) < P.D

/-- The two debits for the outer mark q on the quotient v. -/
def charge (v q : ℕ) : ℝ :=
  P.C q * I v (P.cut q) +
    ∑ p ∈ factorsBetween v P.z (P.cut q), P.w p * I (v/p) q

def H (m : ℕ) : ℝ :=
  P.W * I m P.z - ∑ q ∈ factorsBetween m P.z P.y, P.charge (m/q) q

def bad (m : ℕ) : Prop := ∃ p ∈ factorsBetween m P.z P.y, p^2 ∣ m

def penalty (m : ℕ) : ℝ := if Rough m P.z ∧ P.bad m then P.w m.minFac else 0

def Hcorr (m : ℕ) : ℝ := P.H m - P.penalty m

/-- The ledger weight after dropping the nonnegative diagonal in (4a). -/
def Hstar (m : ℕ) : ℝ :=
  P.W * I m P.Z + (∑ p ∈ factorsBetween m P.z P.Z, P.w p * I (m/p) P.Z)
    - (∑ q ∈ factorsBetween m P.Z P.y, P.charge (m/q) q) - P.penalty m

def diagonal (m : ℕ) : ℝ :=
  ∑ p ∈ factorsBetween m P.z P.Z,
    if p^2 ∣ m then P.w p * I (m/p^2) p else 0

theorem W_pos (h : P.Admissible) : 0 < P.W := sub_pos.mpr h.V_lt_U

theorem w_le_W (p : ℕ) : P.w p ≤ P.W :=
  (min_le_right _ _).trans (min_le_right _ _)

theorem w_le_linear (p : ℕ) : P.w p ≤ P.t p - P.V := min_le_left _ _

theorem C_nonneg (p : ℕ) : 0 ≤ P.C p := sub_nonneg.mpr (P.w_le_W p)

theorem w_nonneg (h : P.Admissible) {p : ℕ} (hp : P.z ≤ p) : 0 ≤ P.w p := by
  have hD : 0 < P.D := lt_trans zero_lt_one h.one_lt_D
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hD P.V) (h.lower.trans hp)
  rw [Real.log_rpow hD] at hlog
  have hlin : P.V ≤ P.t p := (le_div_iff₀ (Real.log_pos h.one_lt_D)).mpr hlog
  exact le_min (sub_nonneg.mpr hlin) (le_min
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h.third_lt_U.le)) (sq_nonneg _))
    (P.W_pos h).le)

theorem cut_le {q : ℕ} (hz : P.z ≤ q) : P.cut q ≤ q :=
  max_le hz (min_le_left _ _)

theorem lt_cut_iff (_h : P.Admissible) {p q : ℕ} (hp : P.z ≤ p) (hq : 0 < q) :
    (p : ℝ) < P.cut q ↔ p < q ∧ (p : ℝ)^2*q < P.D := by
  simp only [cut, lt_max_iff, not_lt.mpr hp, false_or, lt_min_iff, Nat.cast_lt,
    Real.lt_sqrt (Nat.cast_nonneg p), lt_div_iff₀ (Nat.cast_pos.mpr hq : 0 < (q : ℝ))]

theorem cut_eq_of_lt_Z (h : P.Admissible) {q : ℕ} (hz : P.z ≤ q) (hq : (q : ℝ) < P.Z) :
    P.cut q = q := by
  have hpos := (Real.rpow_pos_of_pos (lt_trans zero_lt_one h.one_lt_D) P.V).trans_le
    (h.lower.trans hz)
  have hcube : (q : ℝ)^3 < P.D := lt_trans (by gcongr) h.cube_lt
  have hs : (q : ℝ) < Real.sqrt (P.D / q) :=
    (Real.lt_sqrt hpos.le).2 ((lt_div_iff₀ hpos).2 (by nlinarith only [hcube]))
  rw [cut, min_eq_left hs.le, max_eq_right hz]

end Params
end
end Legendre.P2.Greaves
