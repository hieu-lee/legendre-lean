-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Interval/Basic.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.

import Legendre.P2.Interval.Box
import Mathlib.Tactic.Inclusion.Extension.Interval
import Mathlib.Data.Dyadic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-! # Finite rational interval operations

Blueprint §2 C0 and §5. Multiplication and natural powers specialize the
same generic inclusion operators used by Mathlib's dyadic real extension.
The optional reciprocal and division certify the domain by endpoint tests.
-/

section

namespace Legendre.P2.Interval.Box

variable {I J K : Box} {x y : ℝ}

def add (I J : Box) : Box := ⟨I.lo + J.lo, I.hi + J.hi⟩

theorem add_sound (hx : x ∈ I) (hy : y ∈ J) : x + y ∈ add I J := by
  simpa only [mem_iff, add, Rat.cast_add] using
    And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

def sub (I J : Box) : Box := ⟨I.lo - J.hi, I.hi - J.lo⟩

theorem sub_sound (hx : x ∈ I) (hy : y ∈ J) : x - y ∈ sub I J := by
  simpa only [mem_iff, sub, Rat.cast_sub] using
    And.intro (sub_le_sub hx.1 hy.2) (sub_le_sub hx.2 hy.1)

/-- Embed a box in Mathlib's possibly unbounded interval type. -/
def asInterval (I : Box) : Inclusion.Interval ℚ := ⟨I.lo, I.hi⟩

/-- Extract finite endpoints. The operations below prove that both exist. -/
def endpoints (B : Inclusion.Interval ℚ) : Box :=
  ⟨B.lb.unbotD 0, B.ub.untopD 0⟩

private def finite (B : Inclusion.Interval ℚ) : Prop := B.lb ≠ ⊥ ∧ B.ub ≠ ⊤

private theorem mem_asInterval (hx : x ∈ I) :
    x ∈ (asInterval I).map (Rat.castOrderEmbedding (K := ℝ)) :=
  Inclusion.Interval.mem_map_Icc _ hx.1 hx.2

private theorem mem_endpoints {B : Inclusion.Interval ℚ}
    (h : x ∈ B.map (Rat.castOrderEmbedding (K := ℝ))) (hfin : finite B) :
    x ∈ endpoints B := by
  obtain ⟨l, u⟩ := B
  rcases l with _ | l
  · exact False.elim (hfin.1 rfl)
  rcases u with _ | u
  · exact False.elim (hfin.2 rfl)
  exact ⟨WithBot.coe_le_coe.mp h.1, WithTop.coe_le_coe.mp h.2⟩

def mul (I J : Box) : Box := endpoints ((asInterval I).mul (asInterval J))

theorem mul_sound (hx : x ∈ I) (hy : y ∈ J) : x * y ∈ mul I J := by
  apply mem_endpoints (Inclusion.Interval.mul_mem (Rat.castOrderEmbedding (K := ℝ))
    Rat.cast_zero Rat.cast_mul (mem_asInterval hx) (mem_asInterval hy))
  unfold Inclusion.Interval.mul
  split_ifs <;> constructor <;> exact fun h => nomatch h

def pow (I : Box) (n : ℕ) : Box := endpoints ((asInterval I).pow n)

theorem pow_sound (n : ℕ) (hx : x ∈ I) : x ^ n ∈ pow I n := by
  apply mem_endpoints (Inclusion.Interval.pow_mem (Rat.castOrderEmbedding (K := ℝ))
    Rat.cast_zero Rat.cast_one Rat.cast_neg (map_pow (Rat.castHom ℝ)) n (mem_asInterval hx))
  unfold Inclusion.Interval.pow
  split_ifs <;> constructor <;> exact fun h => nomatch h

/-- The reciprocal is defined when the entire input is strictly on one side of zero. -/
def inv (I : Box) : Option Box :=
  if 0 < I.lo ∨ I.hi < 0 then some ⟨I.hi⁻¹, I.lo⁻¹⟩ else none

theorem inv_sound (hx : x ∈ I) (h : inv I = some K) : x⁻¹ ∈ K := by
  unfold inv at h
  split at h
  next hsign =>
    cases h
    simp only [mem_iff, Rat.cast_inv]
    rcases hsign with hp | hn
    · have hp' : 0 < (I.lo : ℝ) := by exact_mod_cast hp
      exact ⟨inv_anti₀ (hp'.trans_le hx.1) hx.2, inv_anti₀ hp' hx.1⟩
    · have hn' : (I.hi : ℝ) < 0 := by exact_mod_cast hn
      simpa only [one_div] using And.intro (one_div_le_one_div_of_neg_of_le hn' hx.2)
        (one_div_le_one_div_of_neg_of_le (hx.2.trans_lt hn') hx.1)
  next => contradiction

def div (I J : Box) : Option Box := (inv J).map (mul I)

theorem div_sound (hx : x ∈ I) (hy : y ∈ J) (h : div I J = some K) : x / y ∈ K := by
  obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.mp h
  simpa only [div_eq_mul_inv] using mul_sound hx (inv_sound hy hB)

def zpow (I : Box) : ℤ → Option Box
  | .ofNat n => some (pow I n)
  | .negSucc n => inv (pow I (n + 1))

theorem zpow_sound {n : ℤ} (hx : x ∈ I) (h : zpow I n = some K) : x ^ n ∈ K := by
  cases n with
  | ofNat n =>
    cases h
    exact_mod_cast pow_sound n hx
  | negSucc n =>
    rw [zpow_negSucc]
    exact inv_sound (pow_sound (n + 1) hx) h

def lt (I J : Box) : Bool := decide (I.hi < J.lo)
def le (I J : Box) : Bool := decide (I.hi ≤ J.lo)

theorem lt_sound (hx : x ∈ I) (hy : y ∈ J) (h : lt I J = true) : x < y :=
  hx.2.trans_lt ((Rat.cast_lt.mpr (of_decide_eq_true h)).trans_le hy.1)

theorem le_sound (hx : x ∈ I) (hy : y ∈ J) (h : le I J = true) : x ≤ y :=
  hx.2.trans ((Rat.cast_le.mpr (of_decide_eq_true h)).trans hy.1)

/-- Round down to a multiple of 2⁻ᵖ using the dyadic conversion underlying
Mathlib's real inclusion extension. -/
def down (p : ℕ) (q : ℚ) : ℚ := (q.toDyadic p).toRat

def up (p : ℕ) (q : ℚ) : ℚ := -down p (-q)

theorem down_le (p : ℕ) (q : ℚ) : down p q ≤ q := Rat.toRat_toDyadic_le

theorem le_up (p : ℕ) (q : ℚ) : q ≤ up p q := by
  simpa [up] using neg_le_neg (down_le p (-q))

/-- Each directed rounding moves its endpoint by strictly less than one grid step. -/
theorem lt_down_add_step (p : ℕ) (q : ℚ) : q < down p q + (2 ^ p : ℚ)⁻¹ := by
  simpa [down, Dyadic.toRat_add, Dyadic.toRat_ofIntWithPrec_eq_mul_two_pow,
    zpow_neg, zpow_natCast] using (Rat.lt_toRat_toDyadic_add (x := q) (prec := (p : ℤ)))

theorem up_lt_add_step (p : ℕ) (q : ℚ) : up p q < q + (2 ^ p : ℚ)⁻¹ := by
  have h := lt_down_add_step p (-q)
  unfold up
  linarith

def round (p : ℕ) (I : Box) : Box := ⟨down p I.lo, up p I.hi⟩

theorem round_sound (p : ℕ) (hx : x ∈ I) : x ∈ round p I :=
  ⟨(Rat.cast_le.mpr (down_le p I.lo)).trans hx.1, hx.2.trans (Rat.cast_le.mpr (le_up p I.hi))⟩

end Legendre.P2.Interval.Box
