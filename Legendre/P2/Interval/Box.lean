-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Interval/Box.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.

import Mathlib.Basic.Real.Basic

/-! # Rational closed intervals for real certificate arithmetic

Blueprint §2, C0. The semantics allow empty intervals. Computation uses two
rationals, and the membership predicate is only used in soundness proofs.
-/

section

namespace Legendre.P2.Interval

structure Box where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

instance : Membership ℝ Box where
  mem I x := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

namespace Box

theorem mem_iff {x : ℝ} {I : Box} : x ∈ I ↔ (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) := Iff.rfl

def point (q : ℚ) : Box := ⟨q, q⟩

theorem point_sound (q : ℚ) : (q : ℝ) ∈ point q := ⟨le_rfl, le_rfl⟩

end Box
end Legendre.P2.Interval
