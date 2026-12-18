-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Vaaler/CriticalBound.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Finset.Card

/-! # The critical point count used in the Rolle argument of R4
If the set uses the entire degree budget, each listed root is simple. -/
namespace Legendre.P2.Vaaler

def CriticalBound (K : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ s : Finset ℝ, (∀ x ∈ Set.Ioo (0:ℝ) 1, deriv f x = 0 → x ∈ s) ∧
    s.card ≤ 2*K ∧ (s.card = 2*K → ∀ x ∈ s, deriv (deriv f) x ≠ 0)

end Legendre.P2.Vaaler
