-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Inputs.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic

/-! The prime-sum definitions used by the finite prime tables. Only the two
definitions are kept; the published Dusart estimate of the source file is not
used here. -/
namespace Legendre.P2

def primesLE (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter Nat.Prime

noncomputable def primeH (x : ℝ) : ℝ :=
  ∑ p ∈ primesLE ⌊x⌋₊, (p : ℝ)⁻¹

end Legendre.P2
