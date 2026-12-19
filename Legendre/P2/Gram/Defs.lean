-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Skeleton/SieveSquare.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-! The Gram sum of Selberg's square over the squarefree d < R whose primes lie
below C. Only these two definitions are kept from the source file. -/
noncomputable section
open Finset
namespace Legendre.P2.Gram

open Classical in
def gramSupport (R C : ℝ) : Finset ℕ :=
  (Finset.range ⌈R⌉₊).filter fun d =>
    0 < d ∧ Squarefree d ∧ ∀ p : ℕ, p ∈ d.primeFactors → (p : ℝ) < C
def gram (S : Finset ℕ) : ℝ := ∑ d ∈ S, (Nat.totient d : ℝ)⁻¹

end Legendre.P2.Gram
