-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G13/EulerDefs.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! The finite Euler center, absolute moment, and elementary cube-root
identities for S1 SINGLETON (1). -/
noncomputable section
open Finset Real
namespace Legendre.P2.Gram.Euler

def κ (p : ℕ) : ℝ := ((p : ℝ) * (p-1))⁻¹
def root (x : ℝ) := x ^ (1/3 : ℝ)
def cterm (p : ℕ) := κ p * log p
def mterm (p : ℕ) := κ p * (root p + root ((p : ℝ)^2))
def primeSum (n : ℕ) := ∑ p ∈ Nat.primesLE n, cterm p
def primeProd (n : ℕ) := ∏ p ∈ Nat.primesLE n, (1 + mterm p)
def crem (n : ℕ) := (log ((n : ℝ)+1) + 2) / n
def mrem (n : ℕ) := 4 / root n

theorem root_cube {x : ℝ} (hx : 0 ≤ x) : root x ^ 3 = x := by
  rw [root, ← rpow_natCast, ← rpow_mul hx]
  norm_num

theorem root_square {x : ℝ} (hx : 0 ≤ x) : root (x^2) = (root x)^2 := by
  rw [root, root, ← rpow_natCast, ← rpow_natCast, ← rpow_mul hx, ← rpow_mul hx, mul_comm]

end Legendre.P2.Gram.Euler
