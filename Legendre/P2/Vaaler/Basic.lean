-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Vaaler/Basic.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-!
# Vaaler approximation of the sawtooth

Definitions from the statement of R4, *VAALER_PROOF*. Each summand indexed by
`j < K` groups the frequencies `j + 1` and `-(j + 1)`.
-/

noncomputable section
open Complex
namespace Legendre.P2.Vaaler

def weight (s : ℝ) : ℝ := Real.pi * s * (1-s) * Real.cot (Real.pi*s) + s

def coeff (K : ℕ) (k : ℤ) : ℂ :=
  -(weight (|(k:ℝ)| / ((K:ℝ)+1)) : ℂ) / (2 * (Real.pi:ℂ) * I * (k:ℂ))

def character (x : ℝ) : ℂ := Complex.exp ((2 * Real.pi * x : ℝ) * I)

def poly (K : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range K,
    (coeff K (↑(j+1 : ℕ)) * character (((j+1:ℕ):ℝ)*t) +
      coeff K (-(↑(j+1 : ℕ))) * character (-((j+1:ℕ):ℝ)*t))

def fejer (K : ℕ) (t : ℝ) : ℂ :=
  1 + ∑ j ∈ Finset.range K, (↑(1 - ((j+1:ℕ):ℝ) / ((K:ℝ)+1)) : ℂ) *
    (character (((j+1:ℕ):ℝ)*t) + character (-((j+1:ℕ):ℝ)*t))

def saw (t : ℝ) : ℝ := Int.fract t - 1/2

/- The two target statements, type-checked independently of their proofs. -/
section Statements
variable (K : ℕ) (k : ℤ)
#check (1 ≤ |(k:ℝ)| → |(k:ℝ)| ≤ (K:ℝ) → ‖coeff K k‖ ≤ 1 / (2 * Real.pi * |(k:ℝ)|))
#check (1 ≤ K → ∀ t : ℝ, ‖(saw t : ℂ) - poly K t‖ ≤ (fejer K t).re / (2 * ((K:ℝ)+1)))
end Statements

@[simp] theorem character_zero : character 0 = 1 := by simp [character]

theorem character_add (x y : ℝ) : character (x+y) = character x * character y := by
  simp [character, mul_add, add_mul, Complex.exp_add]

theorem character_neg (x : ℝ) : character (-x) = (starRingEnd ℂ) (character x) := by
  simp [character, ← Complex.exp_conj, map_ofNat]

@[simp] theorem character_intCast (m : ℤ) : character (m:ℝ) = 1 := by
  rw [character, Complex.exp_eq_one_iff]
  refine ⟨m, ?_⟩
  push_cast
  ring

end Legendre.P2.Vaaler
