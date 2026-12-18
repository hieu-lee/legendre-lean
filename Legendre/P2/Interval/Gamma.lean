-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Interval/Gamma.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Interval.Log
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! # Euler–Mascheroni enclosures

Blueprint §2, C1. Combine the harmonic number with an enclosure of log on
[n,n+1]. The exact analytic gap is log (1+1/n); the two parameters control
the harmonic index and log truncation independently. -/

namespace Legendre.P2.Interval

private def harmonicSum : ℕ → ℚ
  | 0 => 0
  | n + 1 => harmonicSum n + ((n + 1 : ℕ) : ℚ)⁻¹

private theorem harmonicSum_eq (n : ℕ) : harmonicSum n = harmonic n := by
  induction n with
  | zero => simp [harmonicSum]
  | succ n ih => rw [harmonicSum, ih, harmonic_succ]

private def gammaFromLog (n : ℕ) (J : Box) : Box :=
  let h := harmonicSum n
  ⟨h - J.hi, h - J.lo⟩

def gammaBox (index logTerms : ℕ) : Box :=
  let n := index + 1
  match logBox logTerms ⟨n, (n : ℚ) + 1⟩ with
  | some J => gammaFromLog n J
  | none => ⟨1 / 2, 2 / 3⟩

theorem gammaBox_sound (index logTerms : ℕ) :
    Real.eulerMascheroniConstant ∈ gammaBox index logTerms := by
  let n := index + 1
  let I : Box := ⟨n, (n : ℚ) + 1⟩
  have h₁ : (n : ℝ) ∈ I := by simp [I, Box.mem_iff]
  have h₂ : (n : ℝ) + 1 ∈ I := by simp [I, Box.mem_iff]
  change Real.eulerMascheroniConstant ∈ (match logBox logTerms I with
    | some J => gammaFromLog n J
    | none => ⟨1 / 2, 2 / 3⟩)
  split
  next J hj =>
    have hlow := (logBox_sound h₁ hj).1
    have hhigh := (logBox_sound h₂ hj).2
    have ha := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant n).le
    have hb := (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n).le
    rw [Real.eulerMascheroniSeq] at ha
    rw [Real.eulerMascheroniSeq', ite_eq_right (Nat.succ_ne_zero index)] at hb
    simpa only [Box.mem_iff, gammaFromLog, harmonicSum_eq, Rat.cast_sub] using
      And.intro ((sub_le_sub_left hhigh _).trans ha) (hb.trans (sub_le_sub_left hlow _))
  next =>
    simpa [Box.mem_iff] using And.intro Real.one_half_lt_eulerMascheroniConstant.le
      Real.eulerMascheroniConstant_lt_two_thirds.le

end Legendre.P2.Interval
