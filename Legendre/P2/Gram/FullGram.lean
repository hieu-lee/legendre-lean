-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Proofs/G13/FullGram.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Gram.G2a
import Legendre.P2.Gram.LogLower
import Legendre.P2.Gram.EulerBounds
import Legendre.P2.Gram.GramPrefix
import Legendre.P2.Gram.ShortPrefix

/-! G2a, S1 SINGLETON (1). Combine the finite-prime approximation,
the certified Euler constants and the finite totient prefix.
All supports use the strict real radius. -/
noncomputable section
namespace Legendre.P2.Gram

theorem full_gram (R : ℝ) (h : 1 ≤ R) :
    let G := gram (gramSupport R R)
    Real.log R ≤ G ∧ G ≤ Real.log R + 1.48 ∧
      Real.log R + 1.332 - 12 * R ^ (-(1/3 : ℝ)) ≤ G := by
  let N := max 8000 ⌈R⌉₊
  have hN : R ≤ (N : ℝ) :=
    (Nat.le_ceil R).trans (by exact_mod_cast le_max_right 8000 ⌈R⌉₊)
  obtain ⟨hc, _, he⟩ := euler_bounds N (le_max_left _ _)
  have hlo := (abs_le.mp (full_gram_euler R h N hN)).1
  have hpos : 0 < R := zero_lt_one.trans_le h
  have herr := mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hpos.le (-(1/3 : ℝ)))
  exact ⟨full_gram_log_lower R h,
    extend_gram_prefix (fun n hn => (euler_bounds n hn).2.1) GramPrefix.gram_upper_2048 R h,
    by linarith only [hlo,herr,hc]⟩

end Legendre.P2.Gram
