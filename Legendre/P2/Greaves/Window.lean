-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Greaves/Window.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Greaves.Pointwise
import Legendre.P2.Greaves.Buchstab

/-! # A positive weighted sum gives a witness in the original open window

Blueprint §2 A1 and V7, window_notes. The endpoint is needed only on the
integer support. A point that fails the pre-sieve cannot help the sum.
-/
namespace Legendre.P2.Greaves
open scoped BigOperators

theorem hstar_le (P : Params) (h : P.Admissible) {m : ℕ} (hm : 0 < m)
    (hend : (m : ℝ) < P.D ^ P.g) :
    P.Hstar m ≤ P.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0) := by
  apply (hstar_le_hcorr P h hm).trans
  by_cases hs : Rough m P.z
  · exact hcorr_le P h hm hend hs
  · apply (hcorr_nonpos_of_not_rough P h hs).trans
    split_ifs <;> simp [(P.W_pos h).le]

theorem exists_in_window (P : Params) (h : P.Admissible) (n : ℕ) (w : ℕ →₀ ℝ)
    (hnonneg : ∀ m, 0 ≤ w m)
    (hsupport : ∀ m ∈ w.support, n^2 < m ∧ m < (n+1)^2)
    (hend : ∀ m ∈ w.support, (m : ℝ) < P.D ^ P.g)
    (hpos : 0 < ∑ m ∈ w.support, w m * P.Hstar m) :
    ∃ a : ℕ, n^2 < a ∧ a < (n+1)^2 ∧ ArithmeticFunction.cardFactors a ≤ 2 := by
  by_contra hn
  apply hpos.not_ge
  apply Finset.sum_nonpos
  intro m hm
  obtain ⟨hl, hu⟩ := hsupport m hm
  have hx : ¬ ArithmeticFunction.cardFactors m ≤ 2 := fun hk => hn ⟨m, hl, hu, hk⟩
  apply mul_nonpos_of_nonneg_of_nonpos (hnonneg m)
  simpa [hx] using hstar_le P h (lt_of_le_of_lt (Nat.zero_le _) hl) (hend m hm)

end Legendre.P2.Greaves
