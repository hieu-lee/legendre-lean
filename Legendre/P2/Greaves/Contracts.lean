-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Greaves/Contracts.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Greaves.Defs

/-! Type-check the requested interfaces before supplying their proofs.
The main modules below use these exact pointwise and support hypotheses. -/
namespace Legendre.P2.Greaves
noncomputable section
open scoped BigOperators

#check (∀ (P : Params) (_ : P.Admissible) (m : ℕ) (_ : 0 < m)
  (_ : (m : ℝ) < P.D^P.g) (_ : Rough m P.z),
  P.Hcorr m ≤ P.W * (if ArithmeticFunction.cardFactors m ≤ 2 then 1 else 0) : Prop)
#check (∀ (m : ℕ) (_ : 0 < m) (u v : ℝ) (_ : u ≤ v),
  I m u = I m v + ∑ p ∈ factorsBetween m u v, I (m/p) p : Prop)
#check (∀ (P : Params) (_ : P.Admissible) (m : ℕ) (_ : 0 < m),
  P.Hcorr m = P.Hstar m + P.diagonal m : Prop)
#check (∀ (P : Params) (v q : ℕ) (_ : 0 < v) (_ : P.z ≤ q) (K : ℝ) (_ : P.C q ≤ K)
  (c : ℝ) (_ : c ≤ P.cut q) (l : ℕ → ℝ) (_ : l 1 = 1)
  (_ : ∀ d, l d ≠ 0 → ∀ r ∈ d.primeFactors, (r : ℝ) < c),
  P.charge v q ≤ K * (∑ d ∈ v.divisors, l d)^2 +
    ∑ p ∈ factorsBetween v P.z (P.cut q), max 0 (P.w p - K * (1 + l p)^2) * I (v/p) q : Prop)
#check (∀ (P : Params) (_ : P.Admissible) (n : ℕ) (w : ℕ →₀ ℝ)
  (_ : ∀ m, 0 ≤ w m) (_ : ∀ m ∈ w.support, n^2 < m ∧ m < (n+1)^2)
  (_ : ∀ m ∈ w.support, (m : ℝ) < P.D^P.g)
  (_ : 0 < ∑ m ∈ w.support, w m * P.Hstar m),
  ∃ a : ℕ, n^2 < a ∧ a < (n+1)^2 ∧ ArithmeticFunction.cardFactors a ≤ 2 : Prop)
end
end Legendre.P2.Greaves
