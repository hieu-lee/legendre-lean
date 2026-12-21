-- Adapted from the Greaves pointwise proof ported from legendre-almost-primes
-- (Apache-2.0), commit 712e9027e019827c8dfe6b7d5d3948885681399d.
-- License and contributors: third_party/legendre-almost-primes/.
import Legendre.P2.Greaves.Defs

namespace Legendre.P2.Greaves.Weighted

open Finset
noncomputable section

/-- The Greaves pointwise proof only uses these inequalities on the
chosen mark function. The ray selects its clipped linear weight. -/
structure Weighting (P : Params) where
  mark : ℕ → ℝ
  nonneg : ∀ p : ℕ, P.z ≤ p → 0 ≤ mark p
  le_W : ∀ p, mark p ≤ P.W
  le_linear : ∀ p, mark p ≤ P.t p-P.V

namespace Weighting

variable {P : Params} (A : Weighting P)

def deficit (q : ℕ) : ℝ := P.W-A.mark q

def charge (v q : ℕ) : ℝ :=
  A.deficit q * I v (P.cut q) +
    ∑ p ∈ factorsBetween v P.z (P.cut q), A.mark p * I (v/p) q

def H (m : ℕ) : ℝ :=
  P.W * I m P.z - ∑ q ∈ factorsBetween m P.z P.y, A.charge (m/q) q

def penalty (m : ℕ) : ℝ := by
  classical
  exact if Rough m P.z ∧ P.bad m then A.mark m.minFac else 0

def Hcorr (m : ℕ) : ℝ := A.H m-A.penalty m

def Hstar (m : ℕ) : ℝ :=
  P.W * I m P.Z + (∑ p ∈ factorsBetween m P.z P.Z, A.mark p * I (m/p) P.Z) -
    (∑ q ∈ factorsBetween m P.Z P.y, A.charge (m/q) q) - A.penalty m

def diagonal (m : ℕ) : ℝ :=
  ∑ p ∈ factorsBetween m P.z P.Z,
    if p^2 ∣ m then A.mark p * I (m/p^2) p else 0

theorem deficit_nonneg (p : ℕ) : 0 ≤ A.deficit p := sub_nonneg.mpr (A.le_W p)

end Weighting
end
end Legendre.P2.Greaves.Weighted
