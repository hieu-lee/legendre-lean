import Legendre.P2.Tree.Euler

namespace Legendre.P2.Tree

variable {E O L U : ℝ → ℝ} (P : ProfileBounds E O L U)
variable (ps : List ℕ) (hp : ∀ p ∈ ps, 1 < p) {d : ℝ} (hd : 0 < d)
include P hp hd

theorem main_lower (hs : 2 ≤ d * density ps) :
    density ps * (1 - E (d * density ps)) ≤ mainValue E ps false d := by
  have h₁ := (euler_errors P ps hp d hd).1 hs
  have h₂ := rightSum_le (fun y => O (y - 1)) L 2 d hd.le ps hp hs P.lower_increment
  have h₃ := P.lower_price _ hs
  have h₄ : 0 ≤ L d := P.lower_nonneg _ (hs.trans (by
    simpa using mul_le_mul_of_nonneg_left (density_le_one ps hp) hd.le))
  apply (mul_le_mul_iff_right₀ hd).mp
  nlinarith only [h₁, h₂, h₃, h₄]

theorem main_upper_of_budget {Q : ℝ}
    (hQ : U (d * density ps) ≤ d * Q - d * density ps) :
    mainValue E ps true d ≤ Q := by
  have hs := mul_nonneg hd.le (density_pos ps hp).le
  have h₁ := (euler_errors P ps hp d hd).2 hs
  have h₂ := rightSum_le (upperCharge E) U 0 d hd.le ps hp hs P.upper_increment
  have h₃ : 0 ≤ U d := P.upper_nonneg _ hd.le
  exact (mul_le_mul_iff_right₀ hd).mp (by linarith)

theorem main_upper (hs : 1 ≤ d * density ps) :
    mainValue E ps true d ≤ density ps * (1 + O (d * density ps)) := by
  apply main_upper_of_budget P ps hp hd
  have hh := P.upper_price _ hs
  nlinarith only [hh]

open scoped BigOperators

/-- The weighted ledger lower price with the divisor discrepancies charged
at their individual moduli. The caller supplies the nominal mass h, which
already includes the factor of one half for odd labels. -/
theorem weighted_lower_price {α : Type*} (hsort : ps.Pairwise (· > ·))
    (hprime : ∀ p ∈ ps, p.Prime) (A : Finset α) (w : α → ℝ) (label : α → ℕ) (R : ℕ → ℝ)
    (hw : ∀ m ∈ A, 0 ≤ w m) {h : ℝ} (hh : 0 ≤ h)
    (hs : 2 ≤ d * density ps)
    (hmodel : ∀ t ∈ eulerTerms E ps false d, |count A w label t.2 - h / (t.2 : ℝ)| ≤ R t.2) :
    h * (density ps * (1 - E (d * density ps))) -
        ((eulerTerms E ps false d).map fun t => R t.2).sum ≤
      ∑ m ∈ A, w m * survival (divides (label m)) ps := by
  classical
  have hcount : value (eulerTerms E ps false d) (count A w label) ≤
      ∑ m ∈ A, w m * survival (divides (label m)) ps :=
    (weighted_bounds (tag := fun qs _ => 1 / density qs)
      (takeChild := fun qs _ t => 3 < t * density qs ∧ E (t * density qs - 1) < 1)
      ps hsort hprime d A w label hw).1
  have hdiff := (abs_le.mp (discrepancy _ _ _ _ hmodel)).1
  have hm := mul_le_mul_of_nonneg_left (main_lower P ps hp hd hs) hh
  unfold mainValue at hm
  linarith only [hcount, hdiff, hm]

/-- The same upper ledger bound accepts either the polygonal budget or the
sharper formula from the short-s budget. -/
theorem weighted_upper_price {α : Type*} (hsort : ps.Pairwise (· > ·))
    (hprime : ∀ p ∈ ps, p.Prime) (A : Finset α) (w : α → ℝ) (label : α → ℕ) (R : ℕ → ℝ)
    (hw : ∀ m ∈ A, 0 ≤ w m) {h : ℝ} (hh : 0 ≤ h)
    {Q : ℝ}
    (hQ : U (d * density ps) ≤ d * Q - d * density ps)
    (hmodel : ∀ t ∈ eulerTerms E ps true d, |count A w label t.2 - h / (t.2 : ℝ)| ≤ R t.2) :
    ∑ m ∈ A, w m * survival (divides (label m)) ps ≤
      h * Q + ((eulerTerms E ps true d).map fun t => R t.2).sum := by
  classical
  have hcount : ∑ m ∈ A, w m * survival (divides (label m)) ps ≤
      value (eulerTerms E ps true d) (count A w label) :=
    (weighted_bounds (tag := fun qs _ => 1 / density qs)
      (takeChild := fun qs _ t => 3 < t * density qs ∧ E (t * density qs - 1) < 1)
      ps hsort hprime d A w label hw).2
  have hdiff := (abs_le.mp (discrepancy _ _ _ _ hmodel)).2
  have hm := mul_le_mul_of_nonneg_left (main_upper_of_budget P ps hp hd hQ) hh
  unfold mainValue at hm
  linarith only [hcount, hdiff, hm]

end Legendre.P2.Tree
