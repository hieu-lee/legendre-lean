-- Ported and modified from legendre-almost-primes (Apache-2.0), lean/LegendreP2/Vaaler/ZeroCount.lean at commit
-- 712e9027e019827c8dfe6b7d5d3948885681399d,
-- https://github.com/bernkastel299792458/legendre-almost-primes. Changes: third_party/legendre-almost-primes/README.md.
import Legendre.P2.Vaaler.Symmetry
import Legendre.P2.Vaaler.CriticalBound
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-! # Critical point budget for a finite Fourier expansion
R4, pointwise error: clear the negative powers with the character of frequency K.
The degree bound counts multiplicity, so saturation forces every root to be simple.
-/
noncomputable section
open Complex Polynomial
namespace Legendre.P2.Vaaler

private theorem critical_of_polynomial {K : ℕ} {f : ℝ → ℝ} (p : Polynomial ℂ)
    (hp : p ≠ 0) (hdeg : p.natDegree ≤ 2*K)
    (h : ∀ x, p.eval (character x) = character x ^ K * ((deriv f x : ℝ) : ℂ)) :
    CriticalBound K f := by
  classical
  let S := {x : ℝ | x ∈ Set.Ioo (0:ℝ) 1 ∧ deriv f x = 0}
  have inj : Set.InjOn character S := character_injOn.mono (fun _ hx => hx.1)
  have maps : Set.MapsTo character S (p.roots.toFinset : Set ℂ) := by
    intro x hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hp).mpr
    simp [Polynomial.IsRoot, h, hx.2]
  have fin := Set.Finite.of_injOn maps inj (Finset.finite_toSet _)
  have hcard : fin.toFinset.card ≤ p.roots.toFinset.card :=
    Finset.card_le_card_of_injOn character (by simpa using maps) (by simpa using inj)
  have hc := Multiset.toFinset_card_le p.roots
  have hd := p.card_roots'
  refine ⟨fin.toFinset, fun x hx hz => fin.mem_toFinset.mpr ⟨hx,hz⟩,
    by omega, ?_⟩
  intro full x hx hflat
  have hz := (fin.mem_toFinset.mp hx).2
  have hc' : p.roots.Nodup := Multiset.toFinset_card_eq_card_iff_nodup.mp (by omega)
  have hdchar (t : ℝ) : HasDerivAt character (character t * (2 * (Real.pi:ℂ) * I)) t := by
    simpa using character_mode_deriv 1 t
  have hratio : (fun t => ((deriv f t : ℝ) : ℂ)) =
      fun t => p.eval (character t) / character t ^ K := by
    funext t
    rw [h, mul_div_cancel_left₀ _ (pow_ne_zero _ (character_ne_zero _))]
  have hdiff : DifferentiableAt ℝ (fun t => ((deriv f t : ℝ) : ℂ)) x := by
    rw [hratio]
    exact (((p.hasDerivAt _).comp x (hdchar x)).differentiableAt).div
      ((hdchar x).differentiableAt.pow _) (pow_ne_zero _ (character_ne_zero _))
  have hreal : DifferentiableAt ℝ (deriv f) x := by
    simpa [Function.comp_def] using Complex.differentiable_re.differentiableAt.comp x hdiff
  have dh := ((hdchar x).pow K).mul hreal.hasDerivAt.ofReal_comp
  have dz : HasDerivAt (fun t => p.eval (character t)) 0 x := by
    simpa [h, hz, hflat, Pi.mul_def, Pi.pow_def] using! dh
  have chain := (p.hasDerivAt _).comp x (hdchar x)
  have hprod := chain.unique dz
  have hdroot : p.derivative.eval (character x) = 0 := by
    simpa [character_ne_zero, Real.pi_ne_zero] using hprod
  have hmult := (Polynomial.one_lt_rootMultiplicity_iff_isRoot hp).mpr
    ⟨by simp [Polynomial.IsRoot,h,hz],hdroot⟩
  have cnt := Multiset.nodup_iff_count_le_one.mp hc' (character x)
  rw [Polynomial.count_roots] at cnt
  omega

/-- The sum of the nonconstant positive and negative Fourier modes. -/
def band (K : ℕ) (a b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ j ∈ Finset.range K, (a j * character (((j+1:ℕ):ℝ)*t) +
    b j * character (-((j+1:ℕ):ℝ)*t))

theorem critical_of_band {K : ℕ} {f : ℝ → ℝ} (a b : ℕ → ℂ)
    (h : ∀ t, ((deriv f t : ℝ) : ℂ) = 1 + band K a b t) : CriticalBound K f := by
  let term (j : ℕ) : Polynomial ℂ :=
    monomial (K+(j+1)) (a j) + monomial (K-(j+1)) (b j)
  let p : Polynomial ℂ := monomial K 1 + ∑ j ∈ Finset.range K, term j
  apply critical_of_polynomial p
  · have hc : p.coeff K = 1 := by
      simp only [p, coeff_add, coeff_monomial_same, finsetSum_coeff, add_eq_left]
      apply Finset.sum_eq_zero
      intro j hj
      have hj' := Finset.mem_range.mp hj
      simp [term, coeff_monomial, show K-(j+1) ≠ K by omega]
    intro h0
    simp [h0] at hc
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · exact (natDegree_monomial_le _).trans (by omega)
    · apply natDegree_sum_le_of_forall_le
      intro j hj
      have hj' := Finset.mem_range.mp hj
      apply (natDegree_add_le _ _).trans
      exact max_le ((natDegree_monomial_le _).trans (by omega))
        ((natDegree_monomial_le _).trans (by omega))
  · intro t
    simp only [p, eval_add, eval_monomial, one_mul, eval_finsetSum, h, band,
      mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j+1 ≤ K := Finset.mem_range.mp hj
    have hpos := character_nat_mul (j+1) t
    have hneg : character (-((j+1:ℕ):ℝ)*t) * character t ^ (j+1) = 1 := by
      rw [← hpos, ← character_add]
      convert character_zero using 1
      ring_nf
    have hsplit : character t ^ K =
        character t ^ (K-(j+1)) * character t ^ (j+1) := by
      rw [← pow_add, Nat.sub_add_cancel hj']
    simp only [term, eval_add, eval_monomial, pow_add, hpos]
    congr 1
    · ring
    · rw [hsplit]
      linear_combination -(b j * character t ^ (K-(j+1))) * hneg

end Legendre.P2.Vaaler
