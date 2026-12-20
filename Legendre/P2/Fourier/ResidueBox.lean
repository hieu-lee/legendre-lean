import Legendre.P2.Fourier.WeightedSeries

/-! Connect the weighted Fourier estimate to the signed progression
remainders on a finite dyadic box. -/

namespace Legendre.P2.Fourier

open Finset MeasureTheory
noncomputable section

theorem residue_box_le (r : FourierBox) {stride offset : ℕ} (hstride : 0 < stride)
    (a b : ℕ → ℝ) (X A B C θ L η x y a₀ b₀ : ℝ)
    (hX : 0 < X) (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) (hJ : 1 ≤ 4*A/B)
    (hu : r.u₀ = r.u₁/2) (hv : r.v₀ = r.v₁/2) (hN : 1 ≤ r.v₁)
    (hL : 1+Real.log r.v₁ ≤ L) (hη₀ : 0 ≤ η) (hx : 0 ≤ x) (hy₀ : 0 ≤ y)
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (ho : (offset : ℝ) ≤ r.u₁/2)
    (hI : r.left ⊆ lattice hstride offset r.u₁)
    (hD : ∀ w ∈ r.right, r.v₁/2 < (w : ℝ))
    (hη : ((lattice hstride offset r.u₁).card : ℝ) ≤ η*r.u₁)
    (hy : (r.right.card : ℝ) ≤ y*r.v₁)
    (ha : ∑ u ∈ r.left, (a u)^2 ≤ a₀^2*x*r.u₁)
    (hb : ∑ v ∈ r.right, (b v)^2 ≤ b₀^2*y*r.v₁) :
    |∑ u ∈ r.left, ∑ v ∈ r.right, a u*b v *
      residueError X A B (C*u*v) (-(C*u*v)*θ)| ≤
        integratedBoxPrice r.u₁ r.v₁ stride (X/C) (A/C) (B/C) L η x y a₀ b₀ := by
  let α (u : ℕ) : ℂ := ↑(a u)
  let β (v : ℕ) : ℂ := ↑(b v)
  have he : X/C+A/C = (X+A)/C := by ring
  have ha' : ∑ u ∈ r.left, ‖α u‖^2 ≤ a₀^2*x*r.u₁ := by
    simpa [α, Complex.norm_real, Real.norm_eq_abs] using ha
  have hb' : ∑ v ∈ r.right, ‖β v‖^2 ≤ b₀^2*y*r.v₁ := by
    simpa [β, Complex.norm_real, Real.norm_eq_abs] using hb
  have hA' : 0 ≤ A/C := div_nonneg hA hC.le
  have hB' : 0 < B/C := div_pos hB hC
  have hX' : 0 < X/C := div_pos hX hC
  have hH : 0 ≤ A/C+B/C := by positivity
  have hJ' : 1 ≤ 4*(A/C)/(B/C) := by
    rw [← mul_div_assoc, div_div_div_cancel_right₀ hC.ne']
    exact hJ
  have hL' : 0 ≤ L := by linarith [Real.log_nonneg hN]
  have h := fourierBox_majorant r hstride α β (X/C) (A/C+B/C) L η x y a₀ b₀
    hX' hH hN hL hη₀ hx hy₀ ha₀ hb₀ ho hI hD hη hy ha' hb'
  have hi := averaged_box_le r hstride α β (X/C) (A/C) (B/C) L η x y a₀ b₀ θ
    hX' hA' hB' hJ' hu hv hL' hη₀ hx hy₀ ha₀ hb₀ h
  rw [← Real.norm_eq_abs, ← Complex.norm_real, sum_residueError_eq_sawBox_avg r a b X A B C θ hC,
    norm_div, Complex.norm_real, Real.norm_of_nonneg hB'.le, ← he]
  exact hi

end
end Legendre.P2.Fourier
