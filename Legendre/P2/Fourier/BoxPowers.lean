import Legendre.P2.Fourier.BoxMoment
import Legendre.P2.Fourier.BoxFrequency
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! Square roots of the four second-moment terms, with endpoint-uniform
bounds for the frequency majorant. -/

namespace Legendre.P2.Fourier

open Finset Set
noncomputable section

def powerBound (M N s X₀ X₁ L η x y A B : ℝ) (k : ℕ) : ℝ :=
  A*B * (Real.sqrt (x*η*y) * M * N^(1/2 : ℝ) +
    1.59 * Real.sqrt x * y * M^(1/2 : ℝ) * N +
    Real.sqrt (2/(Real.pi*s)) * Real.sqrt (x*y*L) *
      M^(3/2 : ℝ)*N^(3/2 : ℝ)*(k*X₀)^(-1/2 : ℝ) +
    Real.sqrt 8 * Real.sqrt x * y * M^(1/4 : ℝ)*N^(3/4 : ℝ)*(k*X₁)^(1/4 : ℝ))

private theorem powerBound_eq (M N s X L η x y A B : ℝ)
    (hM : 0 < M) (hN : 0 < N) (hs : 0 < s) (hX : 0 < X) (hL : 0 ≤ L)
    (hη : 0 ≤ η) (hx : 0 ≤ x) (hy : 0 ≤ y) (_hA : 0 ≤ A) (_hB : 0 ≤ B) :
    (A^2*x*M) * ((B^2*y*N) *
      (η*M + (y*N)*(5/2 + 8*Real.sqrt (X/(M*N))) +
        (2*L)*(M^2*N^2/(Real.pi*s*X)))) ≤ (powerBound M N s X X L η x y A B 1)^2 := by
  let d := Real.sqrt (x*η*y) * M * N^(1/2 : ℝ)
  let c := 1.59 * Real.sqrt x * y * M^(1/2 : ℝ) * N
  let h := Real.sqrt (2/(Real.pi*s)) * Real.sqrt (x*y*L) *
    M^(3/2 : ℝ)*N^(3/2 : ℝ)*X^(-1/2 : ℝ)
  let p := Real.sqrt 8 * Real.sqrt x * y * M^(1/4 : ℝ)*N^(3/4 : ℝ)*X^(1/4 : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have sq (u : ℝ) (hu : 0 < u) (v : ℝ) : (u^v)^2 = u^(2*v) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le, mul_comm]
    norm_num
  have hd₂ : d^2 = x*η*y*M^2*N := by
    dsimp [d]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq _ hN,
      show (2 : ℝ)*(1/2) = 1 by norm_num, Real.rpow_one]
  have hc₂ : (5/2)*x*y^2*M*N^2 ≤ c^2 := by
    dsimp [c]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hx, sq _ hM]
    norm_num
    nlinarith only [show 0 ≤ x*y^2*M*N^2 by positivity]
  have hh₂ : h^2 = x*y*M*N*(2*L)*(M^2*N^2/(Real.pi*s*X)) := by
    dsimp [h]
    simp only [mul_pow]
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), sq _ hM, sq _ hN, sq _ hX]
    norm_num [Real.rpow_neg_one]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hscale : M*N^2*Real.sqrt (X/(M*N)) =
      M^(1/2 : ℝ)*N^(3/2 : ℝ)*X^(1/2 : ℝ) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow]
    rw [Real.sq_sqrt (by positivity), sq _ hM, sq _ hN, sq _ hX]
    norm_num
    rw [← mul_div_assoc]
    exact (div_eq_iff (mul_pos hM hN).ne').2 (by ring)
  have hp₂ : p^2 = x*y*M*N*(y*N)*(8*Real.sqrt (X/(M*N))) := by
    dsimp [p]
    simp only [mul_pow]
    rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hx, sq _ hM, sq _ hN, sq _ hX]
    norm_num
    linear_combination (8*x*y^2) * hscale.symm
  have hab : 0 ≤ (A*B)^2 := sq_nonneg _
  have hsum : d^2+c^2+h^2+p^2 ≤ (d+c+h+p)^2 := by
    nlinarith [mul_nonneg hd hc, mul_nonneg hd hh, mul_nonneg hd hp,
      mul_nonneg hc hh, mul_nonneg hc hp, mul_nonneg hh hp]
  have hbound : powerBound M N s X X L η x y A B 1 = A*B*(d+c+h+p) := by
    simp only [powerBound, Nat.cast_one, one_mul, d, c, h, p]
  rw [hbound]
  rw [mul_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hab)
  calc
    _ = (A*B)^2*(d^2+(5/2)*x*y^2*M*N^2+h^2+p^2) := by
      rw [hd₂, hh₂, hp₂]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hc₂]) hab

/-- The four monomials of the single-frequency estimate persist under all
coefficient contractions used in the integrated floor wave. -/
theorem fourierBox_majorant (r : FourierBox) {s t : ℕ} (hs : 0 < s)
    (a b : ℕ → ℂ) (X H L η x y A B : ℝ)
    (hX : 0 < X) (_hH : 0 ≤ H) (hN : 1 ≤ r.v₁)
    (hL : 1+Real.log r.v₁ ≤ L) (hη₀ : 0 ≤ η) (hx : 0 ≤ x) (hy₀ : 0 ≤ y)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : (t : ℝ) ≤ r.u₁/2) (hI : r.left ⊆ lattice hs t r.u₁)
    (hJ : ∀ w ∈ r.right, r.v₁/2 < (w : ℝ))
    (hη : ((lattice hs t r.u₁).card : ℝ) ≤ η*r.u₁)
    (hy : (r.right.card : ℝ) ≤ y*r.v₁)
    (ha : ∑ u ∈ r.left, ‖a u‖^2 ≤ A^2*x*r.u₁)
    (hb : ∑ v ∈ r.right, ‖b v‖^2 ≤ B^2*y*r.v₁) :
    FrequencyMajorant r.left r.right (fun u => ‖a u‖) (fun v => ‖b v‖) X H
      (powerBound r.u₁ r.v₁ s X (X+H) L η x y A B) := by
  intro k hk Y hY α β hα hβ
  have hM := r.hu.trans_le r.u_order
  have hN' := r.hv.trans_le r.v_order
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hL' : 0 ≤ L := by linarith [Real.log_nonneg hN]
  have hY' := hX.trans_le hY.1
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hYk : 0 < (k : ℝ)*Y := mul_pos hk' hY'
  have hα' : ∑ u ∈ r.left, ‖α u‖^2 ≤ A^2*x*r.u₁ :=
    (sum_le_sum fun u hu => pow_le_pow_left₀ (norm_nonneg _) (hα u hu) 2).trans ha
  have hβ' : ∑ v ∈ r.right, ‖β v‖^2 ≤ B^2*y*r.v₁ :=
    (sum_le_sum fun v hv => pow_le_pow_left₀ (norm_nonneg _) (hβ v hv) 2).trans hb
  have h := dyadic_second_moment_le hs r.u₁ r.v₁ (k*Y) η x y A B r.left r.right α β
    hM hN hYk ht hI (fun w hw => ⟨hJ w hw, (r.v_mem w hw).2⟩) hη hy hα' hβ'
  have hR : 2*(1+Real.log r.v₁)*(r.u₁^2*r.v₁^2/(Real.pi*s*(k*Y))) ≤
      (2*L)*(r.u₁^2*r.v₁^2/(Real.pi*s*(k*Y))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num)) (by positivity)
  have hh := h.trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left
        (add_le_add_right hR (η*r.u₁+y*r.v₁*(5/2+8*Real.sqrt (k*Y/(r.u₁*r.v₁)))))
        (by positivity : 0 ≤ B^2*y*r.v₁))
      (by positivity : 0 ≤ A^2*x*r.u₁))
  have hpow := powerBound_eq r.u₁ r.v₁ s (k*Y) L η x y A B
    hM hN' hs' hYk hL' hη₀ hx hy₀ hA hB
  have hnorm : ‖singleSum r.left r.right α β (k*Y)‖ ≤
      powerBound r.u₁ r.v₁ s Y Y L η x y A B k := by
    apply (sq_le_sq₀ (norm_nonneg _) (by unfold powerBound; positivity)).mp
    simpa only [powerBound, Nat.cast_one, one_mul] using hh.trans hpow
  have hlow : ((k : ℝ)*Y)^(-1/2 : ℝ) ≤ ((k : ℝ)*X)^(-1/2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hk' hX)
      (mul_le_mul_of_nonneg_left hY.1 hk'.le) (by norm_num)
  have hhigh : ((k : ℝ)*Y)^(1/4 : ℝ) ≤ ((k : ℝ)*(X+H))^(1/4 : ℝ) :=
    Real.rpow_le_rpow hYk.le (mul_le_mul_of_nonneg_left hY.2 hk'.le) (by norm_num)
  apply hnorm.trans
  unfold powerBound
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hA hB)
  refine add_le_add (add_le_add_right ?_ _) ?_
  · exact mul_le_mul_of_nonneg_left hlow (by positivity)
  · exact mul_le_mul_of_nonneg_left hhigh (by positivity)

end
end Legendre.P2.Fourier
