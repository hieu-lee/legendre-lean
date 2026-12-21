import Legendre.P2.Smooth.Discharge.DegreeWindow
import Legendre.P2.Smooth.Discharge.LinearGreaves
import Legendre.P2.Smooth.Discharge.WeightedPointwise

namespace Legendre.P2.Smooth.Ray

open Finset Greaves
noncomputable section

def checkLinearShape (R : Ray) : Bool :=
  decide (0 < R.V ∧ R.V < R.U ∧ 1/3 < R.U ∧ R.V ≤ R.a ∧ R.a ≤ R.b ∧
    R.b ≤ R.U ∧ 3*R.b < 1)

def linearParams (R : Ray) (n : ℕ) : Greaves.Params :=
  ⟨R.cut n 1, R.degree, R.U, R.V, R.z n, R.Z n⟩

variable {R : Ray}

private theorem linearParams_power (n : ℕ) (s : ℝ) :
    (linearParams R n).D ^ s = R.cut n s := by
  change Real.exp (R.ell n*1)^s = Real.exp (R.ell n*s)
  rw [mul_one, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]

theorem linearParams_y (n : ℕ) : (linearParams R n).y = R.y n :=
  linearParams_power n R.U

private theorem linearParams_W (n : ℕ) : (linearParams R n).W = (R.W : ℝ) := by
  simp only [linearParams,Params.W,W,Rat.cast_sub]

theorem linearParams_t (n p : ℕ) : (linearParams R n).t p = R.logCoordinate n p := by
  unfold linearParams Params.t logCoordinate cut
  simp only [mul_one,Real.log_exp]

theorem linearParams_admissible (C : R.Certificate) (hShape : R.checkLinearShape = true)
    {n : ℕ} (hn : R.InSlab n) : (linearParams R n).Admissible := by
  have hℓ := ell_pos C hn
  obtain ⟨hV,hVU,hU,hVa,hab,hbU,hb⟩ :=
    (show 0 < R.V ∧ R.V < R.U ∧ 1/3 < R.U ∧ R.V ≤ R.a ∧ R.a ≤ R.b ∧
      R.b ≤ R.U ∧ 3*R.b < 1 from of_decide_eq_true hShape)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change 1 < Real.exp (R.ell n*1)
    rw [mul_one,← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hℓ
  · change 0 < (R.V : ℝ)
    exact Rat.cast_pos.mpr hV
  · change (R.V : ℝ) < (R.U : ℝ)
    exact (Rat.cast_lt (K := ℝ)).mpr hVU
  · change (1 : ℝ)/3 < (R.U : ℝ)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).mpr hU
  · change (R.degree : ℝ) = 2*(R.U : ℝ)+(R.V : ℝ)
    unfold V U
    push_cast
    ring
  · change 2*(R.V : ℝ)+(R.U : ℝ)=1
    unfold V
    push_cast
    ring
  · change (linearParams R n).D^(R.V : ℝ) ≤ R.cut n R.a
    rw [linearParams_power]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hVa) hℓ.le)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hℓ.le)
  · change R.cut n R.b ≤ (linearParams R n).y
    rw [linearParams_y]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hbU) hℓ.le)
  · change Real.exp (R.ell n*(R.b : ℝ))^3 < Real.exp (R.ell n*1)
    rw [← Real.exp_nat_mul]
    apply Real.exp_lt_exp.mpr
    have hb' : (3 : ℝ)*(R.b : ℝ) < 1 := by exact_mod_cast hb
    convert mul_lt_mul_of_pos_left hb' hℓ using 1
    push_cast
    ring

private def rayWeights (R : Ray) (n : ℕ) (hℓ : 0 < R.ell n) (hVa : R.V ≤ R.a)
    (hVU : R.V < R.U) : Greaves.Weighted.Weighting (linearParams R n) where
  mark := R.linearWeight n
  nonneg := by
    intro p hp
    change Real.exp (R.ell n*(R.a : ℝ)) ≤ (p : ℝ) at hp
    have hp₀ := (Real.exp_pos _).trans_le hp
    have hx : (R.a : ℝ) ≤ R.logCoordinate n p := by
      unfold logCoordinate
      exact (le_div_iff₀ hℓ).mpr (by
        rw [mul_comm]
        exact (Real.le_log_iff_exp_le hp₀).mpr hp)
    have hVa' : (R.V : ℝ) ≤ R.a := by exact_mod_cast hVa
    have hVU' : (R.V : ℝ) ≤ R.U := by exact_mod_cast hVU.le
    exact le_min (by simpa only [W,Rat.cast_sub,sub_nonneg] using hVU') (sub_nonneg.mpr (hVa'.trans hx))
  le_W := fun p => (linearParams_W n).symm ▸ min_le_left _ _
  le_linear := fun p => (linearParams_t n p).symm ▸ min_le_right _ _

private theorem weighted_eq_ledger (n m : ℕ) (hℓ : 0 < R.ell n) (hVa : R.V ≤ R.a)
    (hVU : R.V < R.U) : (rayWeights R n hℓ hVa hVU).Hstar m = R.linearLedger n m := by
  have hz : (linearParams R n).z = R.z n := rfl
  have hZ : (linearParams R n).Z = R.Z n := rfl
  have hc (q : ℕ) : (linearParams R n).cut q = R.roughCut n q := rfl
  simp only [Greaves.Weighted.Weighting.Hstar,Greaves.Weighted.Weighting.charge,
    Greaves.Weighted.Weighting.deficit,Greaves.Weighted.Weighting.penalty,linearParams_W,linearParams_y,
    rayWeights,Params.bad,hz,hZ,hc,linearLedger,linearCharge,linearPenalty,deficit]
  congr 1
  congr 1
  rw [hz, linearParams_y]

/-- The generalized weighted Greaves identity includes the diagonal and
square correction for the actual clipped linear marks. -/
theorem linearLedgerBound_of_checks (C : R.Certificate)
    (hShape : R.checkLinearShape = true) (hSlack : 0 ≤ R.degreeSlack)
    (hDegree : R.checkDegreeWindow = true) : R.LinearLedgerBound := by
  intro n hn m hm
  have hs := linearParams_admissible C hShape hn
  have hm₀ := (Nat.zero_le _).trans_lt (Finset.mem_Ioo.mp hm).1
  have hm' := degreeWindow_of_check C hSlack hDegree hn hm₀ (Finset.mem_Ioo.mp hm).2
  obtain ⟨_,hVU,_,hVa,_,_,_⟩ :=
    (show 0 < R.V ∧ R.V < R.U ∧ 1/3 < R.U ∧ R.V ≤ R.a ∧ R.a ≤ R.b ∧
      R.b ≤ R.U ∧ 3*R.b < 1 from of_decide_eq_true hShape)
  let A := rayWeights R n (ell_pos C hn) hVa hVU
  rw [← weighted_eq_ledger n m (ell_pos C hn) hVa hVU, ← linearParams_W n]
  apply (Greaves.Weighted.hstar_le_hcorr A hs hm₀).trans
  by_cases hR : Rough m (linearParams R n).z
  · exact Greaves.Weighted.hcorr_le A hs hm₀ hm' hR
  · refine (Greaves.Weighted.hcorr_nonpos_of_not_rough A hs hR).trans ?_
    split <;> simp [(Params.W_pos _ hs).le]

theorem linearGreaves_of_checks (C : R.Certificate) (hShape : R.checkLinearShape = true)
    (hSlack : 0 ≤ R.degreeSlack) (hDegree : R.checkDegreeWindow = true) : R.LinearGreavesInputs := by
  have h : 0 < R.V ∧ R.V < R.U ∧ 1/3 < R.U ∧ R.V ≤ R.a ∧ R.a ≤ R.b ∧
      R.b ≤ R.U ∧ 3*R.b < 1 := of_decide_eq_true hShape
  exact linearGreaves_of_pointwise C h.2.2.2.2.1 (linearLedgerBound_of_checks C hShape hSlack hDegree)

end
end Legendre.P2.Smooth.Ray
