import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.PSeries

/-! The frequency weights for the integrated bilinear estimate. -/

namespace Legendre.P2.Fourier

open MeasureTheory Set
noncomputable section

private theorem tsum_le_integral_of_antitoneOn_Ioi {f : ℝ → ℝ}
    (ha : AntitoneOn f (Ioi 0)) (hi : IntegrableOn f (Ioi 0))
    (hn : ∀ t ∈ Ioi 0, 0 ≤ f t) :
    ∑' n : ℕ, f (↑(n+1 : ℕ) : ℝ) ≤ ∫ x in Ioi 0, f x := by
  refine tsum_le_of_sum_le' (setIntegral_nonneg measurableSet_Ioi hn) fun s => ?_
  let N := s.sup id + 1
  have hs : s ⊆ Finset.range N := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have ha' : AntitoneOn f (Ioc 0 (0 + (N : ℝ))) := ha.mono Ioc_subset_Ioi_self
  have hi' : IntegrableOn f (Icc 0 (0 + (N : ℝ))) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hi.mono_set Ioc_subset_Ioi_self
  calc
    _ ≤ ∑ n ∈ Finset.range N, f (↑(n+1 : ℕ) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => hn _ (mem_Ioi.mpr (by positivity)))
    _ ≤ ∫ x in (0:ℝ)..N, f x := by
      simpa only [zero_add] using ha'.sum_le_integral_of_integrableOn hi'
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
      exact setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Ioi hn)
        Ioc_subset_Ioi_self.eventuallySubset

/-- The constant and diagonal frequency sum, with the low- and high-frequency
cutoffs both retained. Here `J = 4*A/B` and `z = C*M*N/(π*B)`. -/
theorem tsum_frequency_zero_le {J z : ℝ} (hJ : 1 ≤ J) (hz : 0 < z) :
    ∑' n : ℕ, min (1/(↑(n+1 : ℕ) : ℝ))
      (min (J/z) (z/(↑(n+1 : ℕ) : ℝ)^2)) ≤ 2 + Real.log J := by
  let d := z/J
  let f (x : ℝ) := min (1/x) (min (J/z) (z/x^2))
  have hJ' : 0 < J := lt_of_lt_of_le zero_lt_one hJ
  have hd : 0 < d := div_pos hz hJ'
  have hdz : d ≤ z := div_le_self hz.le hJ
  have hc : ∀ x ∈ Ioc 0 d, f x = J/z := by
    intro x hx
    have hxd : x*J ≤ z := (le_div_iff₀ hJ').mp hx.2
    have hxz := hx.2.trans hdz
    have h₀ : J/z ≤ 1/x := (div_le_div_iff₀ hz hx.1).2 (by linarith)
    have h₁ : J/z ≤ z/x^2 := by
      apply (div_le_div_iff₀ hz (sq_pos_of_pos hx.1)).2
      nlinarith [mul_le_mul_of_nonneg_right hxd hx.1.le,
        mul_le_mul_of_nonneg_left hxz hz.le]
    change min (1/x) (min (J/z) (z/x^2)) = J/z
    rw [min_eq_left h₁, min_eq_right h₀]
  have hm : ∀ x ∈ Ioc d z, f x = 1/x := by
    intro x hx
    have hx' := hd.trans hx.1
    have hd' : z ≤ x*J := (div_le_iff₀ hJ').mp hx.1.le
    have h₀ : 1/x ≤ J/z := (div_le_div_iff₀ hx' hz).2 (by linarith)
    have h₁ : 1/x ≤ z/x^2 := (div_le_div_iff₀ hx' (sq_pos_of_pos hx')).2
      (by nlinarith [mul_le_mul_of_nonneg_left hx.2 hx'.le])
    exact min_eq_left (le_min h₀ h₁)
  have hh : ∀ x ∈ Ioi z, f x = z/x^2 := by
    intro x hx
    have hx' := hz.trans hx
    have h₀ : z/x^2 ≤ 1/x := (div_le_div_iff₀ (sq_pos_of_pos hx') hx').2
      (by nlinarith [mul_le_mul_of_nonneg_left hx.le hx'.le])
    have hxJ : x ≤ J*x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hJ hx'.le
    have h₁ : 1/x ≤ J/z := (div_le_div_iff₀ hx' hz).2 (by
      rw [one_mul]
      exact (mem_Ioi.mp hx).le.trans hxJ)
    change min (1/x) (min (J/z) (z/x^2)) = z/x^2
    rw [min_eq_right (h₀.trans h₁), min_eq_right h₀]
  have hanti : AntitoneOn f (Ioi 0) := by
    intro x hx y _ hxy
    exact min_le_min (one_div_le_one_div_of_le hx hxy)
      (min_le_min le_rfl (div_le_div_of_nonneg_left hz.le
        (sq_pos_of_pos hx) (pow_le_pow_left₀ hx.le hxy 2)))
  have hn (t : ℝ) (ht : t ∈ Ioi 0) : 0 ≤ f t :=
    le_min (one_div_nonneg.mpr (mem_Ioi.mp ht).le)
      (le_min (div_nonneg hJ'.le hz.le) (div_nonneg hz.le (sq_nonneg t)))
  have hi₀ : IntegrableOn f (Ioc 0 d) :=
    (intervalIntegrable_const (c := J/z)).1.congr_fun (fun x hx => (hc x hx).symm) measurableSet_Ioc
  have hi₁ : IntegrableOn f (Ioc d z) := by
    have hi : IntervalIntegrable (fun x : ℝ => 1/x) volume d z :=
      ContinuousOn.intervalIntegrable (by
        rw [uIcc_of_le hdz]
        exact continuousOn_const.div continuousOn_id (fun x hx => (hd.trans_le hx.1).ne'))
    exact hi.1.congr_fun (fun x hx => (hm x hx).symm) measurableSet_Ioc
  have hp : ∀ x ∈ Ioi z, z/x^2 = z*x^(-2 : ℝ) := by
    intro x hx
    rw [show (-2 : ℝ) = -(↑(2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (hz.trans hx).le, Real.rpow_natCast, div_eq_mul_inv]
  have hiPow : IntegrableOn (fun x : ℝ => z*x^(-2 : ℝ)) (Ioi z) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hz).const_mul z
  have hi₂ : IntegrableOn f (Ioi z) :=
    hiPow.congr_fun
      (fun x hx => (hp x hx).symm.trans (hh x hx).symm) measurableSet_Ioi
  have hunion : Ioc 0 d ∪ Ioc d z = Ioc 0 z := Ioc_union_Ioc_eq_Ioc hd.le hdz
  have hall : Ioc 0 z ∪ Ioi z = Ioi 0 := Ioc_union_Ioi_eq_Ioi hz.le
  have hi₀₁ : IntegrableOn f (Ioc 0 z) := hunion ▸ integrableOn_union.mpr ⟨hi₀, hi₁⟩
  have hi : IntegrableOn f (Ioi 0) := hall ▸ integrableOn_union.mpr ⟨hi₀₁, hi₂⟩
  have he₀ : ∫ x in Ioc (0:ℝ) d, f x = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioc hc, ← intervalIntegral.integral_of_le hd.le,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    dsimp [d]
    field_simp
  have he₁ : ∫ x in Ioc d z, f x = Real.log J := by
    rw [setIntegral_congr_fun measurableSet_Ioc hm, ← intervalIntegral.integral_of_le hdz,
      integral_one_div_of_pos hd hz, show z/d = J by dsimp [d]; field_simp]
  have he₂ : ∫ x in Ioi z, f x = 1 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun x hx => (hh x hx).trans (hp x hx)),
      integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hz]
    norm_num [Real.rpow_neg_one, hz.ne']
  refine (tsum_le_integral_of_antitoneOn_Ioi hanti hi hn).trans_eq ?_
  rw [← hall, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi₀₁ hi₂,
    ← hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hi₀ hi₁,
    he₀, he₁, he₂]
  ring

/-- The negative frequency power needs only the unsmoothed (k^{-3/2}) sum. -/
theorem tsum_frequency_negative_le :
    ∑' n : ℕ, (↑(n+1 : ℕ) : ℝ)^(-3/2 : ℝ) ≤ 3 := by
  let f (x : ℝ) := x^(-3/2 : ℝ)
  have hp : (-3/2 : ℝ) < -1 := by norm_num
  have ha : AntitoneOn f (Ici 1) := fun _ hx _ _ hxy =>
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by norm_num)
  have hi : IntegrableOn f (Ioi (1:ℝ)) :=
    integrableOn_Ioi_rpow_of_lt hp zero_lt_one
  have hn : ∀ x ∈ Ioi (1:ℝ), 0 ≤ f x := fun _ hx => Real.rpow_nonneg (zero_lt_one.trans hx).le _
  have hI : ∫ x in Ioi (1:ℝ), f x = 2 := by
    dsimp only [f]
    rw [integral_Ioi_rpow_of_lt hp zero_lt_one]
    norm_num [Real.one_rpow]
  have h : (∑' n : ℕ, f (↑(n+1+1 : ℕ) : ℝ)) ≤ ∫ x in Ioi (1:ℝ), f x := by
    simpa only [Nat.cast_one] using AntitoneOn.tsum_comp_add_le_integral (f := f) 1
      (by simpa only [Nat.cast_one] using ha)
      (by simpa only [Nat.cast_one] using hi)
      (by simpa only [Nat.cast_one] using hn)
  rw [hI] at h
  have hbase : Summable (fun n : ℕ => f (n : ℝ)) := Real.summable_nat_rpow.mpr hp
  have hs : Summable (fun n : ℕ => f (↑(n+1 : ℕ) : ℝ)) := by
    exact (summable_nat_add_iff (f := fun n : ℕ => f (n : ℝ)) 1).2 hbase
  have hf : f (↑(0+1 : ℕ) : ℝ) = 1 := by
    rw [show (↑(0+1 : ℕ) : ℝ) = 1 by norm_num]
    exact Real.one_rpow _
  calc
    _ = f (↑(0+1 : ℕ) : ℝ) + (∑' n : ℕ, f (↑(n+1+1 : ℕ) : ℝ)) := hs.tsum_eq_zero_add
    _ ≤ 1 + 2 := add_le_add hf.le h
    _ = 3 := by norm_num

/-- Omitting the low-frequency improvement still gives (16/3) times the
fourth root of the high-frequency cutoff. -/
theorem tsum_frequency_quarter_le {z : ℝ} (hz : 0 < z) :
    ∑' n : ℕ, min ((↑(n+1 : ℕ) : ℝ)^(-3/4 : ℝ)) (z*(↑(n+1 : ℕ) : ℝ)^(-7/4 : ℝ)) ≤
      (16/3)*z^(1/4 : ℝ) := by
  let f (x : ℝ) := min (x^(-3/4 : ℝ)) (z*x^(-7/4 : ℝ))
  have hxpow (x : ℝ) (hx : 0 < x) :
      x^(-3/4 : ℝ) = x * x^(-7/4 : ℝ) := by
    calc
      x^(-3/4 : ℝ) = x^(1 + -7/4 : ℝ) := by norm_num
      _ = x * x^(-7/4 : ℝ) := by rw [Real.rpow_add hx, Real.rpow_one]
  have he₀ (x : ℝ) (hx : x ∈ Ioc (0:ℝ) z) : f x = x^(-3/4 : ℝ) := by
    apply min_eq_left
    rw [hxpow x hx.1]
    exact mul_le_mul_of_nonneg_right hx.2 (Real.rpow_nonneg hx.1.le _)
  have he₁ (x : ℝ) (hx : x ∈ Ioi z) : f x = z*x^(-7/4 : ℝ) := by
    apply min_eq_right
    rw [hxpow x (hz.trans hx)]
    exact mul_le_mul_of_nonneg_right hx.le (Real.rpow_nonneg (hz.trans hx).le _)
  have hanti : AntitoneOn f (Ioi 0) := by
    intro x hx y _ hxy
    exact min_le_min (Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx hxy (by norm_num)) hz.le)
  have hn (t : ℝ) (ht : t ∈ Ioi 0) : 0 ≤ f t :=
    le_min (Real.rpow_nonneg ht.le _) (mul_nonneg hz.le (Real.rpow_nonneg ht.le _))
  have hi₀ : IntegrableOn f (Ioc 0 z) :=
    (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := z)
      (by norm_num : (-1 : ℝ) < -3/4)).1.congr_fun
      (fun x hx => (he₀ x hx).symm) measurableSet_Ioc
  have hiPow : IntegrableOn (fun x : ℝ => z*x^(-7/4 : ℝ)) (Ioi z) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-7/4 : ℝ) < -1) hz).const_mul z
  have hi₁ : IntegrableOn f (Ioi z) :=
    hiPow.congr_fun
      (fun x hx => (he₁ x hx).symm) measurableSet_Ioi
  have hi : IntegrableOn f (Ioi 0) :=
    Ioc_union_Ioi_eq_Ioi hz.le ▸ integrableOn_union.mpr ⟨hi₀, hi₁⟩
  refine (tsum_le_integral_of_antitoneOn_Ioi hanti hi hn).trans_eq ?_
  rw [← Ioc_union_Ioi_eq_Ioi hz.le, setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi hi₀ hi₁, setIntegral_congr_fun measurableSet_Ioc he₀,
    setIntegral_congr_fun measurableSet_Ioi he₁, ← intervalIntegral.integral_of_le hz.le,
    integral_rpow (Or.inl (by norm_num)), integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-7/4 : ℝ) < -1) hz]
  norm_num
  have he : z * z^(-3/4 : ℝ) = z^(1/4 : ℝ) := by
    conv_lhs => enter [1]; rw [← Real.rpow_one z]
    rw [← Real.rpow_add hz]
    norm_num
  linarith only [he, show z * (-z^(-3/4 : ℝ) / (-3/4)) =
    (4/3)*(z*z^(-3/4 : ℝ)) by ring]

end
end Legendre.P2.Fourier
