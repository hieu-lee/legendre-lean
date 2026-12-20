import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor

/-! The sawtooth primitive and `residueError`, copied from
`Legendre.P2.Smooth.Window`, where `primitive` is private and the imports are
heavier. Keep `residueError` textually identical to the Smooth definition. -/

namespace Legendre.P2.Moment

open Filter MeasureTheory Set
open scoped Topology
noncomputable section

def primitive (x : ℝ) : ℝ := Int.fract x * (Int.fract x - 1) / 2

private theorem primitive_bounds (x : ℝ) : -(1/8 : ℝ) ≤ primitive x ∧ primitive x ≤ 0 := by
  have h₀ := Int.fract_nonneg x
  have h₁ := (Int.fract_lt_one x).le
  unfold primitive
  constructor
  · nlinarith [sq_nonneg (Int.fract x - 1/2)]
  · exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h₀ (sub_nonpos.mpr h₁))
      (by norm_num)

private theorem continuous_primitive : Continuous primitive := by
  exact ContinuousOn.comp_fract''
    (f := fun x : ℝ => x * (x - 1) / 2) (by fun_prop) (by norm_num)

private theorem primitive_right (x : ℝ) :
    HasDerivWithinAt primitive (Int.fract x - 1/2) (Ioi x) x := by
  let f : ℝ → ℝ := fun t => (t - (⌊x⌋ : ℝ)) * (t - (⌊x⌋ : ℝ) - 1) / 2
  have h : HasDerivAt f (Int.fract x - 1/2) x := by
    unfold f
    convert (((hasDerivAt_id x).sub_const (⌊x⌋ : ℝ)).mul
      (((hasDerivAt_id x).sub_const (⌊x⌋ : ℝ)).sub_const 1)).div_const 2 using 1
    all_goals first | rfl | (simp only [Int.fract, id_eq]; ring)
  have he : primitive =ᶠ[𝓝[Ioi x] x] f := by
    have hfloor : ∀ᶠ y in 𝓝[Ioi x] x, ⌊y⌋ = ⌊x⌋ :=
      (tendsto_pure.mp (tendsto_floor_right_pure_floor x)).filter_mono
        (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
    filter_upwards [hfloor] with y hy
    simp [f, primitive, Int.fract, hy]
  exact h.hasDerivWithinAt.congr_of_eventuallyEq he (by rfl)

private theorem bounded_integrable {f : ℝ → ℝ} (hf : Measurable f) {a b C : ℝ}
    (h : ∀ x, |f x| ≤ C) : IntervalIntegrable f volume a b := by
  apply (intervalIntegrable_const (c := C)).mono_fun hf.aestronglyMeasurable
  filter_upwards with x
  simpa only [Real.norm_eq_abs] using (h x).trans (le_abs_self C)

private theorem centered_integrable (a b : ℝ) :
    IntervalIntegrable (fun x => Int.fract x - 1/2) volume a b := by
  apply bounded_integrable (C := 1/2) (Measurable.sub measurable_fract measurable_const)
  intro x
  change |Int.fract x - 1/2| ≤ 1/2
  rw [abs_le]
  constructor <;> linarith [Int.fract_nonneg x, Int.fract_lt_one x]

private theorem centered_integral (a b : ℝ) :
    (∫ x in a..b, Int.fract x - 1/2) = primitive b - primitive a :=
  intervalIntegral.integral_eq_sub_of_hasDeriv_right continuous_primitive.continuousOn
    (fun x _ => primitive_right x) (centered_integrable a b)

/-- Difference between averaged counts and the uniform length prediction for one progression.
The floor convention counts the right endpoint and omits the left endpoint. -/
def residueError (X A B m r : ℝ) : ℝ :=
  (∫ x in X..X+B, Int.fract ((x-r)/m) - Int.fract ((x+A-r)/m)) / B

private theorem residue_integrable (X A B m r : ℝ) :
    IntervalIntegrable (fun x => Int.fract ((x-r)/m) - Int.fract ((x+A-r)/m))
      volume X (X+B) := by
  apply bounded_integrable (C := 1) (by fun_prop)
  intro x
  rw [abs_le]
  constructor <;> linarith [Int.fract_nonneg ((x-r)/m), Int.fract_lt_one ((x-r)/m),
    Int.fract_nonneg ((x+A-r)/m), Int.fract_lt_one ((x+A-r)/m)]

/-- The averaged residue error is at most `min 1 (m/(4B))`, uniformly in the
progression offset `r` and the shift `A`. -/
theorem abs_residueError_le (X A r : ℝ) {B m : ℝ} (hB : 0 < B) (hm : 0 < m) :
    |residueError X A B m r| ≤ min 1 (m / (4 * B)) := by
  have hmeas (u : ℝ) : Measurable fun x : ℝ => Int.fract ((x-u)/m) :=
    measurable_fract.comp (by fun_prop)
  have hi (u : ℝ) : IntervalIntegrable (fun x => Int.fract ((x-u)/m) - 1/2)
      volume X (X+B) := by
    apply bounded_integrable (C := 1/2) ((hmeas u).sub measurable_const)
    intro x
    change |Int.fract ((x-u)/m) - 1/2| ≤ 1/2
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg ((x-u)/m), Int.fract_lt_one ((x-u)/m)]
  have he (u : ℝ) :
      (∫ x in X..X+B, Int.fract ((x-u)/m) - 1/2) =
        m * (primitive ((X+B-u)/m) - primitive ((X-u)/m)) := by
    simp only [sub_div, intervalIntegral.integral_comp_div_sub (f := fun x => Int.fract x - 1/2)
      hm.ne', centered_integral, smul_eq_mul]
  have hr : (fun x => Int.fract ((x-r)/m) - Int.fract ((x+A-r)/m)) =
      fun x => (Int.fract ((x-r)/m) - 1/2) - (Int.fract ((x-(r-A))/m) - 1/2) := by
    funext x
    rw [show x - (r - A) = x + A - r by ring]
    ring
  apply le_min
  · unfold residueError
    rw [abs_div, abs_of_pos hB, div_le_iff₀ hB, one_mul]
    have hab : X ≤ X + B := by linarith
    have hI := residue_integrable X A B m r
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    have hle := intervalIntegral.integral_mono_on hab hI.abs (intervalIntegrable_const (c := (1 : ℝ)))
      (fun x _ => by
        apply abs_le.mpr
        constructor <;> linarith [Int.fract_nonneg ((x-r)/m), Int.fract_lt_one ((x-r)/m),
          Int.fract_nonneg ((x+A-r)/m), Int.fract_lt_one ((x+A-r)/m)])
    simpa only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_one] using hle
  · unfold residueError
    rw [hr, intervalIntegral.integral_sub (hi r) (hi (r-A)), he, he,
      ← mul_sub, abs_div, abs_mul, abs_of_pos hm, abs_of_pos hB]
    have hb : |(primitive ((X+B-r)/m) - primitive ((X-r)/m)) -
        (primitive ((X+B-(r-A))/m) - primitive ((X-(r-A))/m))| ≤ 1/4 := by
      rw [abs_le]
      constructor <;> linarith [(primitive_bounds ((X+B-r)/m)).1,
        (primitive_bounds ((X+B-r)/m)).2, (primitive_bounds ((X-r)/m)).1,
        (primitive_bounds ((X-r)/m)).2, (primitive_bounds ((X+B-(r-A))/m)).1,
        (primitive_bounds ((X+B-(r-A))/m)).2, (primitive_bounds ((X-(r-A))/m)).1,
        (primitive_bounds ((X-(r-A))/m)).2]
    calc
      _ ≤ m * (1/4) / B :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hm.le) hB.le
      _ = _ := by ring

/-- Four endpoint values of the periodic primitive give the averaged residue error. -/
theorem residueError_eq_primitive (X A B : ℝ) {m : ℝ} (hm : 0 < m) :
    residueError X A B m 0 = m / B *
      (primitive ((X+B)/m) - primitive (X/m) -
        (primitive ((X+B+A)/m) - primitive ((X+A)/m))) := by
  have he (r : ℝ) :
      (∫ x in X..X+B, Int.fract ((x-r)/m) - 1/2) =
        m * (primitive ((X+B-r)/m) - primitive ((X-r)/m)) := by
    simp only [sub_div, intervalIntegral.integral_comp_div_sub (f := fun x => Int.fract x - 1/2)
      hm.ne', centered_integral, smul_eq_mul]
  have hi (r : ℝ) :
      IntervalIntegrable (fun x => Int.fract ((x-r)/m) - 1/2) volume X (X+B) := by
    apply bounded_integrable (C := 1/2) (by fun_prop)
    intro x
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg ((x-r)/m), Int.fract_lt_one ((x-r)/m)]
  unfold residueError
  rw [show (fun x : ℝ => Int.fract ((x-0)/m) - Int.fract ((x+A-0)/m)) =
      (fun x : ℝ => (Int.fract ((x-0)/m) - 1/2) - (Int.fract ((x-(-A))/m) - 1/2)) by
    ext x
    simp, intervalIntegral.integral_sub (hi 0) (hi (-A)), he, he]
  simp only [sub_zero, sub_neg_eq_add]
  ring

end
end Legendre.P2.Moment
