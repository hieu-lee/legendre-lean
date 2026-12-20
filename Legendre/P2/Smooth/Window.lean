import Legendre.P2.Smooth.Arithmetic
import Legendre.P2.Greaves.Ledger
import Legendre.P2.Selberg.Shifts
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor

/-! The real translate average on the closed smoothed slab. -/

namespace Legendre.P2.Smooth.Window

open Filter Finset MeasureTheory Set
open scoped Topology
noncomputable section

private def primitive (x : ℝ) : ℝ := Int.fract x * (Int.fract x - 1) / 2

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

theorem bounded_integrable {f : ℝ → ℝ} (hf : Measurable f) {a b C : ℝ}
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

/-- The error in design A §3 is uniform in the progression and its offset. -/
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

private theorem fract_twice (x : ℝ) :
    Int.fract (2*x) - Int.fract x = Int.fract (x-1/2) - 1/2 := by
  have h₀ := Int.fract_nonneg x
  have h₁ := Int.fract_lt_one x
  unfold Int.fract at h₀ h₁ ⊢
  by_cases hx : x - (⌊x⌋ : ℝ) < 1/2
  · have ha : ⌊2*x⌋ = 2*⌊x⌋ := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    have hb : ⌊x-1/2⌋ = ⌊x⌋-1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    rw [ha, hb]
    push_cast
    ring
  · have hx := le_of_not_gt hx
    have ha : ⌊2*x⌋ = 2*⌊x⌋+1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    have hb : ⌊x-1/2⌋ = ⌊x⌋ := Int.floor_eq_iff.mpr (by constructor <;> linarith)
    rw [ha, hb]
    push_cast
    ring

private theorem residue_sub_double (X A B : ℝ) {d : ℝ} (hd : d ≠ 0) :
    residueError X A B d 0 - residueError X A B (2*d) 0 = residueError X A B (2*d) d := by
  have hp (x : ℝ) :
      Int.fract ((x-0)/d) - Int.fract ((x-0)/(2*d)) = Int.fract ((x-d)/(2*d)) - 1/2 := by
    have h := fract_twice (x/(2*d))
    rw [show 2*(x/(2*d)) = x/d by field_simp,
      show x/(2*d)-1/2 = (x-d)/(2*d) by field_simp] at h
    simpa only [sub_zero] using h
  unfold residueError
  rw [← sub_div, ← intervalIntegral.integral_sub (residue_integrable X A B d 0)
    (residue_integrable X A B (2*d) 0)]
  congr 1
  apply intervalIntegral.integral_congr
  intro x _
  linarith only [hp x, hp (x+A)]

/-- The normalized weight of an integer in the translates of the shorter interval. -/
def translateWeight (X A B : ℝ) (m : ℕ) : ℝ :=
  (∫ x in X..X+B, if x < (m : ℝ) ∧ (m : ℝ) ≤ x + A then (1 : ℝ) else 0) / B

theorem translateWeight_nonneg (X A : ℝ) {B : ℝ} (hB : 0 < B) (m : ℕ) :
    0 ≤ translateWeight X A B m := by
  unfold translateWeight
  apply div_nonneg _ hB.le
  exact intervalIntegral.integral_nonneg (by linarith) (fun x _ => by split <;> norm_num)

theorem translate_integrable (X B A : ℝ) (m : ℕ) :
    IntervalIntegrable (fun x => if x < (m : ℝ) ∧ (m : ℝ) ≤ x + A then (1 : ℝ) else 0)
      volume X (X+B) := by
  apply bounded_integrable (C := 1)
  · exact Measurable.ite ((measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_le measurable_const (measurable_id.add_const A))) measurable_const measurable_const
  · intro x
    split <;> norm_num

theorem translateWeight_le_one (X A : ℝ) {B : ℝ} (hB : 0 < B) (m : ℕ) :
    translateWeight X A B m ≤ 1 := by
  unfold translateWeight
  rw [div_le_iff₀ hB, one_mul]
  have h := intervalIntegral.integral_mono_on (by linarith : X ≤ X+B) (translate_integrable X B A m)
    (intervalIntegrable_const (c := (1 : ℝ))) (fun x _ => by split <;> norm_num)
  simpa using h

def shortLength (n : ℕ) : ℝ := (1 - (delta : ℝ)) * (2 * (n : ℝ))
def shiftLength (n : ℕ) : ℝ := (delta : ℝ) * (2 * (n : ℝ))

/-- Finitely supported window measure for the real translates in design A. -/
def window (n : ℕ) : ℕ →₀ ℝ :=
  ∑ m ∈ Finset.Ioo (n^2) ((n+1)^2),
    Finsupp.single m (translateWeight ((n : ℝ)^2) (shortLength n) (shiftLength n) m)

theorem window_apply (n m : ℕ) :
    window n m = if m ∈ Finset.Ioo (n^2) ((n+1)^2) then
      translateWeight ((n : ℝ)^2) (shortLength n) (shiftLength n) m else 0 := by
  classical
  simp only [window, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

/-- Any observable can be summed using the same weights or averaged over the
integer intervals with endpoints given by real floors. -/
theorem window_sum_eq_integral {n : ℕ} (hn : 0 < n) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Ioo (n^2) ((n+1)^2), window n m * f m =
      (∫ x in (n : ℝ)^2..(n : ℝ)^2 + shiftLength n,
        ∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x + shortLength n⌋₊, f m) / shiftLength n := by
  set X := (n : ℝ)^2
  set A := shortLength n
  set B := shiftLength n
  have hX : 0 ≤ X := by positivity
  have hA : 0 ≤ A := by dsimp [A, shortLength, delta]; positivity
  have hB : 0 ≤ B := by dsimp [B, shiftLength, delta]; positivity
  have hAB : A + B = 2 * (n : ℝ) := by dsimp [A, B, shortLength, shiftLength]; ring
  simp_rw [window_apply]
  calc
    _ = ∑ m ∈ Finset.Ioo (n^2) ((n+1)^2),
        (∫ x in X..X+B, if x < (m : ℝ) ∧ (m : ℝ) ≤ x+A then f m else 0) / B := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [ite_eq_left hm, translateWeight, div_mul_eq_mul_div, ← intervalIntegral.integral_mul_const]
      congr 2
      funext x
      split <;> simp_all
    _ = _ := by
      rw [← Finset.sum_div, ← intervalIntegral.integral_finsetSum]
      · congr 1
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (show X ≤ X+B by linarith)] at hx
        have hx₀ : 0 ≤ x := hX.trans hx.1
        have hxA : 0 ≤ x + A := by linarith
        dsimp only
        rw [← Finset.sum_filter]
        congr 1
        ext m
        simp only [Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ioc,
          Nat.floor_lt hx₀, Nat.le_floor_iff hxA]
        have hxHi : x + A < ((n+1 : ℕ) : ℝ)^2 := by
          push_cast
          nlinarith only [hx.2, hAB]
        constructor
        · exact And.right
        · intro hm
          have hlo : X < (m : ℝ) := hx.1.trans_lt hm.1
          exact ⟨⟨by exact_mod_cast (show (n : ℝ)^2 < (m : ℝ) from hlo),
            by exact_mod_cast hm.2.trans_lt hxHi⟩, hm⟩
      · intro m _
        convert (translate_integrable X B A m).mul_const (f m) using 1
        funext x
        split <;> simp_all

private theorem cast_floor_div (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    ((⌊x⌋₊ / m : ℕ) : ℝ) = (⌊x / (m : ℝ)⌋ : ℤ) := by
  rw [Int.floor_div_natCast, ← Int.natCast_floor_eq_floor hx, ← Int.natCast_ediv,
    Int.cast_natCast]

/-- Exact averaged multiple count in the strict square window. -/
theorem window_multiples {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ∑ m ∈ Finset.Ioo (n^2) ((n+1)^2), window n m * (if d ∣ m then 1 else 0) =
      shortLength n / d +
        residueError ((n : ℝ)^2) (shortLength n) (shiftLength n) d 0 := by
  set X := (n : ℝ)^2
  set A := shortLength n
  set B := shiftLength n
  have hA : 0 ≤ A := by dsimp [A, shortLength, delta]; positivity
  have hB : 0 < B := by dsimp [B, shiftLength, delta]; positivity
  have hab : X ≤ X+B := by linarith
  have he := residue_integrable X A B d 0
  rw [window_sum_eq_integral hn]
  change (∫ x in X..X+B, ∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x+A⌋₊, (if d ∣ m then 1 else 0 : ℝ)) / B = _
  have key : (∫ x in X..X+B, ∑ m ∈ Finset.Ioc ⌊x⌋₊ ⌊x+A⌋₊, (if d ∣ m then 1 else 0 : ℝ)) =
      ∫ x in X..X+B, A/d + (Int.fract ((x-0)/(d : ℝ)) - Int.fract ((x+A-0)/(d : ℝ))) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    have hx₀ : 0 ≤ x := (sq_nonneg _).trans hx.1
    have hxa : x ≤ x+A := by linarith
    have hs : ⌊x⌋₊ ≤ ⌊x+A⌋₊ := Nat.floor_mono hxa
    dsimp only
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Selberg.card_multiples _ _ _ hs, Nat.cast_sub (Nat.div_le_div_right hs),
      cast_floor_div _ (hx₀.trans hxa), cast_floor_div _ hx₀]
    simp only [sub_zero, Int.fract, add_div]
    ring
  rw [key, intervalIntegral.integral_add intervalIntegrable_const he, intervalIntegral.integral_const]
  unfold residueError
  simp only [add_sub_cancel_left, smul_eq_mul]
  field_simp

/-- Exact average for the labels that are odd multiples of the progression step. -/
theorem window_odd_multiples {n d : ℕ} (hn : 0 < n) (hd : 0 < d) :
    ∑ m ∈ Finset.Ioo (n^2) ((n+1)^2), window n m *
        (if d ∣ m ∧ ¬ (2*d) ∣ m then 1 else 0) =
      shortLength n / (2*d) +
        residueError ((n : ℝ)^2) (shortLength n) (shiftLength n) (2*d) d := by
  have he (m : ℕ) : (if d ∣ m ∧ ¬ (2*d) ∣ m then (1 : ℝ) else 0) =
      (if d ∣ m then 1 else 0) - (if 2*d ∣ m then 1 else 0) := by
    by_cases h : 2*d ∣ m
    · have h' := (dvd_mul_left d 2).trans h
      simp [h, h']
    · by_cases h' : d ∣ m <;> simp [h, h']
  simp_rw [he, mul_sub]
  rw [Finset.sum_sub_distrib, window_multiples hn hd, window_multiples hn (by positivity)]
  push_cast
  have hd' := (Nat.cast_pos.mpr hd : (0 : ℝ) < d).ne'
  have hm : shortLength n/(d : ℝ) - shortLength n/(2*(d : ℝ)) = shortLength n/(2*(d : ℝ)) := by
    field_simp [hd']
    ring
  have hr := residue_sub_double ((n : ℝ)^2) (shortLength n) (shiftLength n) hd'
  linarith only [hm, hr]

end
end Legendre.P2.Smooth.Window
