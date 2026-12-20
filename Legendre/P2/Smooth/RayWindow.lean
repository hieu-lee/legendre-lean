import Legendre.P2.Smooth.RayLedger
import Legendre.P2.Final.Ranges

namespace Legendre.P2.Smooth.Ray

open Finset Greaves MeasureTheory
noncomputable section

variable {R : Ray}

theorem average_integral (C : R.Certificate) (n : ℕ) (f : ℕ → ℝ) :
    R.average n f =
      (∫ x in (n : ℝ)^2..(n : ℝ)^2+R.shiftLength n,
        ∑ m ∈ Ioc ⌊x⌋₊ ⌊x + R.shortLength n⌋₊, f m) / R.shiftLength n := by
  let X := (n : ℝ)^2
  let A := R.shortLength n
  let B := R.shiftLength n
  have hA : 0 ≤ A := shortLength_nonneg C n
  have hB : 0 ≤ B := shiftLength_nonneg C n
  have hAB : A+B = 2*(n : ℝ) := by unfold A B shortLength shiftLength; ring
  change (∑ m ∈ squareWindow n, Window.translateWeight X A B m * f m) = _
  calc
    _ = ∑ m ∈ squareWindow n,
        (∫ x in X..X+B, if x < (m : ℝ) ∧ (m : ℝ) ≤ x+A then f m else 0) / B := by
      apply sum_congr rfl
      intro m _
      rw [Window.translateWeight, div_mul_eq_mul_div, ← intervalIntegral.integral_mul_const]
      congr 2
      funext x
      split <;> simp_all
    _ = _ := by
      rw [← sum_div, ← intervalIntegral.integral_finsetSum]
      · congr 1
        apply intervalIntegral.integral_congr
        intro x hx
        rw [Set.uIcc_of_le (show X ≤ X+B by linarith)] at hx
        have hx0 : 0 ≤ x := (sq_nonneg _).trans hx.1
        have hxa : 0 ≤ x+R.shortLength n := by
          change 0 ≤ x+A
          linarith
        dsimp only
        rw [← sum_filter]
        congr 1
        ext m
        simp only [squareWindow, mem_filter, mem_Ioo, mem_Ioc, Nat.floor_lt hx0, Nat.le_floor_iff hxa]
        constructor
        · exact And.right
        · intro hm
          change x < (m : ℝ) ∧ (m : ℝ) ≤ x+A at hm
          have hm1 : (n : ℝ)^2 < m := hx.1.trans_lt hm.1
          have hm2 : (m : ℝ) < ((n : ℝ)+1)^2 := by
            have hx2 : x ≤ (n : ℝ)^2+B := hx.2
            nlinarith only [hx2, hAB,hm.2]
          exact ⟨⟨by exact_mod_cast hm1,by exact_mod_cast hm2⟩,hm⟩
      · intro m _
        convert (Window.translate_integrable X B A m).mul_const (f m) using 1
        funext x
        split <;> simp_all

private theorem cast_floor_div (x : ℝ) (hx : 0 ≤ x) (m : ℕ) :
    ((⌊x⌋₊ / m : ℕ) : ℝ) = (⌊x/(m : ℝ)⌋ : ℤ) := by
  rw [Int.floor_div_natCast, ← Int.natCast_floor_eq_floor hx, ← Int.natCast_ediv,
    Int.cast_natCast]

theorem average_multiples (C : R.Certificate) {n d : ℕ} (hn : R.InSlab n) :
    R.average n (fun m => if d ∣ m then 1 else 0) =
      R.shortLength n / d + Window.residueError ((n : ℝ)^2) (R.shortLength n) (R.shiftLength n) d 0 := by
  by_cases hd : d = 0
  · subst d
    have hzero : R.average n (fun m => if (0 : ℕ) ∣ m then 1 else 0) = 0 := by
      apply sum_eq_zero
      intro m hm
      have hm' : m ≠ 0 := ((Nat.zero_le _).trans_lt (mem_Ioo.mp hm).1).ne'
      simp [hm']
    rw [hzero]
    simp [Window.residueError]
  set X := (n : ℝ)^2
  set A := R.shortLength n
  set B := R.shiftLength n
  have hA : 0 ≤ A := shortLength_nonneg C n
  have hB : 0 < B := shiftLength_pos C hn
  have hxB : X ≤ X+B := by linarith
  have he : IntervalIntegrable (fun x => Int.fract (x/(d : ℝ)) - Int.fract ((x+A)/(d : ℝ)))
      volume X (X+B) := by
    apply Window.bounded_integrable (C := 1) (by fun_prop)
    intro x
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg (x/(d : ℝ)),Int.fract_lt_one (x/(d : ℝ)),
      Int.fract_nonneg ((x+A)/(d : ℝ)), Int.fract_lt_one ((x+A)/(d : ℝ))]
  rw [average_integral C]
  change (∫ x in X..X+B, ∑ m ∈ Ioc ⌊x⌋₊ ⌊x+A⌋₊, (if d ∣ m then 1 else 0 : ℝ)) / B = _
  have key : (∫ x in X..X+B, ∑ m ∈ Ioc ⌊x⌋₊ ⌊x+A⌋₊, (if d ∣ m then 1 else 0 : ℝ)) =
      ∫ x in X..X+B, A/d + (Int.fract (x/(d : ℝ)) - Int.fract ((x+A)/(d : ℝ))) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hxB] at hx
    have hx0 : 0 ≤ x := (sq_nonneg _).trans hx.1
    have hxa : x ≤ x+A := by linarith
    have hs := Nat.floor_mono hxa
    dsimp only
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, Selberg.card_multiples _ _ _ hs,
      Nat.cast_sub (Nat.div_le_div_right hs), cast_floor_div _ (hx0.trans hxa), cast_floor_div _ hx0]
    unfold Int.fract
    rw [add_div]
    ring
  rw [key, intervalIntegral.integral_add intervalIntegrable_const he, intervalIntegral.integral_const]
  unfold Window.residueError
  simp only [add_sub_cancel_left, sub_zero, smul_eq_mul]
  field_simp

private theorem value_expansion {D : Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ d ∉ D, f d = 0) {v : ℕ} (hv : v ≠ 0) :
    (∑ d ∈ v.divisors, f d)^2 =
      ∑ d ∈ D, ∑ e ∈ D, if Nat.lcm d e ∣ v then f d*f e else 0 := by
  have he : (∑ d ∈ v.divisors, f d) = ∑ d ∈ D with d ∣ v, f d := by
    symm
    apply sum_subset (fun d hd => Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,hv⟩)
    intro d hd hh
    exact hf d (fun hD => hh (mem_filter.mpr ⟨hD,(Nat.mem_divisors.mp hd).1⟩))
  rw [he, sq, sum_mul]
  simp_rw [mul_sum, sum_filter, ite_sum_zero, ← ite_and, Nat.lcm_dvd_iff]

theorem averageSquare (C : R.Certificate) : R.AverageSquareTransfer := by
  intro n q D f hn hq hf
  let F (v : ℕ) := (∑ d ∈ v.divisors, f d)^2
  have he : R.quotient n q F = ∑ d ∈ D, ∑ e ∈ D, f d*f e *
      R.average n (fun m => if q*Nat.lcm d e ∣ m then 1 else 0) := by
    unfold quotient average
    have hfilter :
        (∑ m ∈ squareWindow n, Window.translateWeight ((n : ℝ)^2) (R.shortLength n) (R.shiftLength n) m *
          (if q ∣ m then F (m/q) else 0)) =
          ∑ m ∈ squareWindow n with q ∣ m,
            Window.translateWeight ((n : ℝ)^2) (R.shortLength n) (R.shiftLength n) m * F (m/q) := by
      simp only [sum_filter, mul_ite, mul_zero]
    rw [hfilter]
    have hpoint (m : ℕ) (hm : m ∈ (squareWindow n).filter (q ∣ ·)) :
        (∑ d ∈ (m/q).divisors, f d)^2 =
          ∑ d ∈ D, ∑ e ∈ D, if Nat.lcm d e ∣ m/q then f d*f e else 0 := by
      have hwin := mem_Ioo.mp (mem_filter.mp hm).1
      have hv := Nat.div_pos (Nat.le_of_dvd (Nat.zero_le _ |>.trans_lt hwin.1) (mem_filter.mp hm).2) hq
      exact value_expansion hf hv.ne'
    calc
      _ = ∑ m ∈ (squareWindow n).filter (q ∣ ·), ∑ d ∈ D, ∑ e ∈ D,
            Window.translateWeight ((n : ℝ)^2) (R.shortLength n) (R.shiftLength n) m *
              (if Nat.lcm d e ∣ m/q then f d*f e else 0) := by
        apply sum_congr rfl
        intro m hm
        unfold F
        rw [hpoint m hm]
        simp_rw [mul_sum]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro d _
        rw [sum_comm]
        apply sum_congr rfl
        intro e _
        rw [sum_filter, mul_sum]
        apply sum_congr rfl
        intro m _
        by_cases hdiv : q ∣ m
        · have hd := Nat.dvd_div_iff_mul_dvd (a := d.lcm e) hdiv
          simp only [ite_eq_left hdiv, hd]
          split <;> ring
        · have hnot : ¬ q*d.lcm e ∣ m := fun hm => hdiv ((dvd_mul_right _ _).trans hm)
          simp only [ite_eq_right hdiv, ite_eq_right hnot, mul_zero]
  change R.quotient n q F = _
  rw [he]
  unfold nominalSquare signedSquareError
  simp_rw [average_multiples C hn, mul_add, sum_add_distrib, mul_sum]
  push_cast
  congr 1
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- Transfer the checked receipt and its eight analytic inputs to the shared range form. -/
theorem p2Range (C : R.Certificate) (hL : R.LinearGreavesInputs)
    (hG : R.CorrectionGramShellInputs) (hM : R.SignedPeriodicInputs)
    (hX : R.MixedMomentInputs) (hW : R.WheelLayerInputs)
    (hC : CenteredPrimeInputs) (hA : R.AnchorAbelInputs) (hGrant : R.PositiveRayInputs) :
    Final.P2Range R.lo R.hi :=
  fun n _ hlo hhi => p2_of_average C hL hG hM hX hW (averageSquare C) hC hA hGrant n ⟨hlo,hhi⟩

end
end Legendre.P2.Smooth.Ray
