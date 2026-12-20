import Legendre.P2.Smooth.Ray55.Ledger
import Legendre.P2.Smooth.Ray55.Endpoints

namespace Legendre.P2.Smooth.Ray55

open Finset Greaves MeasureTheory

noncomputable section

theorem average55_integral (n : ℕ) (f : ℕ → ℝ) :
    avg55 n f =
      (∫ x in (n : ℝ)^2..(n : ℝ)^2+B55 n,
        ∑ m ∈ Ioc ⌊x⌋₊ ⌊x + A55 n⌋₊, f m) / B55 n := by
  let X := (n : ℝ)^2
  let A := A55 n
  let B := B55 n
  have hA : 0 ≤ A := by unfold A A55 delta55; positivity
  have hB : 0 ≤ B := by unfold B B55 delta55; positivity
  have hAB : A+B = 2*(n : ℝ) := by unfold A B A55 B55; ring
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
        have hxa : 0 ≤ x+A55 n := by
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

theorem average55_multiples {n d : ℕ} (hn : InSlab n) :
    avg55 n (fun m => if d ∣ m then 1 else 0) =
      A55 n / d + Window.residueError ((n : ℝ)^2) (A55 n) (B55 n) d 0 := by
  by_cases hd : d = 0
  · subst d
    have hzero : avg55 n (fun m => if (0 : ℕ) ∣ m then 1 else 0) = 0 := by
      apply sum_eq_zero
      intro m hm
      have hm' : m ≠ 0 := ((Nat.zero_le _).trans_lt (mem_Ioo.mp hm).1).ne'
      simp [hm']
    rw [hzero]
    simp [Window.residueError]
  set X := (n : ℝ)^2
  set A := A55 n
  set B := B55 n
  have hA : 0 ≤ A := by unfold A A55 delta55; positivity
  have hn' : 0 < (n : ℝ) := by
    have hh : 877199251319 ≤ n := ((inSlab_iff n).mp hn).1
    exact_mod_cast (show 0 < n by omega)
  have hB : 0 < B := by unfold B B55 delta55; positivity
  have hxB : X ≤ X+B := by linarith
  have he : IntervalIntegrable (fun x => Int.fract (x/(d : ℝ)) - Int.fract ((x+A)/(d : ℝ)))
      volume X (X+B) := by
    apply Window.bounded_integrable (C := 1) (by fun_prop)
    intro x
    rw [abs_le]
    constructor <;> linarith [Int.fract_nonneg (x/(d : ℝ)),Int.fract_lt_one (x/(d : ℝ)),
      Int.fract_nonneg ((x+A)/(d : ℝ)), Int.fract_lt_one ((x+A)/(d : ℝ))]
  rw [average55_integral]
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

theorem averageSquare55 : AverageSquareTransfer := by
  intro n q D f hn hq hf
  let F (v : ℕ) := (∑ d ∈ v.divisors, f d)^2
  have he : quotient55 n q F = ∑ d ∈ D, ∑ e ∈ D, f d*f e *
      avg55 n (fun m => if q*Nat.lcm d e ∣ m then 1 else 0) := by
    unfold quotient55 avg55
    have hfilter :
        (∑ m ∈ squareWindow n, Window.translateWeight ((n : ℝ)^2) (A55 n) (B55 n) m *
          (if q ∣ m then F (m/q) else 0)) =
          ∑ m ∈ squareWindow n with q ∣ m,
            Window.translateWeight ((n : ℝ)^2) (A55 n) (B55 n) m * F (m/q) := by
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
            Window.translateWeight ((n : ℝ)^2) (A55 n) (B55 n) m *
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
  change quotient55 n q F = _
  rw [he]
  unfold nominalSquare signedSquareError
  simp_rw [average55_multiples hn, mul_add, sum_add_distrib, mul_sum]
  push_cast
  congr 1
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro e _
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The first seven-piece ray, under the lane estimates and the linear
Greaves and positive-supply transfers. -/
theorem p2_smooth5570 (hL : LinearGreavesInputs) (hG : CorrectionGramShellInputs)
    (hM : SignedPeriodicInputs) (hX : MixedMomentInputs) (hW : WheelLayerInputs)
    (hC : CenteredPrimeInputs) (hA : AnchorAbelInputs) (hGrant : PositiveRayInputs)
    (n : ℕ) (hn : InSlab n) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ ArithmeticFunction.cardFactors m ≤ 2 :=
  p2_smooth5570_of_average hL hG hM hX hW averageSquare55 hC hA hGrant n hn


end

end Legendre.P2.Smooth.Ray55
