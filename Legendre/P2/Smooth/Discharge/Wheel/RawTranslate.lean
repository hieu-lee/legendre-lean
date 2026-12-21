import Legendre.P2.Smooth.Discharge.Wheel.Blocks

namespace Legendre.P2.Smooth.Wheel

open Classical Finset Greaves MeasureTheory
noncomputable section

private theorem ceil_block {a w : ℝ} (ha : 0 ≤ a) {m : ℕ}
    (h₁ : a < (m : ℝ)) (h₂ : (m : ℝ) ≤ a+w) :
    m ∈ Finset.Ioc ⌊a⌋₊ (⌊a⌋₊+⌈w⌉₊) := by
  refine Finset.mem_Ioc.mpr ⟨(Nat.floor_lt ha).mpr h₁, ?_⟩
  have hfloor := Nat.lt_floor_add_one a
  have hceil := Nat.le_ceil w
  have hlt : (m : ℝ) < ((⌊a⌋₊+⌈w⌉₊+1 : ℕ) : ℝ) := by
    push_cast
    linarith only [h₂,hfloor,hceil]
  exact Nat.le_of_lt_succ (Nat.cast_lt.mp hlt)

open Ray in
/-- The flat raw quote applies in each translate, with the original
right-closed convention. No ceiling-layer cost is paid in this branch. -/
theorem quotient_le_raw {R : Ray} (C : R.Certificate) {n q : ℕ}
    (hn : R.InSlab n) (hq : 0 < q) {price : ℝ}
    (hRaw : ∀ u : ℕ, (blockCount (R.z n) u ⌈R.shortLength n/q⌉₊ : ℝ) ≤ price) :
    R.quotient n q (fun p => I p (R.z n)) ≤ price := by
  let X : ℝ := (n : ℝ)^2
  let A := R.shortLength n
  let B := R.shiftLength n
  let S := (Finset.Ioc (n^2/q) (((n+1)^2-1)/q)).filter fun p => Rough p (R.z n)
  have hB : 0 < B := shiftLength_pos C hn
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hX : X ≤ X+B := by linarith
  let f (p : ℕ) (x : ℝ) : ℝ :=
    if x < (q*p : ℕ) ∧ (q*p : ℕ) ≤ x+A then 1 else 0
  have hi (p : ℕ) : IntervalIntegrable (f p) volume X (X+B) :=
    Window.translate_integrable X B A (q*p)
  have hsum : R.quotient n q (fun p => I p (R.z n)) =
      (∫ x in X..X+B, ∑ p ∈ S, f p x)/B := by
    unfold quotient average squareWindow
    have hwindow : Finset.Ioo (n^2) ((n+1)^2) = Finset.Ioc (n^2) ((n+1)^2-1) := by
      ext m
      simp only [Finset.mem_Ioo, Finset.mem_Ioc]
      have h : 0 < (n+1)^2 := by positivity
      omega
    rw [hwindow]
    simp only [mul_ite, mul_zero, ← sum_filter]
    have hTerm (m : ℕ) (hm : m ∈ (Finset.Ioc (n^2) ((n+1)^2-1)).filter (q ∣ ·)) :
        Window.translateWeight X A B m * I (m/q) (R.z n) =
          Window.translateWeight X A B (q*(m/q)) * I (m/q) (R.z n) := by
      rw [Nat.mul_comm q, Nat.div_mul_cancel (mem_filter.mp hm).2]
    rw [sum_congr rfl hTerm, Greaves.sum_multiples (n^2) ((n+1)^2-1) q hq
      (fun p => Window.translateWeight X A B (q*p) * I p (R.z n))]
    simp only [I, mul_ite, mul_one, mul_zero, ← sum_filter]
    calc
      _ = ∑ p ∈ S, (∫ x in X..X+B, f p x)/B := rfl
      _ = _ := by rw [intervalIntegral.integral_finsetSum (fun p _ => hi p), Finset.sum_div]
  rw [hsum, div_le_iff₀ hB]
  have hiSum : IntervalIntegrable (fun x => ∑ p ∈ S, f p x) volume X (X+B) := by
    have he : (fun x => ∑ p ∈ S, f p x) = ∑ p ∈ S, f p := by
      funext x
      exact (Finset.sum_apply x S f).symm
    rw [he]
    exact IntervalIntegrable.sum S (fun p _ => hi p)
  have hInt := intervalIntegral.integral_mono_on hX
    hiSum (intervalIntegrable_const (c := price)) (by
      intro x hx
      have hx₀ : 0 ≤ x := (sq_nonneg (n : ℝ)).trans hx.1
      let U := S.filter fun p => x < (q*p : ℕ) ∧ (q*p : ℕ) ≤ x+A
      calc
        _ = (U.card : ℝ) := by simp [U, f]
        _ ≤ (blockCount (R.z n) ⌊x/q⌋₊ ⌈A/q⌉₊ : ℝ) := by
          apply Nat.cast_le.mpr
          unfold blockCount
          apply card_le_card
          intro p hp
          obtain ⟨hpS,h₁,h₂⟩ := mem_filter.mp hp
          refine mem_filter.mpr ⟨?_,(mem_filter.mp hpS).2⟩
          apply ceil_block (div_nonneg hx₀ hq'.le)
          · apply (div_lt_iff₀ hq').mpr
            simpa only [Nat.cast_mul, mul_comm] using h₁
          · rw [← add_div]
            apply (le_div_iff₀ hq').mpr
            simpa only [Nat.cast_mul, mul_comm] using h₂
        _ ≤ price := hRaw _)
  simpa only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul, mul_comm] using hInt

end
end Legendre.P2.Smooth.Wheel
