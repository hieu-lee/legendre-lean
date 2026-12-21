import Legendre.P2.Smooth.Discharge.Wheel.Layer
import Legendre.P2.Smooth.RayWindow

namespace Legendre.P2.Smooth.Wheel

open Classical Filter Finset Greaves MeasureTheory Set
noncomputable section

theorem translateWeight_eq_overlap (X A : ℝ) {B : ℝ} (hB : 0 < B) (m : ℕ) :
    Window.translateWeight X A B m = layerWeight X A B m := by
  have hf : (fun x : ℝ => if x < (m : ℝ) ∧ (m : ℝ) ≤ x+A then (1 : ℝ) else 0) =
      (Set.Ico ((m : ℝ)-A) (m : ℝ)).indicator (fun _ => (1 : ℝ)) := by
    funext x
    have he : (x < (m : ℝ) ∧ (m : ℝ) ≤ x+A) ↔ x ∈ Set.Ico ((m : ℝ)-A) (m : ℝ) := by
      simp only [Set.mem_Ico, sub_le_iff_le_add]
      exact and_comm
    simp only [he, indicator]
  have hi : Set.Ioo ((m : ℝ)-A) (m : ℝ) ∩ Set.Ioo X (X+B) =
      Set.Ioo (max X ((m : ℝ)-A)) (min (X+B) (m : ℝ)) := by
    ext x
    simp only [mem_inter_iff, Set.mem_Ioo, max_lt_iff, lt_min_iff]
    tauto
  have hae : Set.Ico ((m : ℝ)-A) (m : ℝ) ∩ Set.Ioc X (X+B) =ᵐ[volume]
      Set.Ioo ((m : ℝ)-A) (m : ℝ) ∩ Set.Ioo X (X+B) :=
    Filter.EventuallyEqSet.inter Ioo_ae_eq_Ico.symm Ioo_ae_eq_Ioc.symm
  unfold Window.translateWeight layerWeight
  rw [hf, intervalIntegral.integral_of_le (by linarith),
    integral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
    Measure.restrict_congr_set hae, hi, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal']
  rw [max_comm]

theorem layerWeight_rescale (X A B y : ℝ) {q : ℝ} (hq : 0 < q) :
    layerWeight (X/q) (A/q) (B/q) (y/q) = layerWeight X A B y := by
  unfold layerWeight
  have he (s : ℝ) : max 0 (s/q) = max 0 s/q := by
    simpa only [zero_div] using max_div_div_right hq.le 0 s
  rw [← add_div, ← sub_div, min_div_div_right hq.le, max_div_div_right hq.le, ← sub_div,
    he, div_div_div_cancel_right₀ hq.ne']

/-- A block price bounds the survivors in any open real interval of
positive width using an integer block of ceiling length. -/
def IntegerBlockCaps (z : ℝ) (M : ℕ → ℕ) : Prop :=
  ∀ u k : ℕ, ((Finset.Ioc u (u+k)).filter fun p => Rough p z).card ≤ M k

theorem realSection_le {z : ℝ} {M : ℕ → ℕ} (hM : IntegerBlockCaps z M)
    {S : Finset ℕ} (hRough : ∀ p ∈ S, Rough p z) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (S.filter fun p : ℕ => a < (p : ℝ) ∧ (p : ℝ) < b).card ≤ M ⌈b-a⌉₊ := by
  have hf : ⌊b⌋₊ ≤ ⌊a⌋₊ + ⌈b-a⌉₊ := by
    have h₁ := Nat.lt_floor_add_one a
    have h₂ := Nat.le_ceil (b-a)
    have h : b < (((⌊a⌋₊+⌈b-a⌉₊+1 : ℕ)) : ℝ) := by push_cast; linarith
    exact Nat.le_of_lt_succ ((Nat.floor_lt (ha.trans hab)).mpr h)
  refine (card_le_card (t := (Finset.Ioc ⌊a⌋₊ (⌊a⌋₊+⌈b-a⌉₊)).filter
    (fun p => Rough p z)) ?_).trans (hM _ _)
  intro p hp
  obtain ⟨hS,hl,hr⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
    ⟨(Nat.floor_lt ha).mpr hl, ((Nat.le_floor_iff (ha.trans hab)).mpr hr.le).trans hf⟩,hRough p hS⟩

open Ray in
/-- A layer cap on integer quotient blocks bounds the actual translated
rough count in a square window. -/
theorem quotient_le_layerIntegral {R : Ray} (C : R.Certificate) {n q : ℕ}
    (hn : R.InSlab n) (hq : 0 < q) (hδ : R.delta ≤ 1/2)
    {M : ℕ → ℕ} (hM : IntegerBlockCaps (R.z n) M) (hMono : Monotone M) :
    let Y := R.shortLength n / q
    let T := R.shiftLength n / q
    R.quotient n q (fun p => I p (R.z n)) ≤
      ∫ θ in (0 : ℝ)..1, (M ⌈Y+T-2*T*θ⌉₊ : ℝ) := by
  classical
  let X : ℝ := (n : ℝ)^2
  let A := R.shortLength n
  let B := R.shiftLength n
  let Y := A/q
  let T := B/q
  have hq' : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hB : 0 < B := shiftLength_pos C hn
  have hT : 0 < T := div_pos hB hq'
  have hTY : T ≤ Y := by
    have hd : (R.delta : ℝ) ≤ 1/2 := by
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hδ
    apply div_le_div_of_nonneg_right _ hq'.le
    unfold A B shortLength shiftLength
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  let S : Finset ℕ := (Finset.Ioc (n^2/q) (((n+1)^2-1)/q)).filter fun p => Rough p (R.z n)
  have hsum : R.quotient n q (fun p => I p (R.z n)) =
      ∑ p ∈ S, layerWeight (X/q) Y T p := by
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
    apply sum_congr rfl
    intro p _
    rw [translateWeight_eq_overlap X A hB, ← layerWeight_rescale X A B _ hq']
    push_cast
    rw [mul_div_cancel_left₀ _ hq'.ne']
  rw [hsum]
  have hc : Antitone (fun θ : ℝ => (M ⌈Y+T-2*T*θ⌉₊ : ℝ)) := by
    intro x y hxy
    apply Nat.cast_le.mpr (hMono (Nat.ceil_mono _))
    linarith [mul_le_mul_of_nonneg_left hxy (show 0 ≤ 2*T by linarith)]
  have hi : IntervalIntegrable (fun θ : ℝ => (M ⌈Y+T-2*T*θ⌉₊ : ℝ)) volume 0 1 :=
    hc.intervalIntegrable
  change (∑ p ∈ S, layerWeight (X/q) Y T (p : ℝ)) ≤
    ∫ θ in (0 : ℝ)..1, (M ⌈Y+T-2*T*θ⌉₊ : ℝ)
  refine layerSum_le (X := X/q) S (fun p : ℕ => (p : ℝ)) hT hTY
    (fun w : ℝ => (M ⌈w⌉₊ : ℝ)) hi ?_
  intro θ hθ
  have hXa : 0 ≤ X/q+T*θ := by
    exact add_nonneg (div_nonneg (sq_nonneg _) hq'.le) (mul_nonneg hT.le hθ.1.le)
  have hLength : X/q+Y+T*(1-θ) - (X/q+T*θ) = Y+T-2*T*θ := by ring
  have hXY : X/q+T*θ ≤ X/q+Y+T*(1-θ) := by
    linarith only [hLength, hTY, mul_le_of_le_one_right hT.le hθ.2.le]
  apply Nat.cast_le.mpr
  rw [← hLength]
  exact realSection_le hM (fun p hp => (Finset.mem_filter.mp hp).2) hXa hXY

end
end Legendre.P2.Smooth.Wheel
