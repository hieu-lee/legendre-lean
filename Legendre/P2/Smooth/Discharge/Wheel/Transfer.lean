import Legendre.P2.Smooth.Discharge.Wheel.RawTranslate
import Legendre.P2.Smooth.Discharge.Wheel.LogBins

namespace Legendre.P2.Smooth.Ray

open Greaves Ray55
noncomputable section

variable {R : Ray}

def wheelSlope (R : Ray) (i : ℕ) : ℝ := 1/2-(R.tau : ℝ)*R.edgeAt (i+1)
def wheelOffset (R : Ray) : ℝ := Real.log (2*(1-(R.delta : ℝ)))

def wheelLogMin (R : Ray) (n i : ℕ) : ℝ := R.wheelOffset+R.wheelSlope i*logSquare n

/-- A layered density quote, valid at and above its logarithmic threshold.
The integrand bounds integer blocks, so the quote also accounts for the
geometric envelope on translated real intervals. -/
def LayerDensityQuotes (R : Ray) (M : ℕ → ℕ) (W : ℕ → ℝ) : Prop :=
  ∀ n q j, R.InSlab n → 0 < q → 0 < j → j ≤ Wheel.lastBin →
    Real.exp ((j : ℝ)/64) ≤ R.shortLength n/q →
    (∀ u : ℕ, (Wheel.blockCount (R.z n) u ⌈R.shortLength n/q⌉₊ : ℝ) ≤
      R.shortLength n/q*W j) ∨
      (∫ θ in (0 : ℝ)..1, (M ⌈R.shortLength n/q+R.shiftLength n/q-
        2*(R.shiftLength n/q)*θ⌉₊ : ℝ)) ≤ R.shortLength n/q*W j

/-- Arithmetic readout of a wheel row. The simple bound uses the first
quote, capped at saturation. The coupled bound uses its directed lower
offset and checks every intervening bin and the saturation tail. -/
def WheelRowPrices (R : Ray) (W : ℕ → ℝ) : Prop :=
  ∀ i r lo hi, R.InRow i r → r.method = .wheel lo hi →
    let s := R.wheelSlope i
    let c := R.wheelOffset
    0 < s ∧ 0 < lo ∧ (lo : ℝ) ≤ 64*(c+s*R.lo) ∧ 64*(c+s*R.hi) < (hi : ℝ) ∧
    (R.upperEll*W (min lo Wheel.lastBin) ≤ scaled r.heights.wheel ∨
      ∃ offset : ℝ, offset ≤ c ∧
        (∀ j : ℕ, lo ≤ j → j < hi → j < Wheel.lastBin →
          (R.tau : ℝ)*(((j+1 : ℕ) : ℝ)/64-offset)/s*W j ≤ scaled r.heights.wheel) ∧
        (Wheel.lastBin < hi → R.upperEll*W Wheel.lastBin ≤ scaled r.heights.wheel))

private theorem minLength_le (C : R.Certificate) {n i q : ℕ}
    (hn : R.InSlab n) (hq : R.InPrimeCell n i q) :
    Real.exp (R.wheelLogMin n i) ≤ R.shortLength n/q := by
  obtain ⟨hqp,_,hqu⟩ := mem_primesIn.mp hq
  have hq₀ : (0 : ℝ) < q := Nat.cast_pos.mpr hqp.pos
  have hn₀ : (0 : ℝ) < n := Nat.cast_pos.mpr (n_pos C hn)
  have hδ : 0 < 1-(R.delta : ℝ) := sub_pos.mpr (by exact_mod_cast C.delta_lt_one)
  have hexp : Real.exp (logSquare n/2) = (n : ℝ) := by
    unfold logSquare
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    rw [show (2 : ℝ)*Real.log (n : ℝ)/2 = Real.log (n : ℝ) by ring, Real.exp_log hn₀]
  have harg : R.wheelSlope i * logSquare n =
      logSquare n/2 - R.ell n*R.edgeAt (i+1) := by
    unfold wheelSlope ell
    ring
  unfold wheelLogMin wheelOffset shortLength
  rw [harg,Real.exp_add,Real.exp_log (mul_pos (by norm_num) hδ),Real.exp_sub,hexp,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) hq₀ hqu.le

theorem wheelLayer_of_quotes (C : R.Certificate) (hδ : R.delta ≤ 1/2)
    {M : ℕ → ℕ} {W : ℕ → ℝ} (hMono : Monotone M) (hW : ∀ j, 0 ≤ W j)
    (hBlock : ∀ n, R.InSlab n → Wheel.IntegerBlockCaps (R.z n) M)
    (hLayer : R.LayerDensityQuotes M W) (hPrices : R.WheelRowPrices W) : R.WheelLayerInputs := by
  intro n i q r lo hi hn hr hq hm
  obtain ⟨hs,hlo,hleft,hright,hPrice⟩ := hPrices i r lo hi hr hm
  have hτ : (0 : ℝ) < R.tau := Rat.cast_pos.mpr C.tau_pos
  let x := R.wheelLogMin n i
  let c := R.wheelOffset
  let s := R.wheelSlope i
  let Y := R.shortLength n/q
  have hq₀ := (mem_primesIn.mp hq).1.pos
  have hY : 0 < Y := div_pos (shortLength_pos C hn) (Nat.cast_pos.mpr hq₀)
  have hXY := minLength_le C hn hq
  have hl : (lo : ℝ) ≤ 64*x :=
    hleft.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hn.1 hs.le) c) (by norm_num : (0 : ℝ) ≤ 64))
  have hh : 64*x < (hi : ℝ) :=
    (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left hn.2 hs.le) c)
      (by norm_num : (0 : ℝ) ≤ 64)).trans_lt hright
  have htop : R.ell n ≤ R.upperEll := mul_le_mul_of_nonneg_left hn.2 hτ.le
  have hx : (R.tau : ℝ)*((x-c)/s) = R.ell n := by
    unfold x wheelLogMin
    change (R.tau : ℝ)*((c+s*logSquare n-c)/s) = _
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hs.ne']
    rfl
  have hUse (j : ℕ) (hj : 0 < j) (hj' : j ≤ Wheel.lastBin) (hjx : (j : ℝ)/64 ≤ x) :
      R.priceRatio n q * R.quotient n q (fun p => I p (R.z n)) ≤ R.ell n*W j := by
    have hcount : R.quotient n q (fun p => I p (R.z n)) ≤ Y*W j := by
      rcases hLayer n q j hn (by exact_mod_cast hq₀) hj hj' ((Real.exp_le_exp.mpr hjx).trans hXY) with hRaw | hRefined
      · exact Wheel.quotient_le_raw C hn hq₀ hRaw
      · exact (Wheel.quotient_le_layerIntegral C hn hq₀ hδ (hBlock n hn) hMono).trans hRefined
    have hYeq : R.priceRatio n q = R.ell n/Y := by
      unfold priceRatio unit Y
      field_simp [(Nat.cast_pos.mpr hq₀ : (0 : ℝ) < q).ne', (ell_pos C hn).ne',
        (shortLength_pos C hn).ne']
    rw [hYeq]
    calc
      _ ≤ (R.ell n/Y)*(Y*W j) :=
        mul_le_mul_of_nonneg_left hcount (div_nonneg (ell_pos C hn).le hY.le)
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hY.ne']
  rcases hPrice with hInitial | ⟨offset,hoff,hcoupled,hTail⟩
  · let j := min lo Wheel.lastBin
    have hj₀ : 0 < j := lt_min hlo (by decide)
    have hjx : (j : ℝ)/64 ≤ x := by
      have h := (Nat.cast_le (α := ℝ)).mpr (min_le_left lo Wheel.lastBin)
      linarith only [h,hl]
    exact (hUse j hj₀ (min_le_right _ _) hjx).trans
      ((mul_le_mul_of_nonneg_right htop (hW j)).trans hInitial)
  · have hcells (j : ℕ) (hjl : lo ≤ j) (hjh : j < hi) (hjlast : j < Wheel.lastBin) :
        (R.tau : ℝ)*(((j+1 : ℕ) : ℝ)/64-c)/s*W j ≤ scaled r.heights.wheel := by
      refine le_trans ?_ (hcoupled j hjl hjh hjlast)
      apply mul_le_mul_of_nonneg_right _ (hW j)
      apply div_le_div_of_nonneg_right _ hs.le
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hoff _) hτ.le
    have hxTop : (R.tau : ℝ)*((x-c)/s) ≤ R.upperEll := by rw [hx]; exact htop
    obtain ⟨j,hj,hjlast,hjx,hjprice⟩ :=
      Wheel.logBin_price W hlo hl hh hs hτ.le hW hxTop hcells hTail
    rw [hx] at hjprice
    exact (hUse j hj hjlast hjx).trans hjprice

end
end Legendre.P2.Smooth.Ray
