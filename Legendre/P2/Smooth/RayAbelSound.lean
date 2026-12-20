import Legendre.P2.Smooth.RayInterfaces
import Legendre.P2.Smooth.RayEndpoints

namespace Legendre.P2.Smooth.Ray

open Finset Real Ray55 _root_.Legendre.P2.Interval
noncomputable section

set_option maxRecDepth 4096

private theorem log_upper {t v : ℝ} (ht : 0 < t) (htv : t < v) :
    Real.log (v/t) ≤ (v*v-t*t)/(2*t*v) := by
  have hv := ht.trans htv
  have hsum : 0 < t+v := by positivity
  let x := (v-t)/(t+v)
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr htv.le) hsum.le
  have hx' : x < 1 := (div_lt_one hsum).mpr (by linarith)
  have h := Real.log_div_le_sum_range_add hx hx' 0
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_one] at h
  have he : (1+x)/(1-x) = v/t := by
    apply (div_eq_div_iff (by linarith [hx'] : 1-x ≠ 0) ht.ne').mpr
    dsimp [x]
    field_simp [hsum.ne']
    ring
  rw [he] at h
  have hxden : 0 < 1-x^2 := by nlinarith only [mul_pos (sub_pos.mpr hx') (by linarith : 0 < 1+x)]
  have hq : 2 * (x / (1-x^2)) = (v*v-t*t)/(2*t*v) := by
    rw [← mul_div_assoc]
    apply (div_eq_div_iff hxden.ne' (by positivity)).mpr
    dsimp [x]
    field_simp [hsum.ne']
    ring
  linarith only [h, hq]

private theorem cross_products {a m d fn fd loss h j y budget S : Nat}
    (ham : m ≤ a) (hd : 0 < d) (hfd : 0 < fd) (hS : 0 < S)
    (hNat : (a-m)*(h*fd+y*fn)*S+loss*(j+y)*d*fd ≤ budget*d*fd*S) :
    ((a : ℝ)-m)/d * ((h : ℝ)/S + (y : ℝ)/S*((fn : ℝ)/fd)) +
      (loss : ℝ)/S*((j : ℝ)/S+(y : ℝ)/S) ≤ (budget : ℝ)/S := by
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hf' : (0 : ℝ) < fd := Nat.cast_pos.mpr hfd
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have h' : (((a-m)*(h*fd+y*fn)*S+loss*(j+y)*d*fd : Nat) : ℝ) ≤
      ((budget*d*fd*S : Nat) : ℝ) := by exact_mod_cast hNat
  push_cast [Nat.cast_sub ham] at h'
  have hh := (div_le_div_iff_of_pos_right (show 0 < (d : ℝ)*fd*S^2 by positivity)).mpr h'
  convert hh using 1 <;> field_simp [hd'.ne', hf'.ne', hS'.ne']

variable {R : Ray}

private theorem edgeAt_lt (C : R.Certificate) (i : ℕ) : R.edgeAt i < R.edgeAt (i+1) := by
  unfold edgeAt
  apply (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (den_pos C))).mpr
  rw [edge_succ]
  exact_mod_cast (Nat.lt_add_of_pos_right (stride_pos C) :
    edge R.header i < edge R.header i + R.header.stride)

theorem U_pos (C : R.Certificate) : 0 < (R.U : ℝ) := by
  rw [← edge_stop C]
  exact edgeAt_pos C R.header.count

theorem flat_checked (C : R.Certificate) :
    R.delayFlat ≤ ((RayReceipt.flat R.parameters R.header).1 : ℝ) /
      (RayReceipt.flat R.parameters R.header).2 := by
  have h := (Expr.closedLT 80 24 R.flatExpr (.lit R.flatBound) C.flat_lt).le
  simpa only [flatExpr, flatBound, delayFlat, Expr.denote, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_neg, Rat.cast_one] using h

theorem phaseFactor_checked (C : R.Certificate) :
    max (Real.exp (4*(R.radiusOffset : ℝ)) / R.lowerEll)
      (Real.exp (4*(R.radiusOffset : ℝ)*R.hi/R.lo) / R.upperEll) /
      (16*(R.delta : ℝ)*(1-(R.delta : ℝ))) ≤ scaled R.parameters.phase := by
  have hl := (Expr.closedLT 96 24 R.phaseExprLo (.lit R.phaseBound) C.phase_lo_lt).le
  have hh := (Expr.closedLT 96 24 R.phaseExprHi (.lit R.phaseBound) C.phase_hi_lt).le
  have hd : 0 < (R.delta : ℝ) := Rat.cast_pos.mpr C.delta_pos
  have hd' : 0 < 1-(R.delta : ℝ) := sub_pos.mpr (by exact_mod_cast C.delta_lt_one)
  apply (div_le_iff₀ (mul_pos (mul_pos (by norm_num) hd) hd')).mpr
  simpa only [phaseExprLo, phaseExprHi, phaseBound, Expr.denote, scaled, lowerEll, upperEll,
    Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_natCast, Rat.cast_one]
    using max_le hl hh

private theorem logAmpUpper (C : R.Certificate) (i : Nat) :
    R.weightedPrimeIntegral (R.edgeAt i) (R.edgeAt (i+1)) ≤
      ((R.header.finish : ℝ)*(edge R.header (i+1)^2 - (edge R.header i : ℝ)^2) -
        (edge R.header (i+1) - (edge R.header i : ℝ)) *
          (2*(edge R.header i : ℝ)*(edge R.header (i+1) : ℝ))) /
      (2*(edge R.header i : ℝ)*edge R.header (i+1)*R.header.den) := by
  have ht := edgeAt_pos C i
  have hv := edgeAt_lt C i
  have hpos : (0 : ℝ) ≤ (R.U : ℝ) := (U_pos C).le
  have h := mul_le_mul_of_nonneg_left (log_upper ht hv) hpos
  calc
    _ ≤ (R.U : ℝ)*((R.edgeAt (i+1))^2-(R.edgeAt i)^2)/(2*R.edgeAt i*R.edgeAt (i+1)) -
        (R.edgeAt (i+1)-R.edgeAt i) := by
          unfold weightedPrimeIntegral
          rw [mul_div_assoc, sq, sq]
          exact sub_le_sub_right h _
    _ = _ := by
      have hu := edge_stop C
      unfold edgeAt at hu ⊢
      rw [edge_finish C] at hu
      rw [← hu]
      have tpos : (0 : ℝ) < edge R.header i := by
        exact Nat.cast_pos.mpr ((start_pos C).trans_le (Nat.le_add_right _ _))
      have vpos : (0 : ℝ) < edge R.header (i+1) := by
        exact Nat.cast_pos.mpr ((start_pos C).trans_le (Nat.le_add_right _ _))
      field_simp [(Nat.cast_pos.mpr (den_pos C) : (0 : ℝ) < R.header.den).ne', tpos.ne', vpos.ne']

theorem rowDebit_sound (C : R.Certificate) {i : Nat} {p : Heights} {row : Row}
    (h : RayReceipt.checkAbel R.parameters R.header i p row = true) :
    R.weightedPrimeIntegral (R.edgeAt i) (R.edgeAt (i+1)) *
      (scaled row.heights.base + scaled row.heights.damped * R.delayFlat) +
      scaled row.loss * (scaled (p.jump row.heights)+scaled row.heights.damped) ≤
      scaled row.debit := by
  simp only [RayReceipt.checkAbel, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ht, hv, hm, _, hfit⟩, _⟩ := h
  let t := edge R.header i
  let v := t+R.header.stride
  let f := RayReceipt.flat R.parameters R.header
  let d := 2*t*v*R.header.den
  let a := R.header.finish*(v*v-t*t)
  let m := (v-t)*(2*t*v)
  have he : v = edge R.header (i+1) := (edge_succ R.header i).symm
  have hcast : (v : ℝ) = (edge R.header (i+1) : ℝ) := congrArg (fun k : ℕ => (k : ℝ)) he
  have hdiff : t*t ≤ v*v := by
    have : t ≤ v := Nat.le_add_right _ _
    exact Nat.mul_le_mul this this
  have hvpos : 0 < v := ht.trans_le (Nat.le_add_right t _)
  have hd : 0 < d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ht) hvpos) (den_pos C)
  have hf : 0 < f.2 := flat_den_pos C
  have ha := logAmpUpper C i
  rw [← hcast] at ha
  have hfit' :
      R.weightedPrimeIntegral (R.edgeAt i) (R.edgeAt (i+1)) ≤ ((a : ℝ)-m)/d := by
    unfold a m d
    push_cast [Nat.cast_sub (show t ≤ v from Nat.le_add_right _ _), Nat.cast_sub hdiff]
    simpa only [pow_two] using ha
  have himp : 0 ≤ R.weightedPrimeIntegral (R.edgeAt i) (R.edgeAt (i+1)) := by
    -- Only the checked upper amplitude is needed below. Positivity at the
    -- actual prime integral follows from the monotone weight on this cell.
    have ht' := edgeAt_pos C i
    have htv := edgeAt_lt C i
    have hvU : R.edgeAt (i+1) ≤ R.U := by
      rw [← edge_stop C]
      unfold edgeAt
      apply (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (den_pos C))).mpr
      rw [← hcast, edge_finish C]
      exact_mod_cast hv
    have haux := Real.log_le_sub_one_of_pos (div_pos ht' (ht'.trans htv))
    rw [Real.log_div ht'.ne' (ht'.trans htv).ne'] at haux
    have htlog := Real.log_le_log ht' htv.le
    unfold weightedPrimeIntegral
    rw [Real.log_div (ht'.trans htv).ne' ht'.ne']
    have h' := mul_le_mul_of_nonneg_left haux (ht'.trans htv).le
    have hcancel : R.edgeAt (i+1)*(R.edgeAt i / R.edgeAt (i+1)) = R.edgeAt i := by
      field_simp [(ht'.trans htv).ne']
    nlinarith only [h', hcancel, mul_nonneg (sub_nonneg.mpr hvU) (sub_nonneg.mpr htlog)]
  have hcap : R.delayFlat ≤ (f.1 : ℝ)/f.2 := flat_checked C
  have hsc (k : Nat) : 0 ≤ scaled k := by unfold scaled; positivity
  have hcoef : scaled row.heights.base + scaled row.heights.damped * R.delayFlat ≤
      scaled row.heights.base + scaled row.heights.damped * ((f.1 : ℝ)/f.2) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hcap (hsc _))
  have hcoef' : 0 ≤ scaled row.heights.base + scaled row.heights.damped * ((f.1 : ℝ)/f.2) := by
    exact add_nonneg (hsc _) (mul_nonneg (hsc _) (by positivity))
  have hmul := (mul_le_mul_of_nonneg_left hcoef himp).trans
    (mul_le_mul_of_nonneg_right hfit' hcoef')
  have hnum' := cross_products hm hd hf (show 0 < unitScale from by decide) (by exact hfit)
  exact (add_le_add hmul le_rfl).trans hnum'

end
end Legendre.P2.Smooth.Ray
