import Legendre.P2.Smooth.Ray55.Interfaces
import Legendre.P2.Interval.Expr

namespace Legendre.P2.Smooth.Ray55

open Finset Real _root_.Legendre.P2.Interval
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

private theorem edge_den_pos : (0 : ℝ) < rayHeader.den := by norm_num [rayHeader]

theorem edge_start : edgeAt 0 = b55 := by
  norm_num [edgeAt, edge, rayHeader, b55]

theorem edge_stop : edgeAt rayHeader.count = U55 := by
  norm_num [edgeAt, edge, rayHeader, U55, degree55, tau55]

private theorem edge_pos (i : Nat) : 0 < edgeAt i := by
  unfold edgeAt
  apply div_pos _ edge_den_pos
  exact Nat.cast_pos.mpr (by simp only [edge, rayHeader]; omega)

private theorem edge_lt (i : Nat) : edgeAt i < edgeAt (i+1) := by
  unfold edgeAt
  apply (div_lt_div_iff_of_pos_right edge_den_pos).mpr
  exact_mod_cast (show edge rayHeader i < edge rayHeader (i+1) by simp only [edge, rayHeader]; omega)

theorem flat55_checked :
    delayFlat ≤ ((flat rayHeader).1 : ℝ)/(flat rayHeader).2 := by
  let δq : ℚ := 2*(tau55*55)*((rayHeader.stride : ℚ)/rayHeader.den)
  let e : Expr := .div (.sub (.lit 1) (.exp (.lit (-δq)))) (.lit δq)
  have h := (Expr.closedLT 80 24 e
    (.lit (((flat rayHeader).1 : ℚ)/(flat rayHeader).2)) (by decide +kernel)).le
  have he : edgeAt 1 - edgeAt 0 = (rayHeader.stride : ℝ)/rayHeader.den := by
    norm_num [edgeAt, edge, rayHeader]
  unfold delayFlat
  rw [he]
  simpa [e, δq, lowerEll, rayHeader, tau55, Expr.denote] using h

theorem phaseFactor55_checked :
    max (Real.exp 0.4 / lowerEll) (Real.exp (0.4*70/55) / upperEll) /
      (16*(delta55 : ℝ)*(1-(delta55 : ℝ))) ≤ scaled55 phaseFactor := by
  let target : ℚ := ((phaseFactor : ℚ)/unitScale)*(16*delta55*(1-delta55))
  have hl := Expr.closedLT 96 24
    (.div (.exp (.lit 0.4)) (.lit (tau55*55))) (.lit target) (by decide +kernel)
  have hh := Expr.closedLT 96 24
    (.div (.exp (.lit (0.4*70/55))) (.lit (tau55*70))) (.lit target) (by decide +kernel)
  apply (div_le_iff₀ (by norm_num [delta55])).mpr
  simpa [Expr.denote, target, scaled55, lowerEll, upperEll] using
    (max_le (le_of_lt hl) (le_of_lt hh))

private theorem logAmpUpper (i : Nat) :
    weightedPrimeIntegral (edgeAt i) (edgeAt (i+1)) ≤
      ((rayHeader.finish : ℝ)*(edge rayHeader (i+1)^2 - (edge rayHeader i : ℝ)^2) -
        (edge rayHeader (i+1) - (edge rayHeader i : ℝ)) *
          (2*(edge rayHeader i : ℝ)*(edge rayHeader (i+1) : ℝ))) /
      (2*(edge rayHeader i : ℝ)*edge rayHeader (i+1)*rayHeader.den) := by
  have ht := edge_pos i
  have hv := edge_lt i
  have hpos : (0 : ℝ) ≤ (U55 : ℝ) := by norm_num [U55, degree55, tau55]
  have h := mul_le_mul_of_nonneg_left (log_upper ht hv) hpos
  calc
    _ ≤ (U55 : ℝ)*((edgeAt (i+1))^2-(edgeAt i)^2)/(2*edgeAt i*edgeAt (i+1)) -
        (edgeAt (i+1)-edgeAt i) := by
          unfold weightedPrimeIntegral
          rw [mul_div_assoc, sq, sq]
          exact sub_le_sub_right h _
    _ = _ := by
      have hu := edge_stop
      unfold edgeAt at hu ⊢
      rw [show edge rayHeader rayHeader.count = rayHeader.finish by decide +kernel] at hu
      rw [← hu]
      have tpos : (0 : ℝ) < edge rayHeader i := by
        exact Nat.cast_pos.mpr (by simp only [edge, rayHeader]; omega)
      have vpos : (0 : ℝ) < edge rayHeader (i+1) := by
        exact Nat.cast_pos.mpr (by simp only [edge, rayHeader]; omega)
      field_simp [edge_den_pos.ne', tpos.ne', vpos.ne']

theorem rowDebit_sound {i : Nat} {p : Heights} {row : Row}
    (h : checkAbel rayHeader i p row = true) :
    weightedPrimeIntegral (edgeAt i) (edgeAt (i+1)) *
      (scaled55 row.heights.base + scaled55 row.heights.damped * delayFlat) +
      scaled55 row.loss * (scaled55 (p.jump row.heights)+scaled55 row.heights.damped) ≤
      scaled55 row.debit := by
  simp only [checkAbel, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨ht, hv, hm, _, hfit⟩, _⟩ := h
  let t := edge rayHeader i
  let v := t+rayHeader.stride
  let f := flat rayHeader
  let d := 2*t*v*rayHeader.den
  let a := rayHeader.finish*(v*v-t*t)
  let m := (v-t)*(2*t*v)
  have he : v = edge rayHeader (i+1) := by
    unfold v t edge
    simp only [rayHeader]
    omega
  have hcast : (v : ℝ) = (edge rayHeader (i+1) : ℝ) := congrArg (fun k : ℕ => (k : ℝ)) he
  have hdiff : t*t ≤ v*v := by
    have : t ≤ v := Nat.le_add_right _ _
    exact Nat.mul_le_mul this this
  have hvpos : 0 < v := ht.trans_le (Nat.le_add_right t _)
  have hd : 0 < d :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) ht) hvpos) (by decide)
  have hf : 0 < f.2 := by decide +kernel
  have ha := logAmpUpper i
  rw [← hcast] at ha
  have hfit' :
      weightedPrimeIntegral (edgeAt i) (edgeAt (i+1)) ≤ ((a : ℝ)-m)/d := by
    unfold a m d
    push_cast [Nat.cast_sub (show t ≤ v from Nat.le_add_right _ _), Nat.cast_sub hdiff]
    simpa only [pow_two] using ha
  have himp : 0 ≤ weightedPrimeIntegral (edgeAt i) (edgeAt (i+1)) := by
    -- Only the checked upper amplitude is needed below. Positivity at the
    -- actual prime integral follows from the monotone weight on this cell.
    have ht' := edge_pos i
    have htv := edge_lt i
    have hvU : edgeAt (i+1) ≤ U55 := by
      rw [← edge_stop]
      unfold edgeAt
      apply (div_le_div_iff_of_pos_right edge_den_pos).mpr
      rw [← hcast, show edge rayHeader rayHeader.count = rayHeader.finish by decide +kernel]
      exact_mod_cast hv
    have haux := Real.log_le_sub_one_of_pos (div_pos ht' (ht'.trans htv))
    rw [Real.log_div ht'.ne' (ht'.trans htv).ne'] at haux
    have htlog := Real.log_le_log ht' htv.le
    unfold weightedPrimeIntegral
    rw [Real.log_div (ht'.trans htv).ne' ht'.ne']
    have h' := mul_le_mul_of_nonneg_left haux (ht'.trans htv).le
    have hcancel : edgeAt (i+1)*(edgeAt i / edgeAt (i+1)) = edgeAt i := by
      field_simp [(ht'.trans htv).ne']
    nlinarith only [h', hcancel, mul_nonneg (sub_nonneg.mpr hvU) (sub_nonneg.mpr htlog)]
  have hcap : delayFlat ≤ (f.1 : ℝ)/f.2 := flat55_checked
  have hsc (k : Nat) : 0 ≤ scaled55 k := by unfold scaled55; positivity
  have hcoef : scaled55 row.heights.base + scaled55 row.heights.damped * delayFlat ≤
      scaled55 row.heights.base + scaled55 row.heights.damped * ((f.1 : ℝ)/f.2) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hcap (hsc _))
  have hcoef' : 0 ≤ scaled55 row.heights.base + scaled55 row.heights.damped * ((f.1 : ℝ)/f.2) := by
    exact add_nonneg (hsc _) (mul_nonneg (hsc _) (by positivity))
  have hmul := (mul_le_mul_of_nonneg_left hcoef himp).trans
    (mul_le_mul_of_nonneg_right hfit' hcoef')
  have hnum' := cross_products hm hd hf (show 0 < unitScale from by decide) (by exact hfit)
  exact (add_le_add hmul le_rfl).trans hnum'

end

end Legendre.P2.Smooth.Ray55
