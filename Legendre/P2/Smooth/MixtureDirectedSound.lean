import Legendre.P2.Smooth.MixtureReceipt
import Legendre.P2.Smooth.RayEndpoints
import Legendre.P2.Smooth.Ray55.DirectedSound

namespace Legendre.P2.Smooth.MixtureReceipt

open Ray55 Ray _root_.Legendre.P2.Interval
noncomputable section

private theorem scale_pos : (0 : ℝ) < unitScale := by norm_num [unitScale]

private theorem scaled_nonneg (n : Nat) : 0 ≤ Ray.scaled n :=
  div_nonneg (Nat.cast_nonneg _) scale_pos.le

private theorem scaled_mono {a b : Nat} (h : a ≤ b) : Ray.scaled a ≤ Ray.scaled b :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr h) scale_pos.le

private theorem scaled_add (a b : Nat) : Ray.scaled (a+b) = Ray.scaled a + Ray.scaled b := by
  unfold Ray.scaled
  push_cast
  ring

private theorem scaled_unit : Ray.scaled unitScale = 1 := div_self scale_pos.ne'

private theorem inverse_sound {a : Axis} (h : 0 < a.gram) :
    1/Ray.scaled a.gram ≤ Ray.scaled (inverse a) := by
  have h' : Ray.scaled unitScale/Ray.scaled a.gram ≤ Ray.scaled (inverse a) :=
    Ray55.divUp_sound (a := unitScale) h
  rwa [scaled_unit] at h'

private theorem share_sound {a d v : Nat} (hd : 0 < d) :
    ((a : ℝ)/(d : ℝ))*Ray.scaled v ≤ Ray.scaled (ceilDiv (a*v) d) := by
  have h : a*v ≤ ceilDiv (a*v) d * d := by
    unfold ceilDiv
    have hmod := Nat.mod_lt (a*v+d-1) hd
    have hdiv := Nat.div_add_mod (a*v+d-1) d
    rw [Nat.mul_comm d ((a*v+d-1)/d)] at hdiv
    omega
  have hr : (a : ℝ)*(v : ℝ) ≤ (ceilDiv (a*v) d : ℝ)*(d : ℝ) := by exact_mod_cast h
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  unfold Ray.scaled
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hd' scale_pos) scale_pos).mpr
  exact mul_le_mul_of_nonneg_right hr scale_pos.le |>.trans_eq (by ring)

private theorem main_sound (share : Nat) {a : Axis} (h : 0 < a.gram) :
    ((share : ℝ)/10000)*(1/Ray.scaled a.gram) ≤ Ray.scaled (main share a) := by
  have hshare : 0 ≤ (share : ℝ)/10000 := by positivity
  exact (mul_le_mul_of_nonneg_left (inverse_sound (a := a) h) hshare).trans
    (share_sound (a := share) (v := inverse a) (d := 10000) (by decide))

private theorem coefficient_sound (share : Nat) {e : ℝ} {decay : Nat} {a : Axis}
    (h : 0 < a.gram) (hd : e ≤ Ray.scaled decay) :
    ((share : ℝ)/100)*(e*(1/Ray.scaled a.gram)) ≤ Ray.scaled (coefficient share decay a) := by
  have hw : 0 ≤ (share : ℝ)/100 := by positivity
  have hh := mul_le_mul hd (inverse_sound (a := a) h) (one_div_nonneg.mpr (scaled_nonneg _))
    (scaled_nonneg decay)
  exact (mul_le_mul_of_nonneg_left (hh.trans (mulUp_sound decay (inverse a))) hw).trans
    (share_sound (a := share) (v := mulUp decay (inverse a)) (d := 100) (by decide))

private theorem decay1 : Real.exp (-16/25) ≤ Ray.scaled 527292424044 := by
  have h := Expr.closedLT 80 24 (.exp (.lit (-16/25)))
    (.lit ((527292424044 : ℚ)/unitScale)) (by decide +kernel)
  exact (show Real.exp (-16/25) < Ray.scaled 527292424044 by
    norm_num [Expr.denote, Ray.scaled] at h ⊢
    exact h).le

private theorem decay2 : Real.exp (-7/5) ≤ Ray.scaled 246596963942 := by
  have h := Expr.closedLT 80 24 (.exp (.lit (-7/5)))
    (.lit ((246596963942 : ℚ)/unitScale)) (by decide +kernel)
  exact (show Real.exp (-7/5) < Ray.scaled 246596963942 by
    norm_num [Expr.denote, Ray.scaled] at h ⊢
    exact h).le

private theorem decay3 : Real.exp (-5/2) ≤ Ray.scaled 82084998624 := by
  have h := Expr.closedLT 80 24 (.exp (.lit (-5/2)))
    (.lit ((82084998624 : ℚ)/unitScale)) (by decide +kernel)
  exact (show Real.exp (-5/2) < Ray.scaled 82084998624 by
    norm_num [Expr.denote, Ray.scaled] at h ⊢
    exact h).le

/-- Group the sixteen nominal terms by the widest axis in each ordered pair. -/
def realMain (a : Atoms) : ℝ :=
  (6636/10000)*(1/Ray.scaled a.wide.gram) + (2688/10000)*(1/Ray.scaled a.midWide.gram) +
    (612/10000)*(1/Ray.scaled a.midNarrow.gram) + (64/10000)*(1/Ray.scaled a.narrow.gram)

def realCoefficient (share : Nat) (e : ℝ) (a : Axis) : ℝ :=
  ((share : ℝ)/100)*(e*(1/Ray.scaled a.gram))

def realBeta (a : Atoms) : ℝ :=
  realCoefficient 42 1 a.wide + realCoefficient 32 (Real.exp (-16/25)) a.midWide +
    realCoefficient 18 (Real.exp (-7/5)) a.midNarrow + realCoefficient 8 (Real.exp (-5/2)) a.narrow

def realMoment (a : Atoms) : ℝ :=
  realCoefficient 42 1 a.wide * Ray.scaled a.wide.moment +
    realCoefficient 32 (Real.exp (-16/25)) a.midWide * Ray.scaled a.midWide.moment +
    realCoefficient 18 (Real.exp (-7/5)) a.midNarrow * Ray.scaled a.midNarrow.moment +
    realCoefficient 8 (Real.exp (-5/2)) a.narrow * Ray.scaled a.narrow.moment

def realSigned (phase : Nat) (a : Atoms) : ℝ :=
  Ray.scaled phase * (Ray.scaled a.periodic * (realBeta a)^2)

def realMixed (phase : Nat) (a : Atoms) : ℝ :=
  Ray.scaled phase * (Ray.scaled a.auxiliary * (2*realMoment a + Ray.scaled a.auxiliary))

private theorem term_moment {a : Axis} {u : ℝ} {v : Nat} (h : u ≤ Ray.scaled v) :
    u * Ray.scaled a.moment ≤ Ray.scaled (mulUp v a.moment) :=
  (mul_le_mul_of_nonneg_right h (scaled_nonneg a.moment)).trans (mulUp_sound v a.moment)

/-- Interpret all three assembled prices at the directed real atoms in a
mixture receipt, before applying the ray's attenuation factor. -/
theorem price_sound {phase : Nat} {r : MixtureRow} (h : checkPrice phase r = true) :
    realMain r.atoms ≤ Ray.scaled r.heights.main ∧
    realSigned phase r.atoms ≤ Ray.scaled r.heights.signed ∧
    realMixed phase r.atoms ≤ Ray.scaled r.heights.mixed := by
  simp only [checkPrice, decide_eq_true_eq] at h
  obtain ⟨h0,h1,h2,h3,hMain,hSigned,hMixed⟩ := h
  let a := r.atoms
  have hc0 : realCoefficient 42 1 a.wide ≤ Ray.scaled (coefficient 42 unitScale a.wide) :=
    coefficient_sound 42 h0 scaled_unit.ge
  have hc1 : realCoefficient 32 (Real.exp (-16/25)) a.midWide ≤
      Ray.scaled (coefficient 32 527292424044 a.midWide) :=
    coefficient_sound 32 h1 decay1
  have hc2 : realCoefficient 18 (Real.exp (-7/5)) a.midNarrow ≤
      Ray.scaled (coefficient 18 246596963942 a.midNarrow) :=
    coefficient_sound 18 h2 decay2
  have hc3 : realCoefficient 8 (Real.exp (-5/2)) a.narrow ≤
      Ray.scaled (coefficient 8 82084998624 a.narrow) :=
    coefficient_sound 8 h3 decay3
  have hBeta : realBeta a ≤ Ray.scaled (beta a) := by
    simpa only [realBeta, beta, scaled_add] using add_le_add (add_le_add (add_le_add hc0 hc1) hc2) hc3
  have hBeta0 : 0 ≤ realBeta a := by
    unfold realBeta realCoefficient Ray.scaled
    positivity
  have hMoment : realMoment a ≤ Ray.scaled (weightedMoment a) := by
    simpa only [realMoment, weightedMoment, scaled_add] using
      add_le_add (add_le_add (add_le_add (term_moment (a := a.wide) hc0)
        (term_moment (a := a.midWide) hc1)) (term_moment (a := a.midNarrow) hc2))
        (term_moment (a := a.narrow) hc3)
  have hSqr : (realBeta a)^2 ≤ Ray.scaled (mulUp (beta a) (beta a)) := by
    rw [sq]
    exact (mul_le_mul hBeta hBeta hBeta0 (scaled_nonneg _)).trans (mulUp_sound _ _)
  constructor
  · unfold realMain
    have h' := add_le_add (add_le_add
      (add_le_add (main_sound 6636 (a := a.wide) h0) (main_sound 2688 (a := a.midWide) h1))
      (main_sound 612 (a := a.midNarrow) h2)) (main_sound 64 (a := a.narrow) h3)
    simp only [Nat.cast_ofNat] at h'
    have hm := scaled_mono hMain
    exact h'.trans (by simpa only [scaled_add] using hm)
  constructor
  · unfold realSigned
    rw [← mul_assoc]
    exact (mul_le_mul (mulUp_sound phase a.periodic) hSqr (sq_nonneg _) (scaled_nonneg _)).trans
      ((mulUp_sound _ _).trans (scaled_mono hSigned))
  · unfold realMixed
    have hsum : 2*realMoment a + Ray.scaled a.auxiliary ≤
        Ray.scaled (2*weightedMoment a+a.auxiliary) := by
      rw [show 2*weightedMoment a = weightedMoment a+weightedMoment a by omega,
        scaled_add, scaled_add]
      linarith only [hMoment]
    have hp := (mul_le_mul_of_nonneg_left hsum (scaled_nonneg a.auxiliary)).trans (mulUp_sound _ _)
    exact (mul_le_mul_of_nonneg_left hp (scaled_nonneg phase)).trans
      ((mulUp_sound _ _).trans (scaled_mono hMixed))

end
end Legendre.P2.Smooth.MixtureReceipt
