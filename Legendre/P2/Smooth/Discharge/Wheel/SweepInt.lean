import Legendre.P2.Smooth.Discharge.Wheel.SweepFast

/-! Integer form of the sweep checker.

The rational checker spends almost all of its kernel time normalizing `ℚ`
values. Here every mark of a ray is `n/D` for one denominator `D`, and
`κ = kp/kq`. Clearing the positive denominators turns each comparison of
`SweepSpan.checkF` into a comparison of integers, which the kernel evaluates
with GMP. `checkSweepI_sound` returns the rational statement. -/

namespace Legendre.P2.Smooth.Wheel

structure IntPort where
  n : ℕ
  price : ℕ
  deriving DecidableEq

def IntPort.toPort (D : ℕ) (a : IntPort) : SweepPort := ⟨(a.n : ℚ)/D, a.price⟩

structure IntChunk where
  enter : IntPort
  exit : IntPort
  ports : List IntPort

def IntChunk.toChunk (D : ℕ) (κ : ℚ) (c : IntChunk) : SweepChunk :=
  ⟨c.enter.toPort D, c.exit.toPort D,
    spansFromPorts κ (c.enter.toPort D) (c.ports.map (IntPort.toPort D))⟩

/-- The integer check of the span from port `a` to port `b`. -/
def spanI (N D kp kq : ℕ) (m p : ℕ → ℕ) (a b : IntPort) : Bool :=
  let i := (kq+kp)*a.n/(kq*D)
  let j := (kq-kp)*a.n/(kq*D)
  let A : ℤ := ((kq : ℤ)+kp)*(m (i+1) : ℤ)-((kq : ℤ)-kp)*(m (j+1) : ℤ)
  let B : ℤ := (p i : ℤ)-(i : ℤ)*(m (i+1) : ℤ)-((p j : ℤ)-(j : ℤ)*(m (j+1) : ℤ))
  let E : ℤ := -2*(kq : ℤ)*B
  decide (b.price ≤ a.price ∧ i < N ∧ j < N ∧ 0 < a.n ∧ a.n ≤ b.n ∧
    (kq+kp)*b.n ≤ (i+1)*(kq*D) ∧ (kq-kp)*b.n ≤ (j+1)*(kq*D) ∧
    (LayerScale : ℤ)*(A*b.n*D+kq*B*D^2) ≤ 2*kp*a.price*(b.n : ℤ)^2 ∧
    (LayerScale : ℤ)*(A*a.n*D+kq*B*D^2) ≤ 2*kp*a.price*(a.n : ℤ)^2 ∧
    (B < 0 → D*E ≤ A*b.n → A*a.n ≤ D*E → (LayerScale : ℤ)*A^2 ≤ 4*kp*E*a.price))

def checkSweepI (N D kp kq : ℕ) (m p : ℕ → ℕ) (exit : IntPort) : IntPort → List IntPort → Bool
  | a, [] => decide (a = exit)
  | a, b :: bs => spanI N D kp kq m p a b && checkSweepI N D kp kq m p exit b bs

def IntChunk.checkI (N D kp kq : ℕ) (m p : ℕ → ℕ) (c : IntChunk) : Bool :=
  checkSweepI N D kp kq m p c.exit c.enter c.ports

private theorem floor_frac (x y : ℕ) (q : ℚ) (h : q = (x : ℚ)/y) : q.floor.toNat = x/y := by
  rw [h, show ((x : ℚ)/y).floor = ⌊(x : ℚ)/y⌋ from rfl, Rat.floor_natCast_div_natCast,
    Int.ofNat_ediv_ofNat, Int.toNat_natCast]

private theorem quad_value {A B kp kq D h : ℚ} (hkp : kp ≠ 0) (hD : D ≠ 0) (hh : h ≠ 0) :
    polynomial (A/(2*kp)) (kq*B/(2*kp)) (1/(h/D)) = (A*h*D+kq*B*D^2)/(2*kp*h^2) := by
  unfold polynomial
  field_simp

private theorem vertex_value {A B kp kq : ℚ} (hkp : kp ≠ 0) (hE : -2*kq*B ≠ 0) :
    polynomial (A/(2*kp)) (kq*B/(2*kp)) (-(A/(2*kp))/(2*(kq*B/(2*kp)))) =
      A^2/(4*kp*(-2*kq*B)) := by
  have hB : B ≠ 0 := by rintro rfl; simp at hE
  have hq : kq ≠ 0 := by rintro rfl; simp at hE
  unfold polynomial
  field_simp
  ring

theorem spanI_sound {N D kp kq : ℕ} {m p : ℕ → ℕ} (hD : 0 < D) (hkp : 0 < kp) (hle : kp ≤ kq)
    {κ : ℚ} (hκ : κ = (kp : ℚ)/kq) {a b : IntPort} (h : spanI N D kp kq m p a b = true) :
    (SweepSpan.mk (a.toPort D).mark (b.toPort D).mark
      ((1+κ)*(a.toPort D).mark).floor.toNat ((1-κ)*(a.toPort D).mark).floor.toNat
      a.price b.price).checkF N m p κ = true := by
  have hkq : 0 < kq := hkp.trans_le hle
  have hDq : (0 : ℚ) < D := Nat.cast_pos.mpr hD
  have hkpq : (0 : ℚ) < kp := Nat.cast_pos.mpr hkp
  have hkqq : (0 : ℚ) < kq := Nat.cast_pos.mpr hkq
  have hi : ((1+κ)*((a.n : ℚ)/D)).floor.toNat = (kq+kp)*a.n/(kq*D) := by
    apply floor_frac
    rw [hκ]
    push_cast
    field_simp
  have hj : ((1-κ)*((a.n : ℚ)/D)).floor.toNat = (kq-kp)*a.n/(kq*D) := by
    apply floor_frac
    rw [hκ, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul]
    field_simp
  simp only [spanI, decide_eq_true_eq] at h
  obtain ⟨hprice, hiN, hjN, hpos, hlohi, hI1, hJ1, hHi, hLo, hV⟩ := h
  set i := (kq+kp)*a.n/(kq*D) with hi_def
  set j := (kq-kp)*a.n/(kq*D) with hj_def
  set A : ℤ := ((kq : ℤ)+kp)*(m (i+1) : ℤ)-((kq : ℤ)-kp)*(m (j+1) : ℤ) with hA
  set B : ℤ := (p i : ℤ)-(i : ℤ)*(m (i+1) : ℤ)-((p j : ℤ)-(j : ℤ)*(m (j+1) : ℤ)) with hB
  simp only [SweepSpan.checkF, IntPort.toPort, hi, hj, Bool.and_eq_true, decide_eq_true_eq]
  -- The rational ceiling bounds.
  have hx : (1+κ)*((a.n : ℚ)/D) = ((kq+kp)*a.n : ℕ)/((kq*D : ℕ) : ℚ) := by
    rw [hκ]; push_cast; field_simp
  have hy : (1-κ)*((a.n : ℚ)/D) = ((kq-kp)*a.n : ℕ)/((kq*D : ℕ) : ℚ) := by
    rw [hκ, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul]; field_simp
  have hx' : (1+κ)*((b.n : ℚ)/D) = ((kq+kp)*b.n : ℕ)/((kq*D : ℕ) : ℚ) := by
    rw [hκ]; push_cast; field_simp
  have hy' : (1-κ)*((b.n : ℚ)/D) = ((kq-kp)*b.n : ℕ)/((kq*D : ℕ) : ℚ) := by
    rw [hκ, Nat.cast_mul, Nat.cast_sub hle, Nat.cast_mul]; field_simp
  have hkD : (0 : ℚ) < ((kq*D : ℕ) : ℚ) := by positivity
  refine ⟨⟨hprice, hiN, hjN, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hx]; exact Nat.cast_div_le
  · rw [hx', div_le_iff₀ hkD]; exact_mod_cast hI1
  · rw [hy]; exact Nat.cast_div_le
  · rw [hy', div_le_iff₀ hkD]; exact_mod_cast hJ1
  -- The quadratic row.
  have ha : ((1+κ)*(m (i+1) : ℚ)-(1-κ)*(m (j+1) : ℚ))/(2*κ) = (A : ℚ)/(2*kp) := by
    rw [hA, hκ]; push_cast; field_simp
  have hb : ((p i : ℚ)-i*(m (i+1) : ℚ)-((p j : ℚ)-j*(m (j+1) : ℚ)))/(2*κ) =
      (kq : ℚ)*B/(2*kp) := by
    rw [hB, hκ]; push_cast; field_simp
  simp only [SweepSpan.quadraticF, QuadraticRow.check, decide_eq_true_eq, ha, hb]
  have han : (0 : ℚ) < a.n := Nat.cast_pos.mpr hpos
  have hbn : (0 : ℚ) < b.n := han.trans_le (Nat.cast_le.mpr hlohi)
  have hLS : (0 : ℚ) < LayerScale := by norm_num [LayerScale]
  refine ⟨div_pos han hDq, div_le_div_of_nonneg_right (Nat.cast_le.mpr hlohi) hDq.le, ?_, ?_, ?_⟩
  · rw [quad_value hkpq.ne' hDq.ne' hbn.ne', div_le_div_iff₀ (by positivity) hLS]
    have h := (Int.cast_le (R := ℚ)).mpr hHi
    push_cast [LayerScale] at h ⊢
    linarith
  · rw [quad_value hkpq.ne' hDq.ne' han.ne', div_le_div_iff₀ (by positivity) hLS]
    have h := (Int.cast_le (R := ℚ)).mpr hLo
    push_cast [LayerScale] at h ⊢
    linarith
  · intro hneg hvlo hvhi
    have hBneg : (B : ℚ) < 0 := by
      by_contra hc
      replace hc := not_lt.mp hc
      have : (0 : ℚ) ≤ (kq : ℚ)*B/(2*kp) :=
        div_nonneg (mul_nonneg hkqq.le hc) (by positivity)
      linarith
    have hE : (0 : ℚ) < -2*kq*B := by nlinarith
    have hB0 : (B : ℚ) ≠ 0 := hBneg.ne
    have hkp0 : (kp : ℚ) ≠ 0 := hkpq.ne'
    have hkq0 : (kq : ℚ) ≠ 0 := hkqq.ne'
    have hval : -((A : ℚ)/(2*kp))/(2*((kq : ℚ)*B/(2*kp))) = A/(-2*kq*B) := by
      field_simp
    rw [hval, one_div_div, div_le_div_iff₀ hbn hE] at hvlo
    rw [hval, one_div_div, div_le_div_iff₀ hE han] at hvhi
    rw [vertex_value hkpq.ne' hE.ne', div_le_div_iff₀ (by positivity) hLS]
    have hBi : B < 0 := by exact_mod_cast hBneg
    have h1 : (D : ℤ)*(-2*kq*B) ≤ A*b.n := by
      have : (((D : ℤ)*(-2*kq*B) : ℤ) : ℚ) ≤ ((A*b.n : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have h2 : A*a.n ≤ (D : ℤ)*(-2*kq*B) := by
      have : ((A*a.n : ℤ) : ℚ) ≤ (((D : ℤ)*(-2*kq*B) : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    have h := (Int.cast_le (R := ℚ)).mpr (hV hBi h1 h2)
    push_cast [LayerScale] at h ⊢
    linarith

theorem checkSweepI_sound {N D kp kq : ℕ} {m p : ℕ → ℕ} (hD : 0 < D) (hkp : 0 < kp)
    (hle : kp ≤ kq) {κ : ℚ} (hκ : κ = (kp : ℚ)/kq) (exit : IntPort) (ps : List IntPort) :
    ∀ a, checkSweepI N D kp kq m p exit a ps = true →
      checkSweepF N m p κ (exit.toPort D) (a.toPort D)
        (spansFromPorts κ (a.toPort D) (ps.map (IntPort.toPort D))) = true := by
  induction ps with
  | nil =>
    intro a h
    have he : a = exit := of_decide_eq_true h
    simp [checkSweepF, spansFromPorts, he]
  | cons b bs ih =>
    intro a h
    simp only [checkSweepI, Bool.and_eq_true] at h
    simp only [List.map_cons, spansFromPorts, checkSweepF, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by simp [IntPort.toPort], spanI_sound hD hkp hle hκ h.1⟩, ?_⟩
    exact ih b h.2

theorem sweepAllInt_of {N D kp kq : ℕ} {M P : Array ℕ} {m p : ℕ → ℕ} {κ : ℚ}
    (hm : Agrees M m (N+1)) (hp : Agrees P p (N+1)) (hD : 0 < D) (hkp : 0 < kp)
    (hle : kp ≤ kq) (hκ : κ = (kp : ℚ)/kq) {cs : List IntChunk}
    (h : cs.all (IntChunk.checkI N D kp kq m p) = true) :
    (cs.map (IntChunk.toChunk D κ)).all (SweepChunk.check N M P κ) = true := by
  simp only [List.all_eq_true, List.mem_map] at h ⊢
  rintro _ ⟨c, hc, rfl⟩
  exact checkSweep_of_F hm hp _ _
    (checkSweepI_sound hD hkp hle hκ c.exit c.ports c.enter (h c hc))

end Legendre.P2.Smooth.Wheel
