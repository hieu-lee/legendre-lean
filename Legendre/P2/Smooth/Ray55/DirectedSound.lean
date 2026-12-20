import Legendre.P2.Smooth.Ray55.Model

namespace Legendre.P2.Smooth.Ray55

noncomputable section

private theorem ceilDiv_mul_ge {n d : Nat} (hd : 0 < d) : n ≤ ceilDiv n d * d := by
  unfold ceilDiv
  have hmod := Nat.mod_lt (n+d-1) hd
  have hdiv := Nat.div_add_mod (n+d-1) d
  rw [Nat.mul_comm d ((n+d-1)/d)] at hdiv
  omega

private theorem scale_pos : (0 : ℝ) < unitScale := by norm_num [unitScale]

private theorem scaled_nonneg (a : Nat) : 0 ≤ scaled55 a := by
  unfold scaled55
  positivity

private theorem scaled_mono {a b : Nat} (h : a ≤ b) : scaled55 a ≤ scaled55 b := by
  unfold scaled55
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) scale_pos.le

private theorem scaled_add' (a b : Nat) : scaled55 (a+b) = scaled55 a + scaled55 b := by
  unfold scaled55
  push_cast
  ring

/-- The unchecked real product is bounded by the upward-rounded natural product. -/
theorem mulUp_sound (a b : Nat) : scaled55 a * scaled55 b ≤ scaled55 (mulUp a b) := by
  have h : a*b ≤ (mulUp a b)*unitScale := ceilDiv_mul_ge (by decide)
  have hr : (a : ℝ)*(b : ℝ) ≤ (mulUp a b : ℝ)*(unitScale : ℝ) := by exact_mod_cast h
  unfold scaled55
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos scale_pos scale_pos) scale_pos).mpr
  exact mul_le_mul_of_nonneg_right hr scale_pos.le |>.trans_eq (by ring)

/-- The unchecked real quotient is bounded by the upward-rounded natural quotient. -/
theorem divUp_sound {a b : Nat} (hb : 0 < b) :
    scaled55 a / scaled55 b ≤ scaled55 (divUp a b) := by
  have h : a*unitScale ≤ (divUp a b)*b := ceilDiv_mul_ge hb
  have hr : (a : ℝ)*(unitScale : ℝ) ≤ (divUp a b : ℝ)*(b : ℝ) := by exact_mod_cast h
  unfold scaled55
  calc
    _ = (a : ℝ)/(b : ℝ) := by
      field_simp [scale_pos.ne', (Nat.cast_pos.mpr hb : (0 : ℝ) < b).ne']
    _ ≤ _ := (div_le_div_iff₀ (Nat.cast_pos.mpr hb) scale_pos).mpr hr

private theorem shareUp_sound {a d v : Nat} (hd : 0 < d) :
    ((a : ℝ)/(d : ℝ))*scaled55 v ≤ scaled55 (ceilDiv (a*v) d) := by
  have h : a*v ≤ ceilDiv (a*v) d * d := ceilDiv_mul_ge hd
  have hr : (a : ℝ)*(v : ℝ) ≤ (ceilDiv (a*v) d : ℝ)*(d : ℝ) := by exact_mod_cast h
  have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  unfold scaled55
  rw [div_mul_div_comm]
  apply (div_le_div_iff₀ (mul_pos hd' scale_pos) scale_pos).mpr
  exact mul_le_mul_of_nonneg_right hr scale_pos.le |>.trans_eq (by ring)

private theorem moment_columns_sound {p : Price} {h : Heights} {inv : Nat} {x : ℝ}
    (hx : 0 ≤ x) (hInv : x ≤ scaled55 inv)
    (hS : mulUp (mulUp phaseFactor p.phase) (mulUp inv inv) ≤ h.signed)
    (hM : mulUp phaseFactor (mulUp p.auxiliary (2*mulUp p.moment inv+p.auxiliary)) ≤ h.mixed) :
    scaled55 phaseFactor * (scaled55 p.phase * x^2) ≤ scaled55 h.signed ∧
    scaled55 phaseFactor * (scaled55 p.auxiliary *
      (2*scaled55 p.moment*x + scaled55 p.auxiliary)) ≤ scaled55 h.mixed := by
  have hf := scaled_nonneg phaseFactor
  have hp := scaled_nonneg p.phase
  have ha := scaled_nonneg p.auxiliary
  have hm := scaled_nonneg p.moment
  have hxx : x^2 ≤ scaled55 (mulUp inv inv) := by
    rw [sq]
    exact (mul_le_mul hInv hInv hx (scaled_nonneg inv)).trans (mulUp_sound inv inv)
  have hpm : scaled55 p.moment*x ≤ scaled55 (mulUp p.moment inv) :=
    (mul_le_mul_of_nonneg_left hInv hm).trans (mulUp_sound p.moment inv)
  constructor
  · rw [← mul_assoc]
    exact (mul_le_mul (mulUp_sound phaseFactor p.phase) hxx (sq_nonneg _)
        (scaled_nonneg (mulUp phaseFactor p.phase))).trans
      ((mulUp_sound (mulUp phaseFactor p.phase) (mulUp inv inv)).trans (scaled_mono hS))
  · have hsum : 2*scaled55 p.moment*x + scaled55 p.auxiliary ≤
        scaled55 (2*mulUp p.moment inv + p.auxiliary) := by
      rw [show 2*mulUp p.moment inv = mulUp p.moment inv + mulUp p.moment inv by omega,
        scaled_add', scaled_add']
      linarith
    have hb := (mul_le_mul_of_nonneg_left hsum ha).trans
      (mulUp_sound p.auxiliary (2*mulUp p.moment inv+p.auxiliary))
    exact (mul_le_mul_of_nonneg_left hb hf).trans
      ((mulUp_sound phaseFactor (mulUp p.auxiliary (2*mulUp p.moment inv+p.auxiliary))).trans
        (scaled_mono hM))

/-- The three scalar ordinary-square prices in the integer receipt dominate
the corresponding real formulas at the supplied directed atoms. -/
theorem ordinaryPrice_sound {row : Row} (hm : row.method = .ordinary)
    (h : checkPrice row = true) :
    let p := row.atoms
    let G := scaled55 p.gram
    1/G ≤ scaled55 row.heights.main ∧
    scaled55 phaseFactor*(scaled55 p.phase*(1/G)^2) ≤ scaled55 row.heights.signed ∧
    scaled55 phaseFactor*(scaled55 p.auxiliary *
      (2*scaled55 p.moment*(1/G)+scaled55 p.auxiliary)) ≤ scaled55 row.heights.mixed := by
  simp only [checkPrice, hm, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hG, hmain, hsigned, hmixed, _⟩, _⟩ := h
  have hinv : 1/scaled55 row.atoms.gram ≤ scaled55 (divUp unitScale row.atoms.gram) := by
    simpa only [show scaled55 unitScale = 1 by unfold scaled55; exact div_self scale_pos.ne'] using
      divUp_sound (a := unitScale) hG
  exact ⟨hinv.trans (scaled_mono hmain),
    moment_columns_sound (one_div_nonneg.mpr (scaled_nonneg _)) hinv hsigned hmixed⟩

/-- The tilt checker uses the squared small-axis share in the mean and the
unsquared large-axis share in the mixed moment. -/
theorem tiltPrice_sound {row : Row} {k : Nat} (hm : row.method = .tilt k)
    (h : checkPrice row = true) :
    let p := row.atoms
    let u : ℝ := (k : ℝ)/256
    let x := (1-u)/scaled55 p.gram
    (1-u^2)/scaled55 p.gram + u^2/scaled55 p.smallGram ≤ scaled55 row.heights.main ∧
    scaled55 phaseFactor*(scaled55 p.phase*x^2) ≤ scaled55 row.heights.signed ∧
    scaled55 phaseFactor*(scaled55 p.auxiliary *
      (2*scaled55 p.moment*x+scaled55 p.auxiliary)) ≤ scaled55 row.heights.mixed := by
  simp only [checkPrice, hm, decide_eq_true_eq] at h
  obtain ⟨hk,hG,hG0,hmain,hsigned,hmixed,_,_,_,_⟩ := h
  let p := row.atoms
  let u : ℝ := (k : ℝ)/256
  let I := divUp unitScale p.gram
  let I₀ := divUp unitScale p.smallGram
  let b := ceilDiv ((256^2-k^2)*I) (256^2)
  let s := if k = 0 then 0 else ceilDiv (k^2*I₀) (256^2)
  let v := ceilDiv ((256-k)*I) 256
  have hk' : k ≤ 256 := hk.trans (by decide)
  have hkR : (k : ℝ) ≤ 256 := by exact_mod_cast hk'
  have hu : 0 ≤ u := by unfold u; positivity
  have hu1 : u ≤ 1 := (div_le_one (by norm_num)).mpr hkR
  have hinv : 1/scaled55 p.gram ≤ scaled55 I := by
    simpa only [show scaled55 unitScale = 1 by unfold scaled55; exact div_self scale_pos.ne', I, p]
      using divUp_sound (a := unitScale) hG
  have huMul : (1-u)/scaled55 p.gram ≤ scaled55 v := by
    have hs := shareUp_sound (a := 256-k) (v := I) (by decide : 0 < 256)
    have he : ((256-k : Nat) : ℝ)/((256 : Nat) : ℝ) = 1-u := by
      rw [Nat.cast_sub hk']
      unfold u
      ring
    rw [he] at hs
    calc
      _ = (1-u) * (1/scaled55 p.gram) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hinv (sub_nonneg.mpr hu1)).trans hs
  have hb : (1-u^2)/scaled55 p.gram ≤ scaled55 b := by
    have hk2 : k^2 ≤ 256^2 := Nat.pow_le_pow_left hk' 2
    have he : ((256^2-k^2 : Nat) : ℝ)/((256^2 : Nat) : ℝ) = 1-u^2 := by
      rw [Nat.cast_sub hk2]
      push_cast
      unfold u
      ring
    have hs := shareUp_sound (a := 256^2-k^2) (v := I) (by decide : 0 < 256^2)
    rw [he] at hs
    have hh : 0 ≤ 1-u^2 := by simpa using sub_nonneg.mpr (pow_le_pow_left₀ hu hu1 2)
    calc
      _ = (1-u^2)*(1/scaled55 p.gram) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hinv hh).trans hs
  have hsmall : u^2/scaled55 p.smallGram ≤ scaled55 s := by
    by_cases hk0 : k = 0
    · simp [u,s,hk0,scaled55]
    · have hinv₀ : 1/scaled55 p.smallGram ≤ scaled55 I₀ := by
        simpa only [show scaled55 unitScale = 1 by unfold scaled55; exact div_self scale_pos.ne', I₀, p]
          using divUp_sound (a := unitScale) (hG0 hk0)
      have he : ((k^2 : Nat) : ℝ)/((256^2 : Nat) : ℝ) = u^2 := by push_cast; unfold u; ring
      have hs := shareUp_sound (a := k^2) (v := I₀) (by decide : 0 < 256^2)
      rw [he] at hs
      unfold s
      rw [ite_eq_right hk0]
      calc
        _ = u^2*(1/scaled55 p.smallGram) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hinv₀ (sq_nonneg u)).trans hs
  have hMean : (1-u^2)/scaled55 p.gram + u^2/scaled55 p.smallGram ≤ scaled55 row.heights.main := by
    exact (add_le_add hb hsmall).trans ((scaled_add' b s).symm.le.trans (scaled_mono hmain))
  have hx : 0 ≤ (1-u)/scaled55 p.gram := div_nonneg (sub_nonneg.mpr hu1) (scaled_nonneg _)
  exact ⟨hMean, moment_columns_sound hx huMul hsigned hmixed⟩

end

end Legendre.P2.Smooth.Ray55
