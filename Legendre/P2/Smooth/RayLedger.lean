import Legendre.P2.Smooth.RayAbelSound

namespace Legendre.P2.Smooth.Ray

open Finset Greaves Real Ray55
noncomputable section

variable {R : Ray}

/-- The selected wheel, tilt, or ordinary repair gives the two priced
columns at each actual outer prime, before applying Abel. -/
def OuterPriceTransfer (R : Ray) : Prop :=
  ∀ n i q r, R.InSlab n → R.InRow i r → R.InPrimeCell n i q →
    R.priceRatio n q * R.quotient n q (fun m => R.linearCharge n m q) ≤
      ((R.U : ℝ)-R.logCoordinate n q) *
        (scaled r.heights.base + R.attenuation n i q * scaled r.heights.damped)

/-- The averaged square identity for the finite window measure, with
arbitrary finite support. -/
def AverageSquareTransfer (R : Ray) : Prop :=
  ∀ n q D f, R.InSlab n → 0 < q →
    (∀ d ∉ D, f d = 0) →
    R.quotient n q (fun v => (∑ d ∈ v.divisors, f d)^2) =
      R.shortLength n / q * nominalSquare D f + R.signedSquareError n q D D f f

theorem unit_pos (C : R.Certificate) {n : ℕ} (hn : R.InSlab n) : 0 < R.unit n :=
  div_pos (shortLength_pos C hn) (ell_pos C hn)

private theorem averageWeight_nonneg (C : R.Certificate) {n : ℕ} (hn : R.InSlab n)
    (m : ℕ) : 0 ≤ Window.translateWeight ((n : ℝ)^2) (R.shortLength n) (R.shiftLength n) m :=
  Window.translateWeight_nonneg _ _ (shiftLength_pos C hn) m

private theorem qCell_pos {n i q : ℕ} (hq : R.InPrimeCell n i q) : 0 < q :=
  (mem_primesIn.mp hq).1.pos

private theorem qCell_weight (C : R.Certificate) {n i q : ℕ} (hn : R.InSlab n) (hq : R.InPrimeCell n i q)
    (hi : i < R.header.count) :
    R.deficit n q = (R.U : ℝ)-R.logCoordinate n q ∧ 0 ≤ R.deficit n q := by
  have hℓ := ell_pos C hn
  have hp : (0 : ℝ) < q := Nat.cast_pos.mpr (qCell_pos hq)
  have hlog := Real.log_le_log hp (mem_primesIn.mp hq).2.2.le
  change Real.log (q : ℝ) ≤ Real.log (Real.exp (R.ell n * R.edgeAt (i+1))) at hlog
  rw [Real.log_exp] at hlog
  have hU : R.edgeAt (i+1) ≤ (R.U : ℝ) := by
    rw [← edge_stop C]
    exact edgeAt_mono R (Nat.succ_le_of_lt hi)
  have hw : R.logCoordinate n q ≤ (R.U : ℝ) :=
    ((div_le_iff₀ hℓ).mpr (by linarith)).trans hU
  have hW : (R.W : ℝ) = (R.U : ℝ)-(R.V : ℝ) := by simp [W]
  have hmin : R.logCoordinate n q - (R.V : ℝ) ≤ (R.W : ℝ) := by linarith
  unfold deficit linearWeight
  rw [min_eq_right hmin]
  constructor <;> linarith

private theorem checkedRow {p exit : Port} {budget j : ℕ} {rows : List Row} {r : Row}
    (hs : RayReceipt.scan R.parameters R.header exit p budget rows = true) (hr : rows[j]? = some r) :
    RayReceipt.checkPrice R.parameters r = true ∧ ∃ prev, RayReceipt.checkAbel R.parameters R.header (p.index+j) prev r = true := by
  induction rows generalizing p budget j with
  | nil => simp at hr
  | cons row rows ih =>
    simp only [RayReceipt.scan, Bool.and_eq_true] at hs
    cases j with
    | zero =>
      have he : row = r := Option.some.inj hr
      subst r
      exact ⟨hs.1.1.1, p.heights, by simpa using hs.1.1.2⟩
    | succ j =>
      obtain ⟨hprice,prev,hAbel⟩ := ih hs.2 (show rows[j]? = some r from hr)
      exact ⟨hprice,prev,by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hAbel⟩

private theorem row_price_checked (C : R.Certificate) {i : ℕ} {r : Row} (hr : R.InRow i r) : RayReceipt.checkPrice R.parameters r = true := by
  obtain ⟨c,hc,j,hj,_⟩ := hr
  exact (checkedRow (R := R) (List.all_eq_true.mp C.chunks c hc) hj).1

private theorem row_index_in_range (C : R.Certificate) {c : Chunk} {i j : ℕ} {r : Row}
    (h : RayReceipt.check R.parameters R.header c = true) (hj : c.rows[j]? = some r) (he : i = c.enter.index+j) :
    i < R.header.count := by
  obtain ⟨_, hv⟩ := (checkedRow (R := R) h hj).2
  simp only [RayReceipt.checkAbel, Bool.and_eq_true, decide_eq_true_eq] at hv
  have ht := hv.1.2.1
  rw [← he, ← edge_succ R.header i, ← edge_finish C] at ht
  by_contra! hidx
  have hs : R.header.count < i+1 := Nat.lt_succ_of_le hidx
  have hlt : edge R.header R.header.count < edge R.header (i+1) :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hs (stride_pos C)) _
  exact hlt.not_ge ht

private theorem checked_wheel_shape {r : Row} {lo hi : Nat}
    (h : RayReceipt.checkPrice R.parameters r = true) (hm : r.method = .wheel lo hi) :
    r.heights.base = r.heights.wheel ∧ r.heights.damped = 0 := by
  simp only [RayReceipt.checkPrice, Ray55.checkPrice, hm, decide_eq_true_eq] at h
  obtain ⟨_,_,_,ha,hb,hc,hd,he,_⟩ := h
  simp [Heights.base, Heights.damped, ha,hb,hc,hd,he]

/-- The pointwise majorant, support, and nominal quote of a single legacy row. -/
def CorrectionGramShellAt (R : Ray) (n i q : ℕ) (r : Row) : Prop :=
  match r.method with
  | .wheel _ _ => True
  | _ =>
    (∀ m ∈ squareWindow n, q ∣ m → R.linearCharge n (m/q) q ≤
      R.deficit n q * (R.polynomialValue n i r (m/q))^2) ∧
    (∀ d, d ∉ R.baseSupport n i r ∪ R.activeSupport n i r → R.polynomial n i r d = 0) ∧
    R.ell n * nominalSquare (R.baseSupport n i r ∪ R.activeSupport n i r) (R.polynomial n i r) ≤
      scaled (r.heights.main+r.heights.diagonal+r.heights.cross)

/-- Feed the normalized quotes for an arbitrary finite square into the
shared Abel row. Its primary error may be any real number. -/
theorem squarePrice_of_row (C : R.Certificate) {n i q : ℕ} {r : Row}
    (hn : R.InSlab n) (hq : R.InPrimeCell n i q) (hi : i < R.header.count)
    (hS : R.AverageSquareTransfer) {D : Finset ℕ} {f : ℕ → ℝ} {primary : ℝ}
    (hpt : ∀ m ∈ squareWindow n, q ∣ m → R.linearCharge n (m/q) q ≤
      R.deficit n q * (∑ d ∈ (m/q).divisors, f d)^2)
    (hsupport : ∀ d ∉ D, f d = 0)
    (hgram : R.ell n * nominalSquare D f ≤ scaled (r.heights.main+r.heights.diagonal+r.heights.cross))
    (hsigned : R.priceRatio n q * primary ≤ R.attenuation n i q * scaled r.heights.signed)
    (hmixed : |R.priceRatio n q * (R.signedSquareError n q D D f f-primary)| ≤
      R.attenuation n i q * scaled r.heights.mixed) :
    R.priceRatio n q * R.quotient n q (fun m => R.linearCharge n m q) ≤
      ((R.U : ℝ)-R.logCoordinate n q) *
        (scaled r.heights.base + R.attenuation n i q * scaled r.heights.damped) := by
  have hp := qCell_pos hq
  have hp' : 0 < (q : ℝ) := Nat.cast_pos.mpr hp
  have hunit := unit_pos C hn
  have hAn := shortLength_pos C hn
  have hℓ := ell_pos C hn
  have hprice : 0 ≤ R.priceRatio n q := div_nonneg hp'.le hunit.le
  have ⟨hdef, hnonneg⟩ := qCell_weight C hn hq hi
  have hq' : R.quotient n q (fun m => R.linearCharge n m q) ≤
      R.deficit n q * R.quotient n q (fun m => (∑ d ∈ m.divisors, f d)^2) := by
    unfold quotient average
    rw [mul_sum]
    apply sum_le_sum
    intro m hwin
    by_cases hdiv : q ∣ m
    · simpa only [ite_eq_left hdiv, mul_left_comm] using
        mul_le_mul_of_nonneg_left (hpt m hwin hdiv) (averageWeight_nonneg C hn m)
    · simp [hdiv]
  rw [hS n q D f hn hp hsupport] at hq'
  have hmixed' := (le_abs_self _).trans hmixed
  have hErr : R.priceRatio n q * R.signedSquareError n q D D f f ≤ R.attenuation n i q * scaled r.heights.damped := by
    calc
      _ = R.priceRatio n q * primary +
          R.priceRatio n q * (R.signedSquareError n q D D f f - primary) := by ring
      _ ≤ R.attenuation n i q * scaled r.heights.signed +
          R.attenuation n i q * scaled r.heights.mixed := add_le_add hsigned hmixed'
      _ = _ := by
        unfold scaled Heights.damped
        push_cast
        ring
  have hBase : scaled (r.heights.main+r.heights.diagonal+r.heights.cross) ≤ scaled r.heights.base := by
    unfold scaled Heights.base
    push_cast
    have hw : 0 ≤ (r.heights.wheel : ℝ) / unitScale := by positivity
    linarith
  have hcancel : R.priceRatio n q * (R.shortLength n / q) = R.ell n := by
    unfold priceRatio unit
    field_simp [hp'.ne', hAn.ne', hℓ.ne']
  calc
    _ ≤ R.priceRatio n q * (R.deficit n q *
        (R.shortLength n / q * nominalSquare D f +
          R.signedSquareError n q D D f f)) := mul_le_mul_of_nonneg_left hq' hprice
    _ = R.deficit n q *
        (R.ell n * nominalSquare D f +
          R.priceRatio n q * R.signedSquareError n q D D f f) := by rw [← hcancel]; ring
    _ ≤ _ := by
      rw [← hdef]
      exact mul_le_mul_of_nonneg_left (add_le_add (hgram.trans hBase) hErr) hnonneg

/-- Assemble the quote of one wheel, tilt or ordinary row. -/
theorem outerPrice_of_legacy_row (C : R.Certificate) {n i q : ℕ} {r : Row}
    (hn : R.InSlab n) (hr : R.InRow i r) (hq : R.InPrimeCell n i q)
    (hL : R.LinearGreavesInputs) (hG : R.CorrectionGramShellAt n i q r)
    (hM : R.priceRatio n q * R.primaryError n i q r ≤ R.attenuation n i q * scaled r.heights.signed)
    (hX : |R.priceRatio n q * (R.totalError n i q r-R.primaryError n i q r)| ≤
      R.attenuation n i q * scaled r.heights.mixed)
    (hW : R.WheelLayerInputs) (hS : R.AverageSquareTransfer) :
    R.priceRatio n q * R.quotient n q (fun m => R.linearCharge n m q) ≤
      ((R.U : ℝ)-R.logCoordinate n q) *
        (scaled r.heights.base + R.attenuation n i q * scaled r.heights.damped) := by
  have hi : i < R.header.count := by
    -- The row geometry is part of its checked chunk.
    obtain ⟨c,hc,k,hk,he⟩ := hr
    have hchecked := List.all_eq_true.mp C.chunks c hc
    exact row_index_in_range C hchecked hk he
  have ⟨hdef, hnonneg⟩ := qCell_weight C hn hq hi
  have hprice : 0 ≤ R.priceRatio n q := div_nonneg (Nat.cast_nonneg _) (unit_pos C hn).le
  cases hm : r.method with
  | wheel lo up =>
    have hcap := hW n i q r lo up hn hr hq hm
    have hpt := (hL n hn).2 i q hq
    have hq' : R.quotient n q (fun m => R.linearCharge n m q) ≤
        R.deficit n q * R.quotient n q (fun m => I m (R.z n)) := by
      unfold quotient average
      rw [mul_sum]
      apply sum_le_sum
      intro m _
      by_cases h : q ∣ m
      · simpa only [ite_eq_left h, mul_left_comm] using
          mul_le_mul_of_nonneg_left (hpt (m/q)) (averageWeight_nonneg C hn m)
      · simp [h]
    have hb := mul_le_mul_of_nonneg_left hq' hprice
    have hm' := mul_le_mul_of_nonneg_left hcap hnonneg
    have hshape := checked_wheel_shape (R := R) (row_price_checked C hr) hm
    rw [hshape.1, hshape.2, ← hdef, show scaled 0 = 0 by simp [scaled], mul_zero, add_zero]
    exact hb.trans ((mul_left_comm _ _ _).le.trans hm')
  | tilt _ | ordinary =>
    rw [CorrectionGramShellAt, hm] at hG
    obtain ⟨hpt, hsupport, hgram⟩ := hG
    exact squarePrice_of_row C (r := r) (D := R.baseSupport n i r ∪ R.activeSupport n i r)
      (f := R.polynomial n i r) (primary := R.primaryError n i q r) hn hq hi hS hpt hsupport hgram hM hX

/-- Convert the wheel transfer and the corrected square's nominal and two
error prices into the same pointwise format needed by the Abel stream. -/
theorem outerPrice_of_inputs (C : R.Certificate) (hL : R.LinearGreavesInputs) (hG : R.CorrectionGramShellInputs)
    (hM : R.SignedPeriodicInputs) (hX : R.MixedMomentInputs)
    (hW : R.WheelLayerInputs) (hS : R.AverageSquareTransfer) : R.OuterPriceTransfer := by
  intro n i q r hn hr hq
  exact outerPrice_of_legacy_row C hn hr hq hL (hG n i q r hn hr hq)
    (hM n i q r hn hr hq) (hX n i q r hn hr hq) hW hS

private theorem primeInterval {u t v : ℝ} (hut : u ≤ t) (htv : t ≤ v) (f : ℕ → ℝ) :
    (∑ q ∈ primesIn u v, f q) - (∑ q ∈ primesIn u t, f q) =
    ∑ q ∈ primesIn t v, f q := by
  have hsub : primesIn u t ⊆ primesIn u v := fun p hp => by
    obtain ⟨hq, hl, hr⟩ := mem_primesIn.mp hp
    exact mem_primesIn.mpr ⟨hq, hl, hr.trans_le htv⟩
  rw [← sum_sdiff_eq_sub hsub]
  congr 1
  ext p
  simp only [mem_sdiff, mem_primesIn]
  constructor
  · rintro ⟨⟨hp, hl, hr⟩, hn⟩
    exact ⟨hp, le_of_not_gt (fun h => hn ⟨hp, hl, h⟩), hr⟩
  · rintro ⟨hp, hl, hr⟩
    exact ⟨⟨hp, hut.trans hl, hr⟩, fun h => h.2.2.not_ge hl⟩

private theorem exchange (n : ℕ) (u v : ℝ) (f : ℕ → ℕ → ℝ) :
    R.average n (fun m => ∑ q ∈ factorsBetween m u v, f q (m/q)) =
      ∑ q ∈ primesIn u v, R.quotient n q (f q) := by
  unfold quotient average
  simp only [mul_sum, mul_ite, mul_zero, ← sum_filter]
  apply sum_comm'
  intro m q
  simp only [factorsBetween, mem_filter, mem_primesIn]
  constructor
  · rintro ⟨hm, hq, hl, hr⟩
    obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hq
    exact ⟨⟨hm,hd⟩, hp, hl, hr⟩
  · rintro ⟨⟨hm, hd⟩, hp, hl, hr⟩
    have hm' : m ≠ 0 := ((Nat.zero_le _).trans_lt (mem_Ioo.mp hm).1).ne'
    exact ⟨hm, Nat.mem_primeFactors.mpr ⟨hp, hd, hm'⟩, hl, hr⟩

theorem rayIndex (C : R.Certificate) {i : ℕ} {r : Row} (hr : R.InRow i r) :
    i < R.header.count := by
  obtain ⟨c,hc,k,hk,he⟩ := hr
  exact row_index_in_range C (List.all_eq_true.mp C.chunks c hc) hk he

private theorem cut_mono (C : R.Certificate) {n : ℕ} (hn : R.InSlab n) : Monotone (R.cut n) := by
  intro x y h
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (ell_pos C hn).le)

private theorem outer_step (C : R.Certificate) {n i r} (hn : R.InSlab n) (hr : R.InRow i r) (hP : R.OuterPriceTransfer) :
    R.outer n (R.edgeAt (i+1)) - R.outer n (R.edgeAt i) ≤
      scaled r.heights.base *
        (R.weightedPrimeSuffix n (R.edgeAt i)-R.weightedPrimeSuffix n (R.edgeAt (i+1))) +
      scaled r.heights.damped * R.dampedPrimeMass n (R.edgeAt i) (R.edgeAt (i+1)) := by
  have hi := rayIndex C hr
  have ha : R.Z n ≤ R.cut n (R.edgeAt i) := by
    unfold Z
    rw [← edge_start C]
    exact cut_mono C hn (edgeAt_mono R (Nat.zero_le i))
  have hb := cut_mono C hn (edgeAt_mono R (show i ≤ i+1 by omega))
  have hc : R.cut n (R.edgeAt (i+1)) ≤ R.y n := by
    unfold y
    rw [← edge_stop C]
    exact cut_mono C hn (edgeAt_mono R hi)
  have hmass : R.weightedPrimeSuffix n (R.edgeAt i) - R.weightedPrimeSuffix n (R.edgeAt (i+1)) =
      ∑ q ∈ primesIn (R.cut n (R.edgeAt i)) (R.cut n (R.edgeAt (i+1))),
        ((R.U : ℝ)-R.logCoordinate n q)/(q : ℝ) := by
    unfold weightedPrimeSuffix
    have hsplit := primeInterval hb hc (fun q => ((R.U : ℝ)-R.logCoordinate n q)/(q : ℝ))
    linarith only [hsplit]
  rw [hmass]
  unfold outer dampedPrimeMass
  have hf (s : ℝ) :
      R.average n (fun m => ∑ q ∈ factorsBetween m (R.Z n) (R.cut n s), R.linearCharge n (m/q) q) =
        ∑ q ∈ primesIn (R.Z n) (R.cut n s), R.quotient n q (fun m => R.linearCharge n m q) :=
    exchange (R := R) n (R.Z n) (R.cut n s) (fun q m => R.linearCharge n m q)
  rw [hf (R.edgeAt (i+1)), hf (R.edgeAt i)]
  rw [← sub_div, primeInterval ha hb, div_eq_mul_inv, sum_mul]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro q hq
  have hp : 0 < (q : ℝ) := Nat.cast_pos.mpr (qCell_pos hq)
  have hp' := hP n i q r hn hr hq
  have hbound := mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ (q : ℝ)⁻¹)
  have hcancel : R.priceRatio n q * (q : ℝ)⁻¹ = (R.unit n)⁻¹ := by
    unfold priceRatio
    rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hp.ne', one_mul]
  calc
    _ = R.priceRatio n q * R.quotient n q (fun m => R.linearCharge n m q) * (q : ℝ)⁻¹ := by
      rw [← hcancel]
      ring
    _ ≤ _ := hbound
    _ = _ := by
      unfold attenuation
      simp only [div_eq_mul_inv]
      ring

private theorem height_add (a b : Nat) : scaled (a+b) = scaled a + scaled b := by
  unfold scaled
  push_cast
  ring

private theorem height_dist (a b : Nat) :
    |scaled a-scaled b| = scaled (distance a b) := by
  unfold scaled distance
  by_cases h : a ≤ b
  · rw [Nat.sub_eq_zero_of_le h, zero_add]
    push_cast [Nat.cast_sub h]
    have hab : (a : ℝ) ≤ b := by exact_mod_cast h
    rw [abs_of_nonpos (sub_nonpos.mpr (div_le_div_of_nonneg_right hab (by positivity)))]
    ring
  · have h' : b ≤ a := by omega
    rw [Nat.sub_eq_zero_of_le h', add_zero]
    push_cast [Nat.cast_sub h']
    have hab : (b : ℝ) ≤ a := by exact_mod_cast h'
    rw [abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right hab (by positivity)))]
    ring

private theorem height_jump (a b : Heights) :
    |scaled b.base - scaled a.base| ≤ scaled (a.jump b) := by
  unfold Heights.base Heights.jump
  simp only [height_add]
  rw [show
    scaled b.main + scaled b.diagonal + scaled b.cross + scaled b.wheel -
      (scaled a.main + scaled a.diagonal + scaled a.cross + scaled a.wheel) =
    (scaled b.main-scaled a.main)+(scaled b.diagonal-scaled a.diagonal)+
      (scaled b.cross-scaled a.cross)+(scaled b.wheel-scaled a.wheel) by ring]
  have h₁ := abs_add_le
    ((scaled b.main-scaled a.main)+(scaled b.diagonal-scaled a.diagonal)+
      (scaled b.cross-scaled a.cross))
    (scaled b.wheel-scaled a.wheel)
  have h₂ := abs_add_le
    ((scaled b.main-scaled a.main)+(scaled b.diagonal-scaled a.diagonal))
    (scaled b.cross-scaled a.cross)
  have h₃ := abs_add_le (scaled b.main-scaled a.main) (scaled b.diagonal-scaled a.diagonal)
  rw [abs_sub_comm (scaled b.wheel), height_dist] at h₁
  rw [abs_sub_comm (scaled b.cross), height_dist] at h₂
  rw [abs_sub_comm (scaled b.main), abs_sub_comm (scaled b.diagonal), height_dist, height_dist] at h₃
  linarith only [h₁, h₂, h₃]

def suffixError (R : Ray) (n i : ℕ) : ℝ :=
  R.weightedPrimeSuffix n (R.edgeAt i) - R.weightedPrimeIntegral (R.edgeAt i) R.U

private theorem integral_difference (C : R.Certificate) (i : Nat) :
    R.weightedPrimeIntegral (R.edgeAt i) R.U -
      R.weightedPrimeIntegral (R.edgeAt (i+1)) R.U =
      R.weightedPrimeIntegral (R.edgeAt i) (R.edgeAt (i+1)) := by
  have hu := U_pos C
  have ht := edgeAt_pos C
  unfold weightedPrimeIntegral
  rw [Real.log_div hu.ne' (ht i).ne', Real.log_div hu.ne' (ht (i+1)).ne',
    Real.log_div (ht (i+1)).ne' (ht i).ne']
  ring

private theorem row_balance (C : R.Certificate) {n i r p} (hn : R.InSlab n) (hr : R.InRow i r)
    (hP : R.OuterPriceTransfer) (hA : R.AnchorAbelInputs) (hC : CenteredPrimeInputs)
    (ha : RayReceipt.checkAbel R.parameters R.header i p r = true) :
    R.outer n (R.edgeAt (i+1))-R.outer n (R.edgeAt i) +
      scaled r.heights.base*R.suffixError n (i+1) - scaled p.base*R.suffixError n i ≤
      scaled r.debit := by
  have hs := outer_step C hn hr hP
  have ⟨he, hd⟩ := hA hC n i r hn hr
  have hmean : R.weightedPrimeSuffix n (R.edgeAt i)-R.weightedPrimeSuffix n (R.edgeAt (i+1)) =
      R.weightedPrimeIntegral (R.edgeAt i) (R.edgeAt (i+1)) + R.suffixError n i - R.suffixError n (i+1) := by
    unfold suffixError
    linarith only [integral_difference C i]
  rw [hmean] at hs
  have hd' := mul_le_mul_of_nonneg_left hd (by unfold scaled; positivity : 0 ≤ scaled r.heights.damped)
  have hj : (scaled r.heights.base-scaled p.base)*R.suffixError n i ≤
      scaled (p.jump r.heights)*scaled r.loss := by
    calc
      _ ≤ |(scaled r.heights.base-scaled p.base)*R.suffixError n i| := le_abs_self _
      _ = _ := abs_mul _ _
      _ ≤ _ := mul_le_mul (height_jump p r.heights) he (abs_nonneg _)
        (by unfold scaled; positivity)
  have hh := rowDebit_sound C ha
  linarith only [hs, hd', hj, hh]

private theorem chunk_balance (C : R.Certificate) {n : ℕ} (hn : R.InSlab n)
    (hP : R.OuterPriceTransfer) (hA : R.AnchorAbelInputs) (hC : CenteredPrimeInputs)
    {p exit : Port} {rows : List Row} {budget : Nat}
    (hs : RayReceipt.scan R.parameters R.header exit p budget rows = true)
    (hr : ∀ j r, rows[j]? = some r → R.InRow (p.index+j) r) :
    R.outer n (R.edgeAt exit.index)-R.outer n (R.edgeAt p.index) +
      scaled exit.heights.base*R.suffixError n exit.index -
      scaled p.heights.base*R.suffixError n p.index ≤ scaled budget := by
  induction rows generalizing p budget with
  | nil =>
    obtain ⟨rfl, rfl⟩ := of_decide_eq_true hs
    simp [scaled]
  | cons r rs ih =>
    simp only [RayReceipt.scan, Bool.and_eq_true] at hs
    have hnext : R.InRow p.index r := by simpa using hr 0 r rfl
    have hhead := row_balance C hn hnext hP hA hC hs.1.1.2
    have htail := ih hs.2 (fun j row hrow => by
      have hh := hr (j+1) row (show (r::rs)[j+1]? = some row from hrow)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh)
    have hs' := of_decide_eq_true hs.1.2
    have hbudget := height_add r.debit (budget-r.debit)
    rw [Nat.add_sub_of_le hs'] at hbudget
    dsimp only at htail
    linarith only [hhead, htail, hbudget]

private theorem cover_balance (C : R.Certificate) {n : ℕ} (hn : R.InSlab n)
    (hP : R.OuterPriceTransfer) (hA : R.AnchorAbelInputs) (hC : CenteredPrimeInputs)
    {p exit : Port} {rows : List Chunk}
    (hs : Ray55.splice exit p rows = true)
    (hc : rows.all (RayReceipt.check R.parameters R.header) = true)
    (hr : ∀ c ∈ rows, c ∈ R.chunks) :
    R.outer n (R.edgeAt exit.index)-R.outer n (R.edgeAt p.index) +
      scaled exit.heights.base*R.suffixError n exit.index -
      scaled p.heights.base*R.suffixError n p.index ≤ scaled (rows.map Chunk.debit).sum := by
  induction rows generalizing p with
  | nil =>
    have h : p = exit := of_decide_eq_true hs
    subst exit
    simp [scaled]
  | cons c rows ih =>
    simp only [Ray55.splice, Bool.and_eq_true, decide_eq_true_eq] at hs
    simp only [List.all_cons, Bool.and_eq_true] at hc
    obtain ⟨he, ht⟩ := hs
    subst p
    have hfirst := chunk_balance C hn hP hA hC hc.1 (fun j r hj =>
      ⟨c, hr c (by simp), j, hj, rfl⟩)
    have hrest := ih ht hc.2 (fun c hc => hr c (by simp [hc]))
    simp only [List.map_cons, List.sum_cons, height_add]
    linarith only [hfirst, hrest]

theorem outer_bound (C : R.Certificate) {n : ℕ} (hn : R.InSlab n) (hP : R.OuterPriceTransfer)
    (hA : R.AnchorAbelInputs) (hC : CenteredPrimeInputs) :
    R.outer n R.U ≤ scaled R.debitTotal := by
  have h := cover_balance (p := ⟨0, Heights.zero⟩) (exit := R.stop) (rows := R.chunks)
    C hn hP hA hC C.splice C.chunks (fun _ h => h)
  have hstart : R.outer n (R.edgeAt 0) = 0 := by
    rw [edge_start C]
    have he (m : ℕ) : factorsBetween m (R.Z n) (R.cut n R.b) = ∅ := by
      ext q
      simp only [factorsBetween, mem_filter, notMem_empty, iff_false]
      exact fun h => h.2.2.not_ge h.2.1
    simp [outer, average, he]
  have hstop : R.edgeAt R.stop.index = (R.U : ℝ) := by rw [C.terminal, edge_stop C]
  have he : R.suffixError n R.stop.index = 0 := by
    unfold suffixError
    rw [hstop]
    have hempty : primesIn (R.cut n R.U) (R.y n) = ∅ := by
      ext q
      simp only [mem_primesIn, notMem_empty, iff_false]
      exact fun h => h.2.2.not_ge h.2.1
    have hU : (R.U : ℝ) ≠ 0 := (U_pos C).ne'
    simp [weightedPrimeSuffix, weightedPrimeIntegral, hempty, hU]
  change R.outer n (R.edgeAt R.stop.index) - R.outer n (R.edgeAt 0) +
    scaled R.stop.heights.base*R.suffixError n R.stop.index -
    scaled Heights.zero.base*R.suffixError n 0 ≤ _ at h
  rw [hstop, hstart, he, C.debit] at h
  simpa [scaled, Heights.base, Heights.zero] using h

/-- A checked outer price, the Abel bounds and positive supply close the ledger. -/
theorem p2_of_outerPrice (C : R.Certificate) (hL : R.LinearGreavesInputs)
    (hP : R.OuterPriceTransfer) (hC : CenteredPrimeInputs) (hA : R.AnchorAbelInputs)
    (hGrant : R.PositiveRayInputs) (n : ℕ) (hn : R.InSlab n) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ ArithmeticFunction.cardFactors m ≤ 2 := by
  have hu := unit_pos C hn
  have hpay := outer_bound C hn hP hA hC
  obtain ⟨hr, hm, hb⟩ := hGrant hC n hn
  have hvol : scaled R.debitTotal < scaled R.supplyFloor := by
    apply (div_lt_div_iff_of_pos_right (by positivity)).mpr
    exact_mod_cast C.balance
  have heq : R.average n (R.linearLedger n) / R.unit n =
      R.root n + R.marks n - R.outer n R.U - R.bad n := by
    simp only [average, linearLedger, root, marks, outer, bad, y,
      mul_sub, mul_add, sum_add_distrib, sum_sub_distrib, add_div, sub_div]
  have hfloor : scaled R.supplyFloor ≤
      (R.rootGrant : ℝ) + R.markGrant - R.badCap := by
    have h := (Rat.cast_le (K := ℝ)).mpr C.supply
    simpa only [scaled, Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_natCast] using h
  have hpos : 0 < R.average n (R.linearLedger n) := by
    apply (div_pos_iff_of_pos_right hu).mp
    rw [heq]
    linarith only [hr, hm, hb, hpay, hvol, hfloor]
  by_contra h
  apply hpos.not_ge
  unfold average
  apply sum_nonpos
  intro m hm
  have hwindow := mem_Ioo.mp hm
  have h₂ : ¬ ArithmeticFunction.cardFactors m ≤ 2 := fun h₂ => h ⟨m,hwindow.1,hwindow.2,h₂⟩
  have hpt := (hL n hn).1 m hm
  simp only [ite_eq_right h₂, mul_zero] at hpt
  exact mul_nonpos_of_nonneg_of_nonpos (averageWeight_nonneg C hn m) hpt

/-- The checked ledger gives a square-window witness under the analytic inputs. -/
theorem p2_of_average (C : R.Certificate) (hL : R.LinearGreavesInputs) (hG : R.CorrectionGramShellInputs)
    (hM : R.SignedPeriodicInputs) (hX : R.MixedMomentInputs) (hW : R.WheelLayerInputs)
    (hS : R.AverageSquareTransfer) (hC : CenteredPrimeInputs) (hA : R.AnchorAbelInputs)
    (hGrant : R.PositiveRayInputs) (n : ℕ) (hn : R.InSlab n) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ ArithmeticFunction.cardFactors m ≤ 2 :=
  p2_of_outerPrice C hL (outerPrice_of_inputs C hL hG hM hX hW hS) hC hA hGrant n hn


end
end Legendre.P2.Smooth.Ray
